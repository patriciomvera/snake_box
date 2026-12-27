import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s2546962 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 128657893703776) (lf 155655) (lf 155655)) (lf 11879702695) (lf 132506252353743) (lf 942187)) (node (lf 113809185431687) (lf 12416639155) (lf 123709622509781) (lf 3424567)) (node (lf 120407194820755) (lf 1581239) (lf 194621209395299) (lf 3342709)) (node (lf 10847144907794660253702) (lf 1663051) (lf 62129454063665) (lf 126454441230366))) (node (node (node (lf 13355786375) (lf 138554572243056) (lf 13355786375) (lf 13355786375)) (lf 35737416572945) (lf 12470512453668838203410) (lf 139104597409980)) (node (lf 7674638256168252850312) (lf 66524816023593) (lf 121510733439131) (lf 3293509)) (node (lf 121506840682637) (lf 12953559201) (lf 127558852591782) (lf 100065222246416)) (node (lf 3825606697) (lf 1053962173263995018) (lf 7852679219) (lf 128655075131446))) (node (node (lf 5033287691) (lf 32439284441139) (lf 7852466261) (lf 3211529)) (node (lf 30238650327059) (lf 12685107371) (lf 123709890978005) (lf 3424599)) (node (lf 720663361889681550) (lf 12027736546106405347334) (lf 136904835670185) (lf 1523770)) (node (lf 58827831894059) (lf 15906480269) (lf 139104933028083) (lf 113262583201856))) (node (node (lf 918828891648401546) (lf 4094107701) (lf 1540278906820018198) (lf 3260709)) (node (lf 1269787) (lf 68723839311925) (lf 8265136760400524181660) (lf 3506535)) (node (lf 123705863938193) (lf 5436416071) (lf 68727060930667) (lf 113260167282716)) (node (lf 15906218155) (lf 62127843434573) (lf 1693419988130267224) (lf 133054732320846)))) (node (node (node (node (lf 1204363) (lf 138553498501216) (lf 1204363) (lf 1204363)) (lf 11745419407) (lf 123709085556881) (lf 876603)) (node (lf 113811198697611) (lf 12282388647) (lf 136903762043081) (lf 3277117)) (node (lf 120409073868939) (lf 1532079) (lf 16242262243) (lf 3449251)) (node (lf 127004935774343) (lf 120410416455883) (lf 1657386792259289136) (lf 138549069316126))) (node (node (lf 11208417415) (lf 132504104607919) (lf 133604958691475) (lf 3162371)) (node (lf 3422740499) (lf 136902151184553) (lf 990912328639266970) (lf 3293511)) (node (lf 1302559) (lf 106115557171361) (lf 66527500755017) (lf 119856431841296)) (node (lf 12416524455) (lf 5436448781) (lf 134706483716275) (lf 138550679928886))) (node (node (lf 11476770955) (lf 11289920815357093109778) (lf 14832804051) (lf 3490065)) (node (lf 47830836371463) (lf 103916399583387) (lf 139103053766869) (lf 3244381)) (node (lf 53328528793629) (lf 113812943986823) (lf 1925227) (lf 1785946)) (node (lf 129204227498123) (lf 1504246261309030414) (lf 139104664576181) (lf 126456722931776))) (node (node (lf 25840603766799) (lf 12416622771) (lf 118761685926086) (lf 3211559)) (node (lf 50031738724379) (lf 139101174472891) (lf 1585320401323098192) (lf 3309929)) (node (lf 1008911880453079196) (lf 7047159881) (lf 139104396091627) (lf 128653330300956)) (node (lf 12684992653) (lf 62127843434513) (lf 13872496542763149099064) (lf 126458199326806)))) (node (node (node (node (lf 1543626759) (lf 136354877866086) (lf 1543626759) (lf 1543626759)) (lf 62125695688749) (lf 132505178546321) (lf 8389566557)) (node (lf 7600842271574514024582) (lf 828762948696850582) (lf 1008925627905638600) (lf 3440961)) (node (lf 1286173) (lf 1433759) (lf 1612345848116297766) (lf 3342715)) (node (lf 819750800968704134) (lf 120410282221707) (lf 132506990739664) (lf 131953073193006))) (node (node (lf 1188989886728839174) (lf 132504104607913) (lf 133605361344659) (lf 3285391)) (node (lf 10403111059) (lf 1531963) (lf 1810525) (lf 3440975)) (node (lf 1288047087694594070) (lf 178126521466952) (lf 132506789404873) (lf 131951059927056)) (node (lf 15637815465) (lf 14832738507) (lf 134156727894194) (lf 119859250413626))) (node (node (lf 13624270987) (lf 133603213631667) (lf 16443449557) (lf 3359007)) (node (lf 118208171532423) (lf 846779546229620890) (lf 139103053766813) (lf 3473761)) (node (lf 35736342732817) (lf 127008023109831) (lf 130307900137643) (lf 1966192)) (node (lf 1053937981860438154) (lf 113813078204559) (lf 139104664330421) (lf 136352327729216))) (node (node (lf 43433863536651) (lf 16443187381) (lf 1777753) (lf 3440943)) (node (lf 85232590957988797898440714) (lf 139101174472885) (lf 123709890896033) (lf 3441009)) (node (lf 1482925) (lf 15638012103) (lf 139104127639725) (lf 95668115193886)) (node (lf 26941189316623) (lf 62128917192721) (lf 136905574121656) (lf 123159932829786)))) (node (node (node (node (lf 4764917767) (lf 136355146301546) (lf 4764917767) (lf 4764917767)) (lf 62126769446959) (lf 8855378520966094717072) (lf 139104664527037)) (node (lf 97317584773263) (lf 35737953558569) (lf 1117015867454554312) (lf 3547567)) (node (lf 85837127663781805736280076) (lf 1441187618913452064) (lf 127008828350631) (lf 1179664)) (node (lf 1384489) (lf 129206509461643) (lf 1085497268139327664) (lf 117659958689846))) (node (node (lf 1812045835) (lf 8855301943827497320616) (lf 1089990970954113170) (lf 3449251)) (node (lf 14161240211) (lf 3959840811) (lf 68725987057741) (lf 3211601)) (node (lf 88521357582479) (lf 14228750536) (lf 128108608430249) (lf 1277980)) (node (lf 8560118009301034123400) (lf 15906513101) (lf 2007157) (lf 131953878499386))) (node (node (lf 7453250302387237781643) (lf 1089971177462849682) (lf 1761367) (lf 3490079)) (node (lf 963857191810515078) (lf 35738222026781) (lf 123709890863261) (lf 3342691)) (node (lf 88521357631633) (lf 963883583378350214) (lf 129758144315562) (lf 86871887822876)) (node (lf 4094042157) (lf 114363102445710) (lf 1135043461982617780) (lf 123159127523406))) (node (node (lf 43433863667727) (lf 1396146674501828646) (lf 66526963769431) (lf 3162419)) (node (lf 120407060603027) (lf 139100905906333) (lf 123709823844512) (lf 3539313)) (node (lf 56628003282983) (lf 15638143177) (lf 1080994218401956012) (lf 113260301500446)) (node (lf 1360112928808026126) (lf 114912858316945) (lf 1024115) (lf 133055537627226))))) (node (node (node (node (node (lf 141838208024582) (lf 131956428636256) (lf 141838208024582) (lf 141838208024582)) (lf 11745452199) (lf 123709085573265) (lf 942171)) (node (lf 113810124972175) (lf 101717107957927) (lf 136903762043093) (lf 3473719)) (node (lf 120407194820747) (lf 1581231) (lf 133606435250403) (lf 3252619)) (node (lf 10847144912192706764806) (lf 58829979639883) (lf 1657386792527921232) (lf 128653464518686))) (node (node (node (lf 10134610055) (lf 136355683172466) (lf 10134610055) (lf 10134610055)) (lf 62126769446953) (lf 120410953392339) (lf 139104597278908)) (node (lf 7674638256168252833928) (lf 136901614297269) (lf 121510733373595) (lf 3342661)) (node (lf 8117288054694580748428) (lf 12953526449) (lf 127008761233574) (lf 102264245534736)) (node (lf 7046832169) (lf 1679437) (lf 7718330419) (lf 131953610063926))) (node (node (lf 2885902347) (lf 63225610018867) (lf 5973385237) (lf 3227913)) (node (lf 47830836371475) (lf 12685107355) (lf 123709890977997) (lf 3473751)) (node (lf 1318945) (lf 12027736550504451858438) (lf 1080992019110232232) (lf 1572928)) (node (lf 58827026554891) (lf 1695823) (lf 136905641320661) (lf 117660629778496))) (node (node (lf 918828892453707914) (lf 3825639445) (lf 119311441748167) (lf 3309861)) (node (lf 17044376608779) (lf 35738221912093) (lf 9298154428528259072156) (lf 3539303)) (node (lf 123708011454621) (lf 7047028807) (lf 62129722712141) (lf 119857237147676)) (node (lf 12685025453) (lf 53331750412361) (lf 1693419988130267192) (lf 136353267253326)))) (node (node (node (node (lf 9799024774) (lf 128658296356966) (lf 9799024774) (lf 9799024774)) (lf 792729753094504590) (lf 132505178579089) (lf 745531)) (node (lf 113810124955783) (lf 12282388631) (lf 136904298930389) (lf 3350935)) (node (lf 6862900449933387776138) (lf 1532063) (lf 1892455) (lf 3539321)) (node (lf 127005875364007) (lf 129206509478091) (lf 132507057856721) (lf 105564793733166))) (node (node (lf 13355901063) (lf 132503030849681) (lf 133605361377491) (lf 3187075)) (node (lf 5570224147) (lf 864792845495992488) (lf 120960977617050) (lf 3342663)) (node (lf 18144022454287) (lf 106115557105825) (lf 13282160193960348811304) (lf 123154966773776)) (node (lf 11342766217) (lf 7315628109) (lf 134706483585203) (lf 105565599039546))) (node (node (lf 13624254603) (lf 133602945179827) (lf 16443416787) (lf 3522833)) (node (lf 47832447049751) (lf 12550824107) (lf 121510733455517) (lf 3318163)) (node (lf 35736342749201) (lf 127008023060679) (lf 7315742763) (lf 1835104)) (node (lf 129204361715851) (lf 1504245711217672206) (lf 134706483601589) (lf 128655746220096))) (node (node (lf 43432789811215) (lf 12685058227) (lf 118761685926038) (lf 3162411)) (node (lf 32437673615379) (lf 139100906021045) (lf 1585320401323098144) (lf 3342697)) (node (lf 160532187676712) (lf 5973286921) (lf 132507057873101) (lf 131951865233436)) (node (lf 15906349229) (lf 62128917192781) (lf 136905641238745) (lf 131955757547606)))) (node (node (node (node (lf 2617368583) (lf 138553901154406) (lf 2617368583) (lf 2617368583)) (lf 35737416622121) (lf 132506252353681) (lf 8389369917)) (node (lf 1187857) (lf 1515577) (lf 1117015867454570708) (lf 3473729)) (node (lf 51129237069837) (lf 864793395251757214) (lf 1612345848116068390) (lf 3391869)) (node (lf 1035927981531660455) (lf 129206375243915) (lf 132506990739632) (lf 102266795671606))) (node (node (lf 110510650499207) (lf 132503030800529) (lf 981902380739747986) (lf 3293443)) (node (lf 12013723795) (lf 4094124083) (lf 68725987057755) (lf 3457359)) (node (lf 1288047087694594062) (lf 1679561) (lf 132506789404841) (lf 133050571571216)) (node (lf 12416524425) (lf 15906480331) (lf 134156727763122) (lf 123157785346106))) (node (node (lf 11476885643) (lf 133602945163411) (lf 14564368533) (lf 3408159)) (node (lf 118209782210711) (lf 1548349) (lf 139103322218709) (lf 3490145)) (node (lf 53328528777233) (lf 118211393151111) (lf 129207851638955) (lf 1982578)) (node (lf 1417261) (lf 114363102478534) (lf 1135043461982863540) (lf 138551351017536))) (node (node (lf 25840603750407) (lf 16443220149) (lf 53332287348821) (lf 3457327)) (node (lf 87421711769739) (lf 139101174472877) (lf 123709622460577) (lf 3457393)) (node (lf 12081004712) (lf 13490512009) (lf 139104396091597) (lf 100066161770526)) (node (lf 1360113478899417126) (lf 101553901283135817486237712) (lf 136905573990584) (lf 126458467762266)))) (node (node (node (node (lf 9597689991) (lf 138554169589866) (lf 9597689991) (lf 9597689991)) (lf 62125695688721) (lf 8855446076609772716176) (lf 139104664395965)) (node (lf 6493974569610265067656) (lf 66524816023607) (lf 1794139) (lf 3178821)) (node (lf 103914654638235) (lf 1441187618913386528) (lf 127558852821190) (lf 85771570872336)) (node (lf 3288670247) (lf 129207314768011) (lf 1990771) (lf 119858981978166))) (node (node (lf 2885787659) (lf 8855301943827497320592) (lf 6241820755) (lf 3482023)) (node (lf 14161436819) (lf 3959840795) (lf 53332555702301) (lf 3162451)) (node (lf 10805829783) (lf 1630279) (lf 136905372803273) (lf 1294366)) (node (lf 1400875) (lf 14027432077) (lf 68727597867123) (lf 133053390143546))) (node (node (lf 9887797121271134789642) (lf 3825639475) (lf 1540279456911474758) (lf 3522847)) (node (lf 963870386419851410) (lf 68723839311931) (lf 139103322218653) (lf 3359079)) (node (lf 123705863954589) (lf 1035941177416278150) (lf 1062978719843958954) (lf 100066027552796)) (node (lf 3288702989) (lf 113813011087502) (lf 2039929) (lf 126457662455886))) (node (node (lf 87420906365067) (lf 1396146674501828630) (lf 66526426882121) (lf 3277107)) (node (lf 102814874558603) (lf 7084401006900703232156) (lf 123709823778976) (lf 3178869)) (node (lf 30239724199943) (lf 14564270217) (lf 1135037413930401964) (lf 117658348077086)) (node (lf 97318524510375) (lf 123709085573321) (lf 1024107) (lf 136354072559706))))) (node (node (node (node (node (lf 1138823) (lf 133055940280416) (lf 1138823) (lf 1138823)) (lf 96218744414351) (lf 132505178595473) (lf 942139)) (node (lf 113811198713999) (lf 101717107957911) (lf 123709622509769) (lf 3506487)) (node (lf 120409073901723) (lf 1581215) (lf 15705358563) (lf 3375481)) (node (lf 127005338443943) (lf 50033081278475) (lf 1657386792527921200) (lf 131951999451166))) (node (node (node (lf 11208351879) (lf 138554706460786) (lf 11208351879) (lf 11208351879)) (lf 62126769446929) (lf 133605092925651) (lf 139104060407996)) (node (lf 1204243) (lf 136901614297257) (lf 120410684874907) (lf 3162439)) (node (lf 8117414157133615939724) (lf 12953526433) (lf 1908841) (lf 105562780467216)) (node (lf 7046897705) (lf 7315497035) (lf 63228563054643) (lf 133053121708086))) (node (node (lf 9597722763) (lf 32439284424723) (lf 7852499029) (lf 3244301)) (node (lf 47832446984211) (lf 103916399648939) (lf 139103322218715) (lf 3490135)) (node (lf 18144022470673) (lf 118211393167559) (lf 1117020816129196200) (lf 1687630)) (node (lf 10994736881380184383498) (lf 1504246261309063238) (lf 136905641320629) (lf 119859653066816))) (node (node (lf 1171471) (lf 7852204085) (lf 119311441748119) (lf 3326245)) (node (lf 32437673631771) (lf 68723839311901) (lf 9298167940976408625308) (lf 3178857)) (node (lf 123708011454609) (lf 5973352521) (lf 62129722712109) (lf 123155772080156)) (node (lf 11879686285) (lf 62128917192783) (lf 1693419988130136120) (lf 138552290541646)))) (node (node (node (node (lf 1105927) (lf 131956831289446) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 132506252353737) (lf 13946297028757492023354)) (node (lf 113811198697607) (lf 100617327796375) (lf 136904298930377) (lf 3375425)) (node (lf 8043492070650799079562) (lf 1499311) (lf 57731273252903) (lf 3187075)) (node (lf 127005338427527) (lf 113813212455051) (lf 132507057856689) (lf 113261375242286))) (node (node (lf 13356032135) (lf 132504104607917) (lf 120410953375891) (lf 3195139)) (node (lf 3422773267) (lf 1116998273120780468) (lf 120960977551514) (lf 3342667)) (node (lf 17044242358287) (lf 696393) (lf 13282196222757367775272) (lf 126453501706256)) (node (lf 15637749927) (lf 6241755149) (lf 133605898215603) (lf 113262180548666))) (node (node (lf 10403045515) (lf 133603213615283) (lf 14295916693) (lf 3244315)) (node (lf 118208171532435) (lf 12550824091) (lf 139103053766861) (lf 3375457)) (node (lf 53328528793617) (lf 118210990497927) (lf 130307900334283) (lf 1884262)) (node (lf 129205167022219) (lf 114912858300615) (lf 139104933028053) (lf 131954281152576))) (node (node (lf 43433863553039) (lf 16443154611) (lf 118761685827734) (lf 3195179)) (node (lf 32437673615371) (lf 139100906021037) (lf 1585320401323032608) (lf 3244397)) (node (lf 1417385) (lf 14027399367) (lf 132507057873069) (lf 136349911810076)) (node (lf 8707709976289488486540) (lf 62128917192777) (lf 136905641238713) (lf 133055269191766)))) (node (node (node (node (lf 4764852231) (lf 131957099724906) (lf 4764852231) (lf 4764852231)) (lf 62125695688745) (lf 8855446076609906966728) (lf 14020088509751603462204)) (node (lf 82209907429036952849072140) (lf 35737953558581) (lf 1117012018962530504) (lf 3506497)) (node (lf 51131384569869) (lf 1581121) (lf 1612345298024710182) (lf 3416479)) (node (lf 1035923583082487942) (lf 129207314800843) (lf 132506990543024) (lf 105565330604086))) (node (node (lf 109962438189190) (lf 132504104607889) (lf 1089988771796639890) (lf 3326211)) (node (lf 14161207443) (lf 4094124075) (lf 68725987057749) (lf 3490127)) (node (lf 1288047087694561294) (lf 1745097) (lf 136904835915977) (lf 136349106503696)) (node (lf 15637881001) (lf 13758980237) (lf 1099011914909499570) (lf 126456320278586))) (node (node (lf 13624369291) (lf 133603213598867) (lf 16443482325) (lf 3440927)) (node (lf 118209782145159) (lf 35738222026805) (lf 123709890928797) (lf 3514795)) (node (lf 53330676293661) (lf 127007486173319) (lf 129758144512202) (lf 2031736)) (node (lf 4094009387) (lf 936862535504150670) (lf 1117027414004367540) (lf 117661569302606))) (node (node (lf 43432789794823) (lf 16443154581) (lf 66526426882133) (lf 3506479)) (node (lf 120407194837147) (lf 139101174472861) (lf 123709823844560) (lf 3482023)) (node (lf 1368103) (lf 14564335817) (lf 139104396091565) (lf 102265185058846)) (node (lf 1360113478899417102) (lf 123709085573325) (lf 136904768684216) (lf 128657491050586)))) (node (node (node (node (lf 10134560903) (lf 133057014022256) (lf 10134560903) (lf 10134560903)) (lf 35737416605713) (lf 1728595) (lf 139104127525053)) (node (lf 7674638247921714299016) (lf 66524279136297) (lf 6241869907) (lf 3195205)) (node (lf 121506840682651) (lf 1441187618644951072) (lf 127558852821158) (lf 86871082516496)) (node (lf 3825541159) (lf 981897982156300426) (lf 7852679267) (lf 123157516910646))) (node (node (lf 1812062219) (lf 8855301943827497287824) (lf 7852433491) (lf 3514795)) (node (lf 116560313360530) (lf 3959775259) (lf 68725987057693) (lf 3342675)) (node (lf 10805829775) (lf 47834058006599) (lf 136905372803241) (lf 1425454)) (node (lf 32438747504683) (lf 15906611405) (lf 66528305913909) (lf 136351925076026))) (node (node (lf 86321394720907) (lf 4094074931) (lf 1540279456911474710) (lf 3178789)) (node (lf 963870385950048390) (lf 68723570860061) (lf 139103053717661) (lf 3424615)) (node (lf 123705863954577) (lf 1035945575462789254) (lf 129207784521898) (lf 102265050841116)) (node (lf 11879686315) (lf 1712209) (lf 66528306077785) (lf 128656685744206))) (node (node (lf 113809185431691) (lf 1396146674501730326) (lf 66526963769429) (lf 3309875)) (node (lf 120407060603019) (lf 9298023808194401697964) (lf 123709555343520) (lf 3277173)) (node (lf 56628540203047) (lf 15638012041) (lf 1135039063399170220) (lf 119857371365406)) (node (lf 11879702699) (lf 132505178595529) (lf 1024091) (lf 138553095848026))))) (node (node (node (node (node (lf 1204359) (lf 136354475212896) (lf 1204359) (lf 1204359)) (lf 11745452175) (lf 132506252353741) (lf 876635)) (node (lf 113810124955787) (lf 12416639143) (lf 136904298930391) (lf 3522871)) (node (lf 120409073868947) (lf 1532087) (lf 16242229475) (lf 3424633)) (node (lf 127005875314855) (lf 12175328519691929477130) (lf 1657386792527724592) (lf 136350046027806))) (node (node (node (lf 13355835527) (lf 138555109113976) (lf 13355835527) (lf 13355835527)) (lf 132503030849709) (lf 133605361361107) (lf 1139544861982818492)) (node (lf 1812127763) (lf 136902151184565) (lf 120960977617098) (lf 3211591)) (node (lf 8117414155484147122316) (lf 12953460897) (lf 66528037642343) (lf 113259361976336)) (node (lf 11879653543) (lf 6241787981) (lf 134706483716307) (lf 136351656640566))) (node (node (lf 10403029131) (lf 63225610002451) (lf 14564368595) (lf 3326221)) (node (lf 30238650327047) (lf 103916399648923) (lf 123709890977949) (lf 3539287)) (node (lf 35736342749213) (lf 127007486189767) (lf 1117024664621220008) (lf 1753174)) (node (lf 129205167038635) (lf 1504246261309063182) (lf 139104664576213) (lf 123158187999296))) (node (node (lf 17043571204107) (lf 7852236853) (lf 118211661586583) (lf 3162407)) (node (lf 50029859676187) (lf 95509714816837451367415836) (lf 1843297) (lf 3211625)) (node (lf 864779649745649808) (lf 7047094345) (lf 13429788191944845393964) (lf 126454307012636)) (node (lf 15906250925) (lf 53331750412305) (lf 1693419987324829752) (lf 119861129461846)))) (node (node (node (node (lf 2617319431) (lf 133056342933606) (lf 2617319431) (lf 2617319431)) (lf 35737416622125) (lf 123709085524113) (lf 2072701)) (node (lf 6420178585566483398790) (lf 12282290327) (lf 9150593986187843240136) (lf 3408193)) (node (lf 8043618172539877081226) (lf 1499295) (lf 1612345848116297798) (lf 3219847)) (node (lf 127005875298439) (lf 129207314784459) (lf 132507057660081) (lf 123156980039726))) (node (node (lf 7305658333200028598407) (lf 132503030833297) (lf 133605092909203) (lf 3227907)) (node (lf 5570453523) (lf 1116998273120780456) (lf 120410617757850) (lf 3359055)) (node (lf 10551681742394114621454) (lf 696397) (lf 136905372803303) (lf 128652524994576)) (node (lf 12416589993) (lf 14027432139) (lf 134156727894226) (lf 117660227125306))) (node (node (lf 11476787339) (lf 133602810945683) (lf 14832836821) (lf 3391773)) (node (lf 118209782145171) (lf 12550758555) (lf 121510733389981) (lf 3440993)) (node (lf 53330676293663) (lf 127007083520135) (lf 130307900334251) (lf 1917034)) (node (lf 837765199746654346) (lf 114912858267791) (lf 139104933028021) (lf 133053792796736))) (node (node (lf 25840603750411) (lf 12685090997) (lf 118211594469526) (lf 3359023)) (node (lf 50031738740763) (lf 139100906021021) (lf 1585320401054597152) (lf 3375473)) (node (lf 1482921) (lf 14564270279) (lf 139104127639757) (lf 138548935098396)) (node (lf 1433647) (lf 53331750363153) (lf 136905574121688) (lf 138552827412566)))) (node (node (node (node (lf 2617434119) (lf 133056611369066) (lf 2617434119) (lf 2617434119)) (lf 35737416622097) (lf 8265082710607389065360) (lf 139104664527069)) (node (lf 82209907429036952849072136) (lf 66524279136309) (lf 1117015867454570696) (lf 3522881)) (node (lf 85837127663781805736280084) (lf 35737953509409) (lf 128108608643271) (lf 3383707)) (node (lf 1035927981128999046) (lf 120410416439435) (lf 132506722107568) (lf 113261912113206))) (node (node (lf 1138699) (lf 7084346957107568115856) (lf 1089990970819895442) (lf 3350935)) (node (lf 12013756563) (lf 4094124059) (lf 53332555767837) (lf 3539279)) (node (lf 1288046537603203086) (lf 1745101) (lf 136904835915945) (lf 138548129792016)) (node (lf 15637749897) (lf 14832771277) (lf 133605831098546) (lf 128655343566906))) (node (node (lf 13624500363) (lf 837769598330101906) (lf 16443416725) (lf 3473695)) (node (lf 819742003734659206) (lf 35738222026797) (lf 139103322218701) (lf 3539297)) (node (lf 53330676293649) (lf 127008023044231) (lf 129758144512170) (lf 2064508)) (node (lf 7315234859) (lf 114363102478478) (lf 1135041812513849524) (lf 119860592590926))) (node (node (lf 43433863536647) (lf 1499191) (lf 53332287348809) (lf 3522863)) (node (lf 102814874558611) (lf 139100905971869) (lf 1013430876934635680) (lf 3506545)) (node (lf 30239724216359) (lf 15638077641) (lf 132507057627309) (lf 105563719991326)) (node (lf 1360113478899384334) (lf 132505178595533) (lf 1121530463204868280) (lf 131956025983066)))) (node (node (node (node (lf 11208302727) (lf 136355548954736) (lf 11208302727) (lf 11208302727)) (lf 62126769446957) (lf 47834460741651) (lf 139104597410012)) (node (lf 7674638256168252850316) (lf 66524816023605) (lf 121510733439179) (lf 3227973)) (node (lf 121506572230797) (lf 12953559217) (lf 1044962122311188646) (lf 95667175669776)) (node (lf 2751782921) (lf 1053955576194228362) (lf 7852679251) (lf 126456051843126))) (node (node (lf 2885804043) (lf 1466419) (lf 6241853525) (lf 3547567)) (node (lf 1237015) (lf 12685107379) (lf 105181121517887267174711324) (lf 3359063)) (node (lf 10671546511) (lf 56630687948871) (lf 132506789159081) (lf 1490998)) (node (lf 32438747488267) (lf 14832738445) (lf 13724936101522781667380) (lf 138550948364346))) (node (node (lf 112709673787531) (lf 7852171315) (lf 1540279456911376406) (lf 3195173)) (node (lf 963870386419851398) (lf 35738221977629) (lf 139103053652125) (lf 3457383)) (node (lf 123708011454623) (lf 1646665) (lf 1941613) (lf 105563585773596)) (node (lf 12684992683) (lf 53331750412365) (lf 66527500640313) (lf 131955220676686))) (node (node (lf 87420906365063) (lf 1396146124410372118) (lf 66526963769417) (lf 3359031)) (node (lf 120409073885339) (lf 1581243) (lf 1859683) (lf 3309941)) (node (lf 56628003266567) (lf 8560262142083443769480) (lf 1974385) (lf 123155906297886)) (node (lf 97318524510351) (lf 114912858284177) (lf 1024059) (lf 126458870415456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e3e395821b0f1d 0x1e2e10d82250f15 0x1e2c38f82190e49 0x1e2e1f283c48e3f) (w 0xf5a414c3750671 0x1622415c3db06da 0x1a40fa482d8e3e 0x20c638b86da905f)) (q (w 0x1a34328c7170ca1 0x20d638486709067 0x149c40348378dba 0x149c3a648398ffe) (w 0x20f638b868c9077 0x23a41fc0ef0261 0xfe41eb4841809e 0x1a5e31f86969087))) (q (q (w 0x196418e863d0d29 0x211e3848706908b 0x212e2f188498d22 0xdd424c484d863a) (w 0x2146281851a909f 0x1b3a429c7170cdd 0x13bc383c7070e12 0x53c27748558bca)) (q (w 0x216629385e090af 0x1b3242dc0230015 0x1c5c366485d8ca2 0x2186418870490bf) (w 0x218e29388590a1e 0x21963c283f10e39 0x19ba433c63b0dbd 0xe54253466f907a)))) (q (q (q (w 0x21a61bb8546907b 0xf62435c1ad0a8d 0xebc414486d8046 0x1bba438c3d910df) (w 0xffc19c48738e2e 0x18fc32d487587f2 0x1a7c38186ec8cb7 0x19222b3c3310ace)) (q (w 0x1bb637b86498daa 0x155243bc17d03e5 0x21ee25388798b4e 0xc7243ec8530ddd) (w 0x1bd432b487f8432 0x182c3a448818ce6 0x181c30487b09107 0x221e0778132910b))) (q (q (w 0x20b2438c87107b5 0x7040fa482d8a4e 0x1caa444c7710eea 0x1622445c14f0296) (w 0x1bbc18e84ef0bbe 0x2a2efc68d0d9a 0x1c3433c488d84aa 0x223e14d82788cf3)) (q (w 0x11b2448c2710bb1 0x1b6a449c36d06ea 0xfdc19c46db90e6 0x4ca44ac36d06b6) (w 0x9a412b48979102 0x77c0f086209133 0x18c4330816a9137 0x1f1c26287d2913b))))) (q (q (q (q (w 0x15a42c8489f8f8a 0x1d841ca87689143 0x15a42ac48a38ec6 0x229e223886e914b) (w 0x12b425584f909f6 0x22ae2e085b29153 0x4d2456c5690aa9 0x13f2457c31b1066)) (q (w 0x1b5436948b18802 0x1aca45ac6951167 0x103427e46b38dea 0x1ad636a86b48deb) (w 0xbc40b948b78cea 0x22ee31c86809173 0x4bc45ec85d09d9 0x3e407e800a825f))) (q (q (w 0x3dc07d800a917f 0x1ec42fe87be81ef 0xcc431b86a281f7 0xfec19c48c18cca) (w 0x13f426b84d31187 0xd441e948c589f2 0x230e26188c2918f 0x232626b84d30671)) (q (w 0x232e26683890959 0x22a2466c42b08d1 0x18ec33948cf898a 0x234634981f70ce7) (w 0x19fa469c3f50671 0x21242f248d58e2e 0x236646a868c91af 0x9f446dc63d0d09)))) (q (q (q (w 0x21bc25348dd8cb2 0x1b0246fc4c509f6 0x238632a86c18e12 0x1c5c35f48e388be) (w 0x239645d86548d7f 0x239e2c4863f0df1 0x236e32c88db04fd 0x7dc31fc63f0ced)) (q (w 0x23ae36086b091d3 0x1e9a476c4cd0671 0x1e663ce879908f2 0x1c4a477c6bf0d99) (w 0x18f432c47138e2a 0x1f1c14d880691e3 0x18f433a48f38f3a 0x19ea31ec65903ee))) (q (q (w 0x18c633082490c62 0x199232cc69b0661 0x1a8c31bc16b0c6e 0x12b2131c33104c6) (w 0x17042f94661872e 0x197e32f816a8ccb 0x19ee0fb88530d99 0x11aa47ac8b50635)) (q (w 0x2dc00548f7885a 0x23ee128875291f3 0x16c247ec3970015 0x140c2ab48ff8b82) (w 0x240e468831a9203 0x1aba482c1010015 0x241e36687178e2e 0x144a484c40d1191)))))) (q (q (q (q (q (w 0x17042f7490b8dba 0x243e3598656921b 0x18e448549118792 0x242e2b985948c73) (w 0x244e0c285330a41 0x1a0248ac8670d85 0x1440474681906a 0x1fd241ac3d907a6)) (q (w 0x221644287b70c16 0x148248bc397094d 0xb643b749198316 0xb643b3491b85b6) (w 0x149c289491d8f6a 0x24864228134923f 0x248e0fb88810269 0x165a44ac8950b2d))) (q (q (w 0x1512492c1a7035a 0x249e2ca859306ee 0x1ed43c080e50ecd 0xdd41bc85969253) (w 0x24b631d86f29257 0x24be02a85590a11 0x24c60ef81eb0ab1 0x106a499c3b90af9)) (q (w 0xf6249ac335066e 0x5bc156493786aa 0x85c18e42ad855e 0x24e61d783a0855f) (w 0x12ac25783b1073d 0x24f60d782369277 0x1fca0c9c1a90325 0xf6a49fc79b02fa)))) (q (q (q (w 0x334005494186a6 0xf624a2c0d11287 0x7740b9494787ba 0x252e0d781729293) (w 0x18a2340c68103f1 0xc32e894d8e1a 0x19bc18d494f82d6 0x18a4001495183ea)) (q (w 0xdb41ae46298c56 0x254e01583d88c57 0x18ae1ed862b07ad 0x1d524aac44909c9) (w 0x2340e749578536 0x22fe02780ff117e 0x2a4acc3fd0671 0x5f428a495b8162))) (q (q (w 0x257e31d868292bb 0x258602980550ab9 0x15724b1c39507b5 0x155a4b2c04f00a2) (w 0x21cc35749678ad2 0x1bcc31d86928d5f 0x16e416986228c77 0x21ce2b4861e8de7)) (q (w 0x6524b4c29b0eed 0x1324476496b834e 0x12ba4b6c4a711db 0x2c4b7c107085a) (w 0x25ce22885d492e3 0x25d618c88d904f5 0x25de17582ed02e5 0x187a4bcc1070955))))) (q (q (q (q (w 0x1b7a4bdc62504e6 0x9cc2ea46df92be 0x18824afc6250c3e 0x109c253497d8b72) (w 0x2606135825692ff 0xf624c1c44b0869 0x157c312498587fa 0x26262988590930f)) (q (w 0x189243ec87d03e9 0x1c3435d498b88aa 0x5ca4c6c69b0d77 0x1304461498f8aea) (w 0x264620084f49187 0x188a4c9c395095d 0x85c39849958b9a 0x7bc10c87918f22))) (q (q (w 0x1e4638f8790932f 0x16c24ccc6bf0ddd 0xd1c1ec499b8bb2 0x267e1b7835a933b) (w 0x2a4d0c46f08d6 0xd1423649a38172 0x10ac25749a5890a 0x15862b08586934f)) (q (w 0xf6a36ec7090db9 0x130c19c470986a2 0x26ae0b384f89353 0xce216ec2dd0ebd) (w 0x224c23589ad889e 0xd141e949af876e 0x229e453846c9363 0x16442ca81b10a89)))) (q (q (q (w 0x26ce22883388a8b 0x26d624084850671 0x11ba4dbc1e305f5 0x56c27d49b986a6) (w 0x26f61b683389377 0x1f2a4dfc48d0671 0x218428849c18ab2 0x271622483389387)) (q (w 0x17bc2fa82710bad 0x271e26089a88baf 0x8ee11e816d0475 0xaaa11ec13b09f1) (w 0x6d42a149c984d2 0x15e24e5c5ef0be6 0x187c4e6c62303d6 0x234e1fd88d2939f))) (q (q (w 0xf4a4e8c87d0b0d 0x239c33b49d38802 0xc4a6869a8cef 0x9144a7469b8662) (w 0x9cc2ec48e78482 0xce24eac61b129b 0x13fc2d8440d881a 0x13f41db84f893af)) (q (w 0x27661998337092a 0x5aa4edc40f0671 0xdd427c48c19182 0x114430f49dd89f6) (w 0x27860be874c93bf 0x13aa4f1c0b501b9 0xfc427749e591ea 0x27a636a86f693cf))))))) (q (q (q (q (q (q (w 0x12b24f5c42b08d5 0x16ba4f6c4cd071e 0x109c25589ef88aa 0x27ce012800a93e3) (w 0x188a4fac39507a5 0x12242f749f7898a 0x6d42f949f98a82 0xdbc23549fb8bde)) (q (w 0x236418e49fd88de 0x18c6318816a93ff 0x272500c25f0b42 0x1172501c3b7077e) (w 0x281e0988a0591c2 0x282625783b10955 0x282e05b82c70215 0x13ea506c2510b6d))) (q (q (w 0x1482507c1650812 0xe7a508c37706da 0x284e25584a700aa 0x285613d88e50269) (w 0xc6250bc1eb02e5 0x16ac2ea4a1985ca 0x235c18c4a1b84da 0x13e40b0841891af)) (q (w 0x287619b833509ea 0xdce01083730069 0x13ba50fc52f0b2d 0x288e22f8a2191de) (w 0x26fa512c5c51295 0x101c20649bf8916 0x289e42e84ee881b 0xe72514c0e50261)))) (q (q (q (w 0x1ce2515c3390846 0xd2516c719028a 0xd6051809f0036 0xf5a04fc35108dd) (w 0x1552517c055009a 0x27a43694a318ade 0x27a6472827a8da7 0x4c2519c2a902e5)) (q (w 0xf942c14a35944e 0x238e4718130946f 0x14cc28e4a398196 0x13ba51ec1871477) (w 0x7840e74a3f87c6 0x1a8e35183309483 0x5cc2be81891475 0x19fe42f867e9477))) (q (q (w 0x157242fc58b0bdd 0x1b12521c57d03c2 0x240e746c58daa 0x2862522c2570dab) (w 0x1a1a523c6d70d2e 0xac23546878d32 0x9c1e94a4988d2 0x8c1ed4a4b87ae)) (q (w 0x292a526c9b906a6 0xd6c2344a4f8802 0x292c1ae4a519492 0xf942c34a5387a6) (w 0x295e24384f494ab 0x16fa52cc49509e9 0x32c098426584ca 0xef41dc84f494b7))))) (q (q (q (q (w 0x297e152817294bb 0x1172530c5270a1d 0x17d2531c6cf0d82 0x299629b851d0352) (w 0x16c2533c26902e5 0x61c28e4a698502 0x92c2d84a6b8a6e 0x141ac4a6d8b8a)) (q (w 0x1a7c1984a6f873a 0x147401683588d3f 0x148a539c51b14e3 0x21ac2914a7586aa) (w 0xb1412b486b8a36 0x29e629785ee94ef 0x156253dc5c10c3d 0x294a53ec1bb0702))) (q (q (w 0xce44698a7f8716 0xe3c26184a69503 0xe1e02083869507 0x1762350c6a10661) (w 0x2a162d785b704da 0x1512543c7070bc1 0x14f40b94a89880e 0x26364c683309517)) (q (w 0x12ba546c3230555 0x32c13d4a8f8212 0x2a4e264861e9523 0xe72523ca4709d5) (w 0x2a562ab855500ae 0x171c54bc4d30c3d 0x8cc11781729533 0x2a76260883c9537)))) (q (q (q (w 0x187a54fc5250b25 0xebc52c4aa19192 0x1e2e19f878a94b3 0xb1616281df039d) (w 0x11a2551c0b30015 0x2a8c2354aa586a2 0x2aa62978590954f 0x4ca555c06b0265)) (q (w 0x1e42488c06b1222 0x11544ea4791862a 0x287626a8a1c93ab 0xa319c6330005) (w 0x18b400146358c6a 0xe31780028c5b 0x5aa317c65d02d5 0x1a74198416b8cc6))) (q (q (w 0x1836388860c8663 0x192a327c7150c9d 0x1c34352464b8d32 0x198e38686668cbb) (w 0x19b2333c70d0cd5 0x1c3c316466b8e1e 0x197e387865e8c5b 0x190a198c70f0661)) (q (w 0x1c0c00146438e06 0x19b6381869e8007 0x18ca34cc6cb0d51 0x1b2c35046338d96) (w 0x191e34586468d3b 0x286a31ac68b0c69 0x14c497468b8896 0x1a8648a850e8d3f)))))) (q (q (q (q (q (w 0x11d623d84750d39 0x1a961ee84091059 0x95a354c5c502e5 0x73c2918171031e) (w 0x2c165843306ae 0xd5c21946cb8176 0x5ca381c0bb0016 0xa1444c470d83be)) (q (w 0x1c4616c83188e1f 0x161a38ac3bd0b29 0x8c40b9492f8c76 0x19f6319867c9437) (w 0x5aa556c38914a5 0x15cc2a2447588ea 0x27be22489ee955f 0x2ac62d8844b0b6d))) (q (q (w 0xf2c559c90f0265 0x2ade02883a0956b 0x15ea55cc3d907a6 0x15ee2c8859703ce) (w 0xc6a4e6c9cd152d 0x161a16dc2db0c76 0x2d42194a97925a 0x2af605d84329577)) (q (w 0x13ea36cc6350db1 0x13642048abf82c2 0x24be497831a9583 0x2b0e18e88490bcd) (w 0x16542c8820d0a4a 0x2ace55983c6958b 0x275a563c06b07d2 0x78c11b49d7847e)))) (q (q (q (w 0x16442ca86250a66 0xd5c0054ac98ae6 0x2b3619385969597 0x28ca567c6970631) (w 0xd741ec4a33854e 0x294c1d08051000a 0x2b4e419831895a3 0x1abe2c186af0789)) (q (w 0x188a56ac44b0c45 0x7842be4ad785de 0x2b6e521855495b3 0x179256ec5691529) (w 0x1c14379c3190de6 0x1b1c35f869715bf 0x197c373852a95c3 0x2b961ca84ac95c7))) (q (q (w 0x2b9e2358a4912b5 0x12945178a4b0015 0x2bae137817295d3 0x12b2576c5cd139d) (w 0x173430f4aef81c2 0x10741c084a695e3 0x2b6e1ca8ada95e7 0x2bd618e863b0b11)) (q (w 0x11ba57bc2730c49 0xec42aa4af9804e 0x2bf60aa89e495f7 0x14aa57fc8ef08b5) (w 0x137c19c4b01834a 0xcdc24c4b0389ba 0x277e22789de960b 0x2d421b4b0792be))))) (q (q (q (q (w 0x146a584c46d08d2 0x2c361a58b0b8a62 0x2c32587c34b0a35 0xdb42c84b0d8a06) (w 0xddc2c94b1186e2 0x140c5424b138b2a 0x2c5e2818554962b 0x16ba132c2650bcd)) (q (w 0x61c2904b19884a 0x2c662e38b189637 0x16c2132c2650bc1 0x4431a4b1d8b92) (w 0x2c7e1e483c50082 0x116c22f80ab0841 0x108458f86bc9643 0x2ae22d845f0156))) (q (q (w 0x2c062f08b010bc9 0x2142591c0b50015 0x3e40054b258676 0x19b436484be964f) (w 0x15ac1c78554897f 0xf241c383c48cdb 0x12661b78498870f 0x2a364c6370dd5)) (q (w 0x2b3c36b46eb80fe 0x2ca607e89a6959f 0x424595c39b0959 0x2cbe1368172965b) (w 0x2cc629183710a39 0x13aa599c2c30c49 0x15c0e84a6394c6 0xb6457e4b3583c2)))) (q (q (q (w 0x15a443c887295fb 0x2c5c1d88a9490f3 0xd5c2364b378a06 0x2c161998b049673) (w 0x4c259dcb1108d1 0xde44504b3d917a 0x15a459d8b3f86ea 0x2a542d386209677)) (q (w 0x12b405c84349683 0x2d1620684fa9687 0x2d1e5a2848109f1 0x1bd21a6c34d0015) (w 0xe7c2564b49967e 0x133c26583389697 0x15741de8ad8899f 0xb40c84ad98aaa))) (q (q (w 0x2d3e2b9861e969b 0x2d3628e8b4d0a35 0x147453285f5050e 0x2d461c78338850f) (w 0xce25a9c56b0aa9 0x120c19c4b558a76 0x14d45874b578912 0x146c1b78a72961f)) (q (w 0x113c1db882896b3 0xcd429d85d69053 0x2d6e4e28a508baf 0x129a5aec56b0b21) (w 0x24c43124b439686 0x3e42554b5f8ae2 0x2d8e17a862496c3 0x2d962e782a30be1)))))))) (q (q (q (q (q (q (q (w 0x188a518c38f1461 0x2cca5b3c5cf05d6 0x1ab25b4c9ed0ade 0xbe43124b6b8c6a) (w 0x17d25b7c57116db 0x15a429e8593035e 0x2dce2e7817296e3 0x228216dc2db0b11)) (q (w 0x10345ae4b75881a 0x2dde4fd817296bb 0x188a5bcc4310b6d 0xb3412b4b7b83d6) (w 0x2df613480b70502 0x2dfe1de83b3094d 0x12425c0c4cd14f5 0x2d5a5c1c333066e))) (q (q (w 0xce25c2c42b16fe 0x9342d94b87876e 0x2e145c04b898b8a 0x15b44a54b8196ae) (w 0x188417784e09297 0x18825c2c5c114f6 0x15cc53d4b8b8aea 0x2af42d84b8d8672)) (q (w 0x143c27f8abd8b5e 0x140c5874b8f867e 0xa1e2818286961f 0x150a5c8c00501ad) (w 0xd4428d4b938362 0xf4c1b78a52972b 0x2e66223883c972f 0x2d0a5cdc2c1039d)))) (q (q (q (w 0xe2c19c4b9d8712 0xd4c436846c973f 0xcd42e689ca90db 0x2e8e22583389743) (w 0x2e96040807d0015 0x18825d3c5cd0671 0x112c41e4ba98ae2 0x2bb419c4bab88aa)) (q (w 0x23b4578833895db 0x116c00c834095e3 0x15bc4af401988ba 0xd145844bad8672) (w 0x13c1eb4baf866a 0x2ece1cc855d1763 0xf4a5ccc44f1731 0xe2c5a94bb5868e))) (q (q (w 0x12b405c8ae896a7 0x13aa574c395107a 0xbcc45c47078e0e 0x2ede19a84e09173) (w 0x2ee610f82230c6d 0x2a5ddc0cb0269 0x2efe0838bbd8212 0x6425e0c3490015)) (q (w 0xec44d64bc3804a 0x2f1e05b84aa978b 0x11aa5e4c39907ad 0x16ba5e5c42f019e) (w 0x41c2574bcd8b86 0xe2c4214bcf8862 0x231c1d985909087 0xf4a5e8c3f70a5e))))) (q (q (q (q (w 0xfdc4ac4bd38716 0xff429d857a92b3 0xff44d8457b8672 0xa1e297828697ab) (w 0xce253fc33314fd 0x2f5e2b48b3f13be 0xf625ecc1af0b2d 0x2ade1a888c7156e)) (q (w 0x123e1998337091d 0xccc5edc3451571 0x2f7e2dc85b297bb 0x12aa4e2c3b11389) (w 0x109c31185b5058e 0x1a7437f4be18b8e 0x2f9636984ee97c7 0xcec4a34be78b06))) (q (q (w 0x2d862188b60928f 0x2fa60c783550a41 0x2a925f5c447086d 0x2fb61a8846d016a) (w 0x2fbe05c80b1013d 0x2fc628d837910d5 0x257a543ca8709dd 0xce24afc3370ae6)) (q (w 0xcdc2bc4bf38772 0x2fde369858897eb 0x2f025fcc3f113ce 0xd241ec4bc1872e) (w 0xd14217846897f7 0x10ac1a2846897fb 0x2eb64648bac97ff 0xccc1b78b3f1571)))) (q (q (q (w 0x300e2e785f29803 0xce445c83bd0c41 0x113c1bc853d0bd6 0x188c2b98ba6980b) (w 0x14ec29e88b90c4a 0x187c41485ee974f 0x13ec24688c8980f 0xc942fa4c0989fa)) (q (w 0x302e2e48622864b 0x286a606c5c90c41 0xef42c84c0f845a 0x15d45194c118672) (w 0x30561fa89be9827 0x264260bc2a90be9 0x30145d34c19898a 0x301627f8510974f))) (q (q (w 0x21aa1dac3b500c1 0x23cc2f14c1b8a06 0x307e0148b22983b 0x712610c35308d9) (w 0x1e82333c62f0cce 0x110c1314c238c0e 0x45c0d081db0752 0x10c425741178232)) (q (w 0x12f45234119872a 0x76e281855c8343 0x11b4131c44710e1 0x1e4a1d4c9b906a6) (w 0x19bc0fa44438bfe 0x230623e88c0897b 0xb8614f82e10631 0x291e10782130c5d)))))) (q (q (q (q (q (w 0x309626c84d50671 0x5aa485c40b1215 0x16ba613c20f0426 0x140c614c451088e) (w 0x30b604483da9857 0x188a617c4470865 0x23bc42b4c3184d6 0x23be22789a890af)) (q (w 0x26a625680b9094d 0x2aea0c2c1850a39 0x277424a4abb888e 0x30d622884949867) (w 0x125a61bc907078d 0x992249c493066a 0x100c27d449797c6 0x8642938ac297c7))) (q (q (w 0x179c43085129587 0x6dc1be803490c3 0x79c31240358146 0x140c5214c3983c6) (w 0xde419c4a43962e 0x140c6158b591877 0x9342e285b0987b 0x31060f18594987f)) (q (w 0xce2621c0e70265 0x160a622c8cb068e 0x1ad41f083c5074a 0xe9641886ef0dc2) (w 0xf5a1f0c1530eb1 0x2041ec4c47811e 0x23b42554c4986a6 0x31361fe83d29897)))) (q (q (q (w 0x5b40f181970415 0x307c2364c4f85f6 0x89c4934c5188d2 0x19dc0fb4c5382da) (w 0x15840e0887c8cef 0x21f61d784168ac3 0x315619c844f0955 0x2e1a5f5cbeb08d9)) (q (w 0x2e1e25784ad0892 0x16bc62bc26d04ad 0x24e41ec4c598b6e 0x316e0f081729273) (w 0x16da453c8a707b1 0x9b42db4c5d8856 0x253a62fc42b0b5e 0x95c2db494f83aa))) (q (q (w 0x3152630c42b18be 0x6b40c84c559412 0x1402631c51b0a46 0x54418d45018db2) (w 0xfe439546d985b2 0x1574520855498cb 0x319e1bc85209483 0x315623589fd18a9)) (q (w 0x2e1a634c3510a45 0x31ae1ed83d706da 0x318a636c34b0671 0xe542ae4c6f86a2) (w 0x18841de84e098e3 0x86c3914c738c46 0x31de2af855898eb 0xd4438488a7013d))))) (q (q (q (q (w 0x111c2318870914f 0x19be33781f298f3 0x11b263dc3510a41 0x9e263ec37906e2) (w 0x7da63fc68d11aa 0xca41554c8180da 0xca62f989fb04de 0x11bc2358027133d)) (q (w 0x320e0f5857c933f 0x321601280270a45 0xce2643c34b08d9 0x13442564c89888e) (w 0x2406e4c8b81ea 0x112421a4c8d800a 0x32460be87fe991f 0x312a4c2c3491309))) (q (q (w 0x312a649c339084e 0x2b5619a84c915aa 0x319a64ac52f0a39 0xd1c4644c97868e) (w 0x326e1b8835c9933 0x164264ec36f06b9 0x15c40b94c9f8a76 0x226413482cb0aae)) (q (w 0x2af2650c5f313f6 0x1574311849f16ae 0x16bc2d882cb057e 0x30ec2f84ca38b82) (w 0x32846518c3b9132 0x17042d885af0176 0x9ac53b855a9943 0x15bc30f86210762)))) (q (q (q (w 0x15c417686208ab7 0x27ec44c826902e6 0x30a46504a778be6 0x16bc05d855b14ee) (w 0x15f22adc5c10b62 0xaac0b681af0b2e 0xce443783790be2 0x30fc17f85570aba)) (q (w 0x2ec2ad8c3b0596 0x21be61485b10b5e 0x29de2ab83b30ab9 0x30ee3dc85ff1041) (w 0x89448882db0f11 0x1f9216dc71907d2 0xb6e16d8ca18bfe 0x1c8c3ba83e91221))) (q (q (w 0x17fc3e949118f5a 0x30ec48882db1947 0x27427d80e10286 0x1c0c1b98491095a) (w 0xc44291833b06ae 0x73c5258c85031a 0x95c0b8816f0016 0xd6216dc0bb0596)) (q (w 0x72c5d98c6308c6 0x7f416d4373800a 0xb2c12b8171039e 0xdcc0e783030176) (w 0xecc1e0856b0a86 0x5bc19983bd0772 0x29dc165825702e2 0x150a16dc5250176))))))) (q (q (q (q (q (q (w 0x7f410185950a46 0xebc55e81cf08c6 0xb6c2aa838f0726 0x22640b781710be2) (w 0xccc53b82cb04ae 0x16bc05d855b10de 0x1c7216dcc290b62 0x1c9a1b9c06d00f2)) (q (w 0xdce1b9877900d2 0x2f9a1e0c3e90b11 0x32443ce470387ca 0xf9461b84ee90df) (w 0x2f9e065845c9223 0x1f1c3bb814d0e49 0x1d242598756986f 0x1de407287608967))) (q (q (w 0x15b42ab4c918f5a 0x329e1f88718994b 0x9a444c82ff0555 0x2ec16d89fb0be6) (w 0x285216dc5b10b5e 0xf941e34ca98196 0x32b610c87c09957 0x160e2c1858507ca)) (q (w 0x1e2c31cc6390d61 0x1e43bb478b867e 0x2ac44484caf8f82 0x1c1c2f24cb18b62) (w 0x32ce59883588e0f 0x1f0a65ac5030a45 0x147265bc7c9067e 0x20c42884cb98a06)))) (q (q (q (w 0x32f622484329977 0x187a4c5c98b0ba9 0x15d46294b7b96f6 0x33062b88556997f) (w 0x1f7a2e9c98b0ba5 0x249a4c5c3e707e2 0x10342cb4cc38ada 0x331e38b83c6998b)) (q (w 0x2682664c5690b25 0x1c5c1e54ccb885e 0x333e6148a84999b 0x18a668c5c10c41) (w 0x26e04d80a10776 0x138a1ddc3bd0af1 0x334e4ee8333066a 0xeee31083bb0c45))) (q (q (w 0x33562358a4901ad 0x1052204c40913b5 0x335e1dc83770b16 0xedc46488ed09c1) (w 0x12b266cc4551606 0xc266dc39b01fa 0x164a007c36b001e 0xf942764cdd835e)) (q (w 0x30a44f784f499bf 0x9c413485b099c3 0x3396293858499c7 0x147428d836d1249) (w 0x23ac1e24ce78a7e 0x2ac419c48eb88b6 0x15a457b887299d3 0x188466c862495ef))))) (q (q (q (q (w 0x33ae297859299b3 0x1882676c0550215 0x1662677c5cf05d6 0x103427a4cf1835e) (w 0x33d62b4862099e7 0xd6a67bc4110671 0x10de21b8b09000e 0x30ba67cc2f70c45)) (q (w 0x29a416d4cfb96ae 0x133430f4a698a06 0xde41b7885099fb 0xd64003843299ff) (w 0x340e1cd800a9a03 0xce2682c8b703ed 0x73a683c56b0a62 0x1892684c18b060e))) (q (q (w 0x14d419c4d0b8962 0x343e18681949a1b 0xf5a688c28f08d9 0x2141eb4d13872a) (w 0x17fc3c440858806 0x11e43a54d158eea 0xcdc20c4d178eaa 0x345c3a34d19866a)) (q (w 0x11a41b88a509a37 0x347e43385109a3b 0x7d41e38a7d0f05 0x1de41b983e71112) (w 0xdca3b8c7710e3a 0x315a444c4010826 0x11ac2d780b30516 0x29f65588c29084a)))) (q (q (q (w 0x315e23483710be9 0x3486183830f0ee9 0x222c38e81570efd 0x348e2b786249117) (w 0x234a692c4c71151 0x13f2693c4fb0902 0x1e43cb4d29936a 0x188c2e883389a57)) (q (w 0x17460b889330772 0x336431183b91365 0x23ba4d9c3751052 0x119455d48ef890a) (w 0x12e02583b49577 0x30da1dac3010e7d 0x67c007488b9116 0x67e2e38a92801f))) (q (q (w 0x3002549c3fd193d 0x122462b4c0186ea 0x315e0b68cc2986f 0x2f82556c3331559) (w 0x34241484be18992 0x36c00380de9987 0x37e2448bae81b7 0x15e25b4c4cd16d1)) (q (w 0x2ac44cd457983c2 0x2be60118af89337 0x2ebe00280070215 0x12aa684c22b1989) (w 0x140c5384d2d8962 0xe546354a7190a2 0x1f941f387369a5f 0x34ce19f85129a63)))))) (q (q (q (q (q (w 0x204a69ac3af0739 0x297a69bc7e5067e 0x2cc42a34a5f8546 0x149c4134d398a3a) (w 0x26b427e4d3b9026 0x2ba269ec9d909f6 0x15c0e74d3f87ba 0x14b26a0c5570aaa)) (q (w 0x115c05e46c98d92 0x9ce13985f0817b 0x115e39583e90fb1 0x188a6a1c5270f0d) (w 0x32cc2914d4585f6 0xe041c189c09967 0x141cc862a9383 0x14242d684ae9a8f))) (q (q (w 0x352e058810c9a93 0x35362ba85d31715 0x26d26a7c4c50c49 0x1bb404b4d5189b2) (w 0x1a2644e86888ddb 0x178a6a9cc850015 0x10ac2d74d558a4e 0x35662158a489aaf)) (q (w 0x2a3a6adc0ff0959 0x174c3104a8f8736 0x11bc1b789ac8ba7 0x2fd42ea49ad88d6) (w 0x17ca5fac3bb0ba6 0x17d26aec5cd089e 0x1c726afc37706ea 0x10746964d618436)))) (q (q (q (w 0x358e0c38cb29a5b 0x2aa6b2c5270a21 0x15c4d340ab867e 0xc2c3a04d6780a6) (w 0x35ae188873c9ad3 0x17ca5f6cbed0015 0x5f43cb4d6d8556 0x18642c94d6f8fb6)) (q (w 0x26cc2cb46198be2 0x8c429e8d718bea 0x15cc66c85949ae7 0x17ca6bac5cd0672) (w 0x35c429d8d75174e 0x18842c685f0974f 0x35d641b81f69ae3 0x1d8a41bc8370a21))) (q (q (w 0x4cc4438d7781ca 0x35e6065873e910f 0x2d326b8cd71174d 0x2dcc6b84d7b8a5e) (w 0x2e9e5d3822d1ae6 0x17042f84d719172 0x35de0778d769ae7 0x35c4118853d0c31)) (q (w 0x2e9e6098619974e 0x1862609c8c909f1 0x17b45c54a339466 0x8b430c85930bdb) (w 0x18665d38a3305e6 0x28ce30286010f6d 0x1c625d3c0cb0e8d 0x3bc3ac4d7182a6))))) (q (q (q (q (w 0x39c3ae40e981d2 0x35fe5d3873e9afb 0xf1a6c0c17d1245 0x310a45bc1f5116e) (w 0x5f4408463d8c7a 0x10142cb4d838f4e 0x361e2158c549b0b 0x36261b883791199)) (q (w 0x362e1b683751199 0x2cc00583971a39 0x356446685b30a2e 0xce45e2845513de) (w 0x28246c389a71b12 0x9f26c6c42b0956 0xfc4a74d8f8196 0x14426c8c1f703e6))) (q (q (w 0x275a2cec5e30b3a 0x178c44785110b72 0x275e42388bb0dba 0x33026c9c24d1639) (w 0xcfc55a4cc1838e 0x1b7e36f8510956b 0x9fa6cac2190635 0xa8c06b4d97848a)) (q (w 0x1f626ccc009000a 0x1e44914d9b80f2 0x85c03489209b3b 0x265c38f87cc9b3f) (w 0x8e60d782388e3f 0xf224cbc0b308d5 0x1a40994da1867e 0x12d625a869c9b47)))) (q (q (q (w 0x28fa6d2c39b0ab9 0x12e425a4a3f88fe 0xce40ba8b30896b 0x29d60c68a748973) (w 0x2b920d2c1a50d91 0x19468946c981fe 0x369e0be851095cb 0x159a6d4c43112f1)) (q (w 0x69c5a643ab8756 0x36ae1ca8a4a8acf 0x36b603e839707ad 0x293a6d7c0ed0c51) (w 0x14bc2f84a4f872a 0x15ee556857a9b63 0x15ac6d9c38b0ab1 0x36de1c785589b6b))) (q (q (w 0x13542044db98ad6 0x16426ddc4fd09f2 0xf026dec54506e2 0x2ac421943c1844a) (w 0x58c4544dbf8b6e 0xfd45564dc1898e 0xcdc2618b9c955b 0x171415385f2973b)) (q (w 0x37162998cc89b87 0x4c26e3cb1311d9 0x13d26e4c6510576 0x26cc27d4dcb91a6) (w 0x14ec6624dcd89f2 0x2d1424584f89b9f 0x37462dc8872968b 0x188a6e9c4510c45))))))))) (q (q (q (q (q (q (q (q (w 0x185c2f74dd58b82 0x1fb630287ec9baf 0x165449583bd0671 0x36be0758dae9bb3) (w 0x13a26edc4c3137d 0x26fc27e447f88fe 0x377626a84d911a6 0x26fa640c17d1901)) (q (w 0x377e27d84fd09b2 0x25626f0c5730671 0x140c2ad4de38b9a 0x379e50889889bcb) (w 0x188a0dec1bd03e5 0x15a42ca4de98b8e 0x37b620984fa9bd7 0x376255fc413157d))) (q (q (w 0x10042cb4dd9889e 0x16bc21882569bdf 0x37ce44081f49be3 0x31aa6fac5031965) (w 0x37de2ae896500a6 0x37e60ee81e70ab1 0x16542cb857716a9 0x102e2058cf68aef)) (q (w 0x9bc3104b558aee 0x2c4c66c4cf784e2 0xde45c94dfb8b2a 0x2c0a5c9c6651ae6) (w 0x19946b98dd506f2 0x37fe1258b1c9bfb 0x10444c44e018a06 0x179c22085be9c07)))) (q (q (q (w 0x10442cb44418bc6 0xa4c5674e058a62 0x381e29f8338959f 0x1fd2704c40d1551) (w 0x1d6a705c5fb0bfa 0x19f41244e0d8536 0x383e19d85208cfb 0xe001864d01e1)) (q (w 0x4d4078c88103f1 0x2b6056867c8c9b 0xa6433ec2210639 0x32c4f48a5a9c23) (w 0xb9e34482e693d3 0x2572344c049024d 0x16b416d4e13867e 0x15042fa4e158b56))) (q (q (w 0x78c6754e178672 0xf8c5114e1983d6 0x1cc219ec33d08ee 0x11de4c5872707ca) (w 0x1ea24c5c5fb1001 0xde42484e1b8bf6 0x38762f985f1089e 0x14f470fc2330b2d)) (q (w 0x34ac3b94e21880a 0x388e4ab873e9a57 0x383a712c9570e85 0x35fc39d4e0f82ea) (w 0x4d2714c4591c4f 0x15bc6d94e2b80f2 0x2dde2e08b769b67 0x38b63018607102d))))) (q (q (q (q (w 0x1b32717cb9f0aa9 0xb8c0b54e319976 0x21fc18d82a1053e 0x15a440c4e338432) (w 0x97c0564e35903e 0x38e630388009c6f 0x1f7271dc2191005 0x254271ec7d70c0e)) (q (w 0x1c8271fc21700da 0x85c720c7350536 0x195a721c31b0632 0x86452a4a97952e) (w 0x1f04036872494ab 0x29543698cde9c8b 0x337c3698a369c8f 0xf945fb8cde9c93))) (q (q (w 0x337c45a887e97ef 0x12ec25b86a29c97 0x393632d8c428977 0x3682289cd750a25) (w 0x2862682c17d1a0a 0x17fc3fe4a199066 0x190e32186449c9f 0x1e6a322c52f0be9)) (q (w 0x18ba3f3c7e70196 0x184446b4e5185c6 0x18043fc46138c26 0x4323face2d0fea) (w 0x43a086c005000e 0x7b2087c005000e 0x17342f941ed85a6 0x394e30287e09c5b)))) (q (q (q (w 0x165a727c60b1c9d 0x14fc6c24e558a66 0x9740564d858466 0x1a06340827e9caf) (w 0x11fa72cc4ff0a29 0x1afc055447f87c6 0x5f469940ab8e2e 0x1ff4303881a9a67)) (q (w 0x11e42f34e0b9c16 0x38343b64e5b8536 0x1e5c14d87e29c1b 0x397e0aa87609cbb) (w 0x38ba602c5251809 0x385a717c3390ade 0x17142f84e179742 0x398e0a4875e9cc3))) (q (q (w 0x1e02732c1b11291 0x205a733c7791b42 0x205e51987bb0c12 0x1d82734c2f31a99) (w 0x39c5634e6b8292 0x18243ee4e6d8706 0x35543de4e6f8f5a 0x2062738c7b50f72)) (q (w 0x1dd2739c7bd0c12 0x1c6a73ac7830c12 0x1fea73bc149029a 0x1fca73cc8190c0e) (w 0x39f64058e7b8c0e 0x1dea73fc1911a71 0x196c38b81331cce 0x1e123bdc6d70d9a)))))) (q (q (q (q (q (w 0x17fc3db4d619ac2 0x18242fd87be9ccf 0x1e4c30487a09d03 0x1ee40e088149d07) (w 0x1cdc2b087309d0b 0x1e222b0c7230e5e 0x1c72743c7830bf6 0x1dd21f0ce7707c2)) (q (w 0x1ee273bc7ad00f2 0x393c07d4c7598ea 0x1dd4305877c81f7 0x18142ff88249c9f) (w 0x1efc2fc87ba904b 0x157c4e84825904a 0x5143b249d18376 0x3a2e70e86229d13))) (q (q (w 0x1eee301860b0f75 0x1fe2746c14f0e85 0x1eee3dd87b10c0a 0x1d023fcc14f0e75) (w 0x1d4a747c7490c16 0x1e4a748c7490c06 0x1ce2749c79b0c16 0x1ce274ac73b0292)) (q (w 0x17fc3a04d719ae2 0x1d1274cc7571d2f 0x17ec3a74e9b80f2 0x310a74fc7571d3b) (w 0xf943a84ea180f2 0x3a9627687451d47 0x3a9e38c814d0e75 0x1242733ce811ccd)))) (q (q (q (w 0x35cc3328c290a82 0x205430487b88a83 0x39a60b88e689d53 0x2b62755c5691a81) (w 0x3ab625684af0b5a 0x206e7408e671035 0x3a063da86091015 0x12c4098885d1d49)) (q (w 0x3a9625784a701c2 0x4d409880791921 0x22465d588909d5f 0x11ba758cbab0bb1) (w 0x2fc423645198a32 0x2fc604f83510b5a 0x331a488c0791221 0x11b2663c6cd07ce))) (q (q (w 0x7342ae4eb386a2 0x2ea61798ba89d6b 0x3ade3d6860b0fad 0x1266235849908dd) (w 0x2ae275cc35110e1 0xd4446385950766 0x3af61f287449d77 0x3afe3ae80e70f61)) (q (w 0x18242688b6f0e9d 0x2fe2760c7411d1e 0x20fc3b14ec38436 0x6c428e4a299452) (w 0x225c0fa4ec5830e 0x3b1e0818d86912f 0x3b2639a806d0fc5 0x1c7a733c60f1ccd))))) (q (q (q (q (w 0x9dc714471f83de 0x39a630c8e689c53 0x35324e6c4d31399 0xcd46e74d4d82e2) (w 0x367e0a58d9e9b9f 0x16ba0a2c1451cd9 0x171c4e64e6d8a06 0x2d561178b54939b)) (q (w 0x2faa0d0c1550341 0x2fe25f5caf9004e 0x1ef4391821b0a4e 0x1d3a5fcc7b90f6a) (w 0x7740e84ecb8c12 0x3b3e2fc87569d9b 0x1eb2768c33b13e9 0x1d5a769c7b5067e))) (q (q (w 0xcec4b14ed58bfe 0x1ccc30287229daf 0x3b6630287408e67 0x18243a04edb8ea6) (w 0x182c3944edd8e9e 0x86c3974edf8e46 0x1032742c1c11d0a 0x28b439d4ee18982)) (q (w 0x3b8e26284fa945b 0x1ebe3d784790f65 0x1dfa772c30d0e79 0xf861f0872b1d12) (w 0x1fba744c0891a8d 0x1d4a3f7c80908f2 0x7fc1eb4ee79d9e 0x109452841ff8ab2)))) (q (q (q (w 0x334c6c584fc9dd3 0x26d45284cd3890a 0x129a775c42b1506 0x182c3f94eed8856) (w 0x18144024eef8f6a 0x18143dc48058f66 0x200a40ec81d1de3 0x1fae40f87eb08f2)) (q (w 0x208c779c6050f79 0x11e43f687ae9047 0x1ef23f6c8051046 0x182440047af8f5e) (w 0x125a77bc7b31deb 0xe6c7524497908e 0xe6c4d34ea58856 0x33e06788f69df3))) (q (q (w 0x23de74687f90eed 0x28404e805d02d1 0x2860d5819480bb 0x6520d5c3071d31) (w 0x2244758829102de 0x3bee18788f6832b 0xa2c77ec4550b65 0x26a277fc9ad09ca)) (q (w 0x2b644d44f01872a 0x1f46a34f03872a 0x3c1e18087429e0b 0x119c47683ff07a9) (w 0x1f41cb84af095a 0x3c2e32881349e13 0x8641f280790bbe 0x3c3e300874e9e1b))))))) (q (q (q (q (q (q (w 0x1c642ef80691e15 0x1a722efc219194e 0x216471984eb088a 0xfb4423868d0d9a) (w 0x28d432a865107d6 0x19bc18d48598262 0x3c2478687448cdf 0x3a3c05f873b0bbe)) (q (w 0xc0418780d90e86 0x24183873d0356 0x134457e871a81b3 0x1c9c1cb84ad0962) (w 0x12c453145df8e46 0x298e25784ad083a 0x2f225f2cbe50b11 0xc1c7474bc980fa))) (q (q (w 0xf94072877a994f 0x32bc3e084eb0ebe 0x12b478284b109a2 0x1f2c3e7839b1b0e) (w 0x3b0c39286090c0a 0x18143e7477b8eee 0x11e43a38d870f9f 0x1f243d585270ef6)) (q (w 0x13ac57f87468ef7 0x1074258833b134e 0x12bc25683d5102e 0x38ce1cb807d1792) (w 0x12c42688afd0ec1 0x18243ee839b095a 0xf942ef8e330f5a 0x8647618be507ba)))) (q (q (q (w 0x394c3d645df8a4e 0x12b42588bf718d6 0x141c40b839b12ca 0x11e43a3846b0856) (w 0x86429385df08e2 0x24744f245df8e7a 0x1f6a719c4b109a2 0xe041cb89119222)) (q (w 0x394e10c8e33095a 0x11ac2158605101d 0x394c23884790e8e 0x1dec2ef87b50f02) (w 0xc0406c830f194e 0x3bec183873d0356 0x2f2c00540d98602 0x3b6c23884790e8e))) (q (q (w 0x3b6c08c8edc8bbf 0x290208cc00b0e8a 0x141c40b877b872a 0xf9408c8e8e9797) (w 0x1cf4293821917ca 0x364183874d0bbe 0x3661808efb1e0e 0x1ce208cce630eed)) (q (w 0x177e05f873b10b2 0x1c9c3048d130e5d 0x28404e485997f2 0x16b414840a192d6) (w 0x1f84258855d094e 0x18243028afd0fba 0x2841eb87ad0ec2 0xf741f285df10b2))))) (q (q (q (q (w 0x2b0c7618be50526 0x15410c80e10a4e 0x3f40818053008e 0xc1c3a1804d1d1e) (w 0x11e06c83010e7a 0x351c09980790fb5 0x203c346842b0ca2 0x38cc302831b094e)) (q (w 0x1ed47408781123a 0x15410c80e1008e 0x13474780fd0206 0x6ac39e83070e86) (w 0x25b2023c0d90602 0x3b74752842b17fe 0x28605f873b1db6 0x10ac283855d102d))) (q (q (w 0x11e43a380a108d6 0x3a3c081804708e2 0xc1c06c805500a6 0x11ac3a340478356) (w 0x218a050c47108f2 0x13fc28285b91da2 0x177e5e585b70b66 0xc6c25b84970d21)) (q (w 0x1d8430282d915fa 0x2dc05c85df0f5a 0x241459385270216 0xf741f283eb07da) (w 0x864307852717ca 0x1e041c0891087d7 0x2e408089a9107a 0xfac0058e811c66)))) (q (q (q (w 0x2821f5c73d0432 0x3a3c1f5895b1346 0xc1c06c8743008e 0x1cea023c3010356) (w 0x1d0c023814f061e 0x3692023c7510602 0x10942d940d98396 0x1eac30587c48357)) (q (w 0x11e186804687d7 0x4640aa814f0eb1 0x125e26884aa8233 0x1ce22efc3011df5) (w 0x182c3fb47e182aa 0x11c3aa480f8f72 0x2166268876c808f 0x1d5a482c25316f1))) (q (q (w 0x15c5d849118bfa 0xa86150867c923b 0xce233ec6070e9d 0x25645ee89a3955e) (w 0x2c9e29f817295fb 0x35325bcc5691b79 0x2ec6755896703be 0x1494148896b1991)) (q (w 0x211c2f285e10526 0x16e425884eb0d9e 0x2f2e2b486210c4a 0x249c0d681b50521) (w 0x25ac0dac5691992 0x77c755496b8522 0x18746e34bdd92ce 0x12c44f2820d17f3)))))) (q (q (q (q (q (w 0x340c2574da585a6 0x11c423c8747019e 0x30c61368c30819f 0x1d4a681ccb70f81) (w 0x33326dec74f0c02 0x1b343e08caf1a06 0x333625884eb1b4a 0x11c1838bb1102d)) (q (w 0x36961868ee70a0e 0x16426e3c3071db9 0x149449382370822 0x178419c816f02e2) (w 0x15342dc84550bb2 0x94c42385b70b66 0xe6c275800b0d9e 0x282425780cf0962))) (q (q (w 0x11c6e383010956 0xf4a719cca71b4a 0x17fc7694e5392b2 0xcec7298d379a6e) (w 0x13ac36686bf08b6 0xe6c23c84ad0962 0x10ac213800b0e8e 0x38ca731c41d0862)) (q (w 0x11c1838e63061a 0x38ce6e38da5194e 0x2fc7578a9b0ee1 0x1c5c3108bcb0b92) (w 0x834129863f0cb6 0x2c36b86cd199a 0xe6c2758b3b1626 0x12c426888ed0702)))) (q (q (q (w 0x12ac25780cf1326 0xc1c2b48ca70602 0x38cc186873d061e 0x33e0238dc71b4a) (w 0x25ac3108cf705f5 0x2fc2d385ad0392 0x298c2aa855909a2 0x1d1c1cd847910f2)) (q (w 0x33c218842b0016 0x38cc2b48307061a 0xc046538da51b8e 0x24443a440cf808e) (w 0x21e618388248ee3 0x18aa488c3070f75 0x205a5e5c055009a 0x3e417d4ccd860e))) (q (q (w 0x128c0058af70c4a 0x2ec44b0855518a6 0xc1c4888ccd0ad2 0x11c180850710f2) (w 0x2e42db4879819e 0xc1c4424911816e 0x2ec45de80ce9763 0x107425884a6977b)) (q (w 0x1b04366845b09d6 0x314e09986550ca2 0x1540818e7500f2 0x2f2c737833f01c2) (w 0x1d1c23c800b1d02 0x2ec40678bbd0e7a 0x10ac5068edc977b 0x14145d88911177a))))) (q (q (q (q (w 0x2ec618680cf10f2 0x345473b80791941 0x34dc68a8c53177b 0x2f2e3a38d4708f2) (w 0x2f2c2158eff094d 0x3f42ac85690ad6 0x15402680530206 0x139c183873d0016)) (q (w 0x2ec402380cf01c2 0x26325e5cca710f2 0xd9c21d8421074e 0x178422d84eb09de) (w 0x194442386c10d9a 0x34545de81330caa 0x1cf424d81951a6e 0x128c6fc44218b72))) (q (q (w 0x6d40d781731872 0x1d1a0dac5c912d6 0x6d40ca89a10842 0x41c08085b30142) (w 0x29405b80b10172 0x33c07080471796 0x329c43c8bb10b36 0x55c38c40a1861a)) (q (w 0x2862ef80a0819f 0x35120cac4051b59 0xc3c5d741b596f6 0x177e1c489be8843) (w 0x21e61ca8b8713e9 0x27da4b5c8cb15d9 0x1c5f5498d8236 0xccc2b78aa09763)))) (q (q (q (w 0x6ae2e381aa9797 0x16da5f5c05107b1 0x129a629c253085e 0x28bc2564ccd8722) (w 0x8644684d45872e 0x10b44bc4da590fe 0x33366668a1292f3 0x36b6509839b094d)) (q (w 0x2a92719c42311a5 0x2fc13d4e63884a 0x3abe1c489b49d4b 0x234a761c3550015) (w 0x10044e6c3f5139a 0x3b4e18e87429da3 0x2494100801f0321 0x14c42cb852106fe))) (q (q (w 0x806184873c803f 0x249646383b1156d 0x73a77dc3451191 0x5f44474eff923a) (w 0x26d42158a829e13 0x13d2785c481175a 0x109c5094f0d938e 0x3c244064f11866e)) (q (w 0x40c5954f098f46 0x3c4e63688cc9657 0x17cc4fd89c90b61 0x3c5e2a683d29e2b) (w 0x1d0278cc52f16b1 0xdb4234491b9236 0xe7e1d7839e9e37 0x258a78ec4271539)))))))) (q (q (q (q (q (q (q (w 0xee42aa4f1f86aa 0x3c8e71287949e43 0x32bc3e48d810f29 0x8c2364f258eee) (w 0x8643a84f27804e 0x52c0a3871a9e53 0x3a9e753874a8e37 0x3cae400814f0f95)) (q (w 0x1c9a47bc8f70e95 0x3cb63ec87c102ae 0x13b2795cf2b0f05 0x331e1f3806d198e) (w 0x1c52067c0cf0e95 0xef42a24715876e 0x37e438a4f2f876e 0x3cce0b98f318762))) (q (q (w 0x3b9279ac14b0e31 0x103c27e4f3780f2 0x1c3e059870e9e73 0x1ce279dc1631bbd) (w 0x73c2ac4f3d828e 0x1484688801e9e7f 0x19f633e87489e83 0x1dfa7a1c3b70b21)) (q (w 0x4643e38765028e 0x316405985b68233 0x23740984f4588d6 0x3d262b48b129e8f) (w 0x140c1de8b1909c1 0xccc5db4f4b966e 0x1de41f28784976f 0x3d3e14f862e9e9b)))) (q (q (q (w 0x11b27a8c16f05f5 0xa1478a434d869a 0x14d463e85050b62 0x17042f786651192) (w 0x200c22b8af4850b 0x18ec2c14f538f8e 0xa4631458390fe 0x140c1a58b3108da)) (q (w 0x3ce60b28f389eab 0x15a45a08b3b0671 0x3d5e24288c89683 0x3cba72fce5f0f81) (w 0xc727accbb71e96 0x3d763a18f5b9c46 0x13ac2748ea31cbd 0x3a8e75184e89cbf))) (q (q (w 0x3cf63a18f3d0e75 0x2d6e79789b516b5 0x1f4a7afc3e915e9 0x35a27b0c76f028e) (w 0xbfc3a04d699106 0x5f43904f639106 0xe0c6634f658e5a 0x265e4cb8cd49ecf)) (q (w 0x3da644183090e81 0x1c9277ec4491df9 0x3d9e3e087cb1ece 0x14827b5c1d105a1) (w 0x8645fb4f6d8352 0x13b447a8f669edf 0x3d9e3468f5a91eb 0x29424ebc29b13ad))))) (q (q (q (q (w 0x1cea7b8c449089e 0x5f43d14f7380f2 0x3dde10c8f75901a 0x11545c489fb1ad9) (w 0x33fc7aa4d6d8892 0x237646e8e2a9eab 0x3de63e286070f95 0x13f2611cc230f35)) (q (w 0x24827bdc40f02ba 0x1a6a7bec06b044a 0x1dc03880a908fa 0x223c13e852909d6) (w 0x23544eb88b303ee 0x1a34348869510a6 0x11f614d817d063a 0xce2294c30b0231))) (q (q (w 0x2c6426b83091eaa 0x3a3c3b885031e96 0xbb45938b748d37 0x135c5ad8b4105d6) (w 0x1a42593c77109a6 0x1e5c6b7887f13ae 0x16225adc7db0a4e 0x50c37884fd07ba)) (q (w 0x8646b78b5b13ae 0x1f7c3ed8f570a4e 0x1f043f18e5d0f2e 0x203464087309e97) (w 0x71433586a69903 0x75c0bd83850686 0x7dc1e383c903ea 0x1cb41f4806d0b0e)))) (q (q (q (w 0x71629389d682f7 0x5f40e28ec903ed 0x1c5c4968c8102f6 0x1a34348869310a6) (w 0x3dec7128791063a 0x12141af873d08b2 0x1d9c750878082f7 0x75c0be81c483af)) (q (w 0x21fc34686910ca2 0x1e431e41d78536 0x75c3b687871b06 0x1cf40bd87510432) (w 0x21fc0e2869082f7 0x1fcc3fb829b02fa 0x220c464817b0ff6 0xc2439e8f4b0a92))) (q (q (w 0x19f434d8e8f164e 0x1b433b417b8ee2 0x1c9438f81c587d2 0x5ec3a141d78f9a) (w 0x388c7af872082f7 0x19447b343439ef6 0xd0c3b980791886 0x23247ab85270432)) (q (w 0x1d6c3cf87950f46 0x3d2c0bd879b0f4e 0x3a3c59383090e7a 0x5ee3b8867d0d36) (w 0x5463ac81510e39 0x13f4204871b0616 0x50c3b884d31eae 0x1e540be81d68687)))))) (q (q (q (q (q (w 0x3d5c29384fd0812 0xd0c3e487d10f9a 0x1cf47a5817b0286 0xc2434d8b2709a6) (w 0x5ee3b88e8f0cfa 0x1f8c72e8b5b0fbd 0x11fc16f88c083af 0x1a44367831909d6)) (q (w 0x847938a028687 0x1792010c46d06b6 0x2a401084711402 0x22ec784827d017e) (w 0x84c1078343108e 0x5f423e820d0e3e 0x1dac40688030536 0x75c1d184b1103e))) (q (q (w 0x1a440be89d68043 0x392c43f87ff1072 0x389472543438536 0x12c40108343100e) (w 0x860eb8bb71106 0x1e7c3d185271edd 0x843d3835b8f3a 0x138439e8f5903ae)) (q (w 0x1dc42588f710612 0x2edc33e869b1d1e 0x1f843a5402182f6 0x863a1817b0042) (w 0x1d420bdce390fe1 0x19ea1a1c4b10686 0x1e1c10c8cdf00f2 0xe1640f88071b06)))) (q (q (q (w 0xc2c1c2834306b5 0xc2439e8f5503ae 0x137c258867d1682 0xbbc58184db09ba) (w 0x75e3b880211d1e 0x75c747830b11ed 0x863b8802109b6 0x1d0a0ebc4ff1c61)) (q (w 0x8674782ff0042 0xd0e2b48cd90a89 0x2e4a142c4870509 0x5143bf435b835e) (w 0x1d9440088030e56 0x113c6b641458fe2 0x279447a87c4870b 0x11f638f8d7108ee))) (q (q (w 0x5cc29e8cf11ae5 0x28c23e814488ff 0x11c411c81b30e8a 0x170429b89fb1ae6) (w 0x23fa0a2c1690e7a 0x25dc0a28505057e 0xedc1df8d6908fe 0xb4c30e82eb05da)) (q (w 0x12c41c28c7309c2 0x8414285c11d1e 0xb420a2cf690ee2 0x334406b854f021a) (w 0x385460483290276 0x34741bb8c7d085e 0x3a3c24388c90bde 0x5142ad869b0b82))))) (q (q (q (q (w 0x1f32086c7710042 0x1d2c6b889e517ee 0xa1623887450e3e 0x1ffc0be80cf1205) (w 0xe1638f879d0f8e 0xa1223ec53d0b21 0x1dda142c525006a 0x1b5c3e2875f1c9a)) (q (w 0xdcc1c28e5f13ca 0x35cc0d980a30e3e 0x5a423e835b050a 0x27ec2388d690232) (w 0xbb41db83bf02e6 0x1384169861d05d6 0x4345db8f7118e6 0x3a3c25883090e7a))) (q (q (w 0x840a2869b0b82 0x43674782ff0ee2 0x17bc29a85051e29 0x1e120a2c5c116ae) (w 0x3d4c23b8583025e 0x222c38f83731e4a 0x47c63e8035017e 0xb4418580e1023a)) (q (w 0xc2412682390e7a 0x156c2b8854f02e6 0x27e42af84b1028a 0x335c2928dfd0526) (w 0x17bc29d853509b6 0x2c0c2e084df16ae 0x136c5c282ff05de 0x8408684df09ba)))) (q (q (q (w 0x3a3c18387711d1e 0xd64198d948043 0x10da086c71b02a1 0x271c0108a511ee2) (w 0x47e29e8c16823b 0x116a097c33f0e99 0x177c5cb41458d42 0x22620a8c4870802)) (q (w 0x5f434042398502 0xe161168576850b 0x17d221bc6a91579 0x14ec0f385ef144a) (w 0x165223fcdcf193e 0x16ca26fc56d1bf2 0x170c22485f31392 0x177e47084608aef))) (q (q (w 0x6e013801b06fd 0x103446489bf08fd 0x1de21bfc4d309ae 0x11fe3ea87971952) (w 0x18f6203858b1529 0x19ae098883f1af9 0x2fb233bc0690269 0x231c1fc807d16ae)) (q (w 0x8c5d8469b8e12 0x9c613882aa8d43 0x1b64353c8330265 0x1f41ec46a981ca) (w 0x1c6e1d983388db3 0x2e8a3afc0d51841 0x1dae2fa85f30a76 0x150a3cdc3f1012d))))))) (q (q (q (q (q (q (w 0x22cc27547c598fa 0x39409947d58d2a 0x20fe6f981348fc3 0xf9451348c180d2) (w 0x6744a748e19c56 0x7d40538043002e 0x18fc09a813303ee 0x27a47ac2610cb6)) (q (w 0x10c31a494f885a 0x7dc0fa80a7002e 0x19444298e2b0266 0x15d4620463580f2) (w 0x27e62e68a789393 0x287a483c90709d9 0xc6a501caa903ce 0x23d634b831d11ea))) (q (q (w 0x3732512c5251cb5 0xee42ac4b2789b6 0x211c34686f29683 0x2b7a379c6550ca2) (w 0x5bc2a34adf8d1a 0x2e161728d9496b7 0x2e8e32a88bb1b1d 0x2ec61ba836f13e9)) (q (w 0xf6a417c21b105d 0x177c09b4bf79272 0x2d7429989a2982f 0x30861998337080e) (w 0x28a5bace0716e9 0xe720f4c1e303d2 0x27ec3864c418762 0x17ca386c5f304de)))) (q (q (q (w 0x326455c4c4395d6 0xce45548a7e9903 0x2f6264cca9312b2 0x14ec5684bd98a7a) (w 0x165450f85970ae6 0x14ec6eb4ad19bd6 0x59a66bc8ed1526 0x389c0984cf1827a)) (q (w 0x2c4404c83d89adb 0x388c7914d7d8b2a 0x46e08d82fa9b9b 0x281a6ebc40909f5) (w 0x2dfc256841d01c2 0x58427c4b7f8766 0x3dec6094df389b6 0x56c27c4dfd82ba))) (q (q (w 0x34742f74e0789b6 0x304a718ca791a3b 0x217c30f4c138dea 0x185c4c488c89c73) (w 0x3845594e4d89ea 0x397e2538c4b0702 0x1acc2308af30795 0x32c32a86570d82)) (q (w 0x15d45b64af39776 0x29945b8850896db 0x59a5b8c53d121a 0x173c2f74ea1845e) (w 0x3822784c58b02e6 0x342c2764e0993f2 0x1e3415786951166 0x1c9c3ec8f2d044e))))) (q (q (q (q (w 0x38647048ceb07ba 0x5cc2ba8a0316aa 0x173c5b889f90f82 0x1c9e322829314f2) (w 0x1c9c4ac8a0302e5 0x29e44fc8b710b9e 0x15d45ec8b728e4f 0x1e362c885f50bde)) (q (w 0x29e63c6853d131d 0x1fd2545ca8b0f19 0x173419c8a2f1196 0x141c4b385ed0be6) (w 0x27242ca81dd19a2 0x1e3429d8a791516 0xec462345ed8016 0x141c4b388168feb))) (q (q (w 0x7744e48cd116e7 0x311e53c85951516 0x173418587f50671 0x2462386210c4a) (w 0x8bc3c6853b0bda 0x2a2c4e48595044e 0xec452545ed94f2 0x188431285cd0672)) (q (w 0x27242f6878d0a76 0x3daa2f6ca791516 0x26b41858d991a96 0x31cc224830915a2) (w 0x23242b985690b1a 0x2d9c6778cd71606 0x9a40b8878d0a76 0x17b42e785f304de)))) (q (q (q (w 0x16342b488168b1b 0x1fd647686228b1b 0x173c2f9858d19ed 0x2324639458d8bda) (w 0x16346ea85771606 0x17cc13782a30fea 0x14ec29e85ed0b9e 0xfaa2bbc7270f1a)) (q (w 0x1eca2c6c17305da 0x25dc2f6c7f10c16 0xc6434a88b309da 0x2bc4169888b0b1a) (w 0x10041fb83fd07ba 0x3c222c6c577080a 0x16362bb858d0aea 0x16341498e2d12b1))) (q (q (w 0x15d466c458d8aee 0x26523c6c17307fa 0x205e1fe89591606 0x16362bb858d0f19) (w 0x16344ac85cd13f5 0x19ac3d8458d8aee 0x173c13785f28cd7 0x19ae514866a8f1b)) (q (w 0x173c335885f19dd 0xf7427686d70cb6 0x2fc4d78e268cd7 0x2654335874a932b) (w 0x188c2f984490546 0x25643c688170fea 0xff42c685cf0e76 0x15dc20284011116)))))) (q (q (q (q (q (w 0x19ae6f18e388b1b 0x16362bb858d0962 0x17de29e8cdd0bed 0x1e3630e861b1886) (w 0x18742fb82ab0cc9 0xc3c30d878d02e2 0x1e3417681df16e6 0x378c42f8cd88bef)) (q (w 0x33622fbc5f707fa 0x17dc335478d8ad2 0x35c406787c68bef 0x15dc2fb858c8cd7) (w 0xebc54a45778e4e 0x15dc3a245f78aaa 0x205e25884ec8e4f 0x146a42fc21915e9))) (q (q (w 0x15624caca7306da 0x39743e04a298c3a 0x29e6202859494e7 0x9ca419c8330261) (w 0xa9c730427384de 0x17bc13885f4854f 0x2a2e2a5882e84e3 0x24b43398ad18b0e)) (q (w 0x12f25b3c21b0cae 0x12f610c887f00f2 0x2482082c105119d 0x2ec12c48cf9c4e) (w 0x310e1f884ec96e7 0x234a623c3e509dd 0x335e27a86230b9a 0xeee0b885cf0775)))) (q (q (q (w 0x232426985311989 0x2b8e0d18ae28b9f 0x213266cc44f0921 0x16542c8820d0a4a) (w 0x174c4148b70909b 0x22840b785690c4a 0x337628485070a66 0x12aa364c4cf0d91)) (q (w 0x10ca677c5ab059a 0x342e22484a10172 0x111c2c9892b1bc1 0x35cc48685b3035e) (w 0x32ea6a5c5c10a7a 0x33a265dc68d09fe 0x33a6428850306da 0xf4a6b8c5690c49))) (q (q (w 0x10c44f94d998762 0x27ce5c384af1422 0x23c2d9845510e9 0x12840058101016e) (w 0x37861e983db13e6 0x2ebc22a82cd0b65 0x9450884cf0672 0x27cc2508de10116)) (q (w 0x27ce1e983b707b6 0x38a448189230eed 0xb4c17f888b0e3e 0x2eec73a4de185a2) (w 0x31d26f1c67511e2 0x31d60fb81f91d0a 0x378463a8ea71bc5 0x1d1c1fe8a1102ea))))) (q (q (q (q (w 0x269c5c38d490e7a 0x1cfc63188c303b6 0x13c043807d009a 0x1941e989f3000a) (w 0x17f42df49f387b6 0x116c21e859f1642 0x96221ec7010d7a 0x234a2cfc42d0856)) (q (w 0x2c7c35646bd9532 0x116c197841f070e 0x182438b86bf0156 0xcfc27786cd0c16) (w 0xcbe6e688ce8157 0xc6410e82211e9d 0xdbc5e2421d8636 0x3c2a110c3d707b2))) (q (q (w 0x33b4255441f890a 0xa6c3d546ad894e 0x3bc3dc48cf8f7a 0x2a443bf40ef8fee) (w 0x5b42ba8926963f 0x33b610c81f298eb 0x32626a4cbd70e4d 0x13143dd4c998ad6)) (q (w 0x18ec52a47bb904a 0x18940ef85568c77 0xc6c15a887694ab 0x5aa6f0c6970c7e) (w 0x2eac4394de385aa 0x38261fe895911da 0x386644b82b712a1 0xaf4353c6a70635)))) (q (q (q (w 0x38a603c8e19056a 0x1a41f88a970265 0x38b610c8e28952f 0xd26fbc3951bed) (w 0x86470c8133056a 0x18ee31d8d94806b 0x228271cca1d0829 0x20aa730cdeb0362)) (q (w 0x23d436b4e85872a 0x1e410c8cdf1e13 0x3c5603488969e17 0x27fe14d89ff111d) (w 0x1fda791c6030e91 0x21d44ce4f259992 0x3d2e03c83ca933b 0x384a7a7c0691245))) (q (q (w 0x35d60be80791aea 0xaba33bc14b0ced 0x234610b806911a2 0x3c9629285271e49) (w 0x6740ea82610ccd 0x20fc49188af1242 0x1b8c385859c833b 0x32c2ef8bba8b3b)) (q (w 0x12b44aa84ae8ccf 0x37664148dd892ab 0x2d02381c7030efd 0x1c0c3c24b41875e) (w 0x32b665687de8e07 0x243e715890f1e95 0x3d4e3f285fd0fad 0x115e23b84571005)))))))))) (q (q (q (q (q (q (w 0x2dba23bc2ef1e79 0x20243f8880109a2 0x20062ff860b0c12 0x3d563da85ff1025) (w 0x1cac3c78ea71e9d 0x10246ef4f598252 0x276a26ac4d502c2 0x135427c84fb0916)) (q (w 0xd9c0d2448b9582 0x24ac206849089ab 0x36c43228a1f08a2 0x234c5fd8a808c8b) (w 0xf6c1d783d893b7 0x1e3c491877e9503 0x3004464478f9006 0x10044628ee309f6))) (q (q (w 0xcec20e845a9bbf 0x3a36746874a9ebf 0x21fa7b3c87f0ea1 0x24ac679484b9096) (w 0x5a40514f6b8672 0x3dee0c68b309edf 0x1fd263fcc7f10fd 0x13aa3fac3350b9a)) (q (w 0x11e42774f7f88f2 0x3e0e03c88f49f03 0x3e1619a84231895 0x2bca3eac7d50631) (w 0x2d5c2bb4af3867e 0x2044c245778786 0xb441848b349f0f 0x1eac30487ca966b)))) (q (q (q (w 0x11e477a87ae9f13 0x141277ac5db0e8e 0x146662e842b0a32 0x3e2e2e384270b65) (w 0x46236cc6d91069 0x18243974f8d892e 0x18243b44f8f8e46 0x2cd42564f918eba)) (q (w 0xbbc07f84d10c4a 0x14a617485289f27 0x3e5618582ff0231 0x3b740a18ee31f26) (w 0x14a40828f3c9f2f 0x4167c9814305d2 0x27dc31285c717e5 0x4147ca84c513ba))) (q (q (w 0x3e5c0a18dbd1f26 0x41674f867d1dba 0x16ba294c33716b9 0x18643934b5d8b82) (w 0x3e560e38ca48e4f 0x26ea4afc4cd12bd 0x245c66649bb89b6 0x245e48b8dac999b)) (q (w 0x3dc2468c14b11a1 0xccc7974dad866a 0x51e0a386a89e5f 0x2672354c6191a91) (w 0x1436c499d866a 0x160e18a85828db3 0x38e26a4c4051af9 0x53c7854d7d866a))))) (q (q (q (q (w 0x2a5e10d8a969c73 0x397a5bfc3bd16fd 0x176c0504e5f91da 0x3c2e0a58f7c8143) (w 0x18f220fc487083d 0xcdc6be463d8802 0x1a410b86a69afb 0x11bc1ab85048d4f)) (q (w 0x1d1c05f842b18ba 0x4146de8a5b0262 0x386e70d87a09ee3 0x2a442f280131c6d) (w 0x13d271bc03d1b1e 0x85c4604f7d875e 0x262e4c588089183 0x1f4444f847914c5))) (q (q (w 0x14dc2824f978936 0x181e303880a9f33 0x1c1a7cdc30b1db9 0xbfc76e4f9d88f2) (w 0xef42bc82d09f3f 0x25dc3118cd11a16 0x24344fd85050a5e 0x3a7c6de88ff0b82)) (q (w 0x1d547d0cedd08b2 0x2d9c33b4fa388e2 0x256443a881f0e6a 0x2f0419c4b6787ba) (w 0x2d9c4658c6b07b2 0x1941008e2b0fc6 0x1b1c070865b1776 0x2f9c2188427140e)))) (q (q (q (w 0x1f4473c88190196 0x371c6de87870f4e 0x3e7c7cd8e9f020a 0x2d9e7d1841d1dba) (w 0x33425e0cf9b0e75 0xce47d2c623077a 0x170429b853512ee 0x148400281909f4f)) (q (w 0x15e41b781d11a96 0xb4419c83091136 0x188c6688d0b077a 0x3e9c2e084591b8e) (w 0x23fc2828fa1088e 0x7466de8e9f1dba 0xecc18c84ad1ef1 0x1b1c26b8aa10d2e))) (q (q (w 0x117419c849101c2 0x1484713836f140e 0x74416989770352 0x2f047d38d730526) (w 0x17047d08505088e 0x10747d18b6711fe 0x3a7c0828dc71b7a 0x3b747cf8f9b08b2)) (q (w 0x3a7c455875483a3 0x21c20e8cdbd03a2 0x36a4509800b004a 0x14841b78333199a) (w 0xde46de85b70a0a 0x194110457986de 0x86471c88f50fc6 0xc24275873d0dae)))))) (q (q (q (q (q (w 0x13144c48807103e 0xdd42bc84b10c2e 0x171c4558e79020a 0x36f42db85051d3e) (w 0x3e743bf422188e2 0x129a5b3c4b1098a 0x2966509833314b2 0x37324b4c9690ee5)) (q (w 0x176c7cf8d4b9b8e 0x196c7154fa183a2 0xc242f2873d0e16 0x1e543e380cb08f2) (w 0xda412e8ae29f47 0x1a342f185e50632 0x19441078219108e 0x38ac4908ca90caa))) (q (q (w 0x8047d3c0cb00f2 0x15cc5624fa98a16 0xf741f287a31f57 0x3ea43cc879d10aa) (w 0x3e8e2ed84591f46 0x21541ee8fab1e99 0x3e8c3bb877f08f2 0x4146e383391f42)) (q (w 0x296428285b91f3e 0xf0c2d985c70b6e 0x3e6c76e81d10bb6 0x29666de8e9f08b2) (w 0x296419983c31425 0x3d361078ae294b3 0x1e547c18e39053e 0x196c4238bbb0bc2)))) (q (q (q (w 0x3dfc03c86d70d9e 0x176c479896908f2 0x1e747d387c69f43 0x1cf47d08b671f3a) (w 0x23b4262835f0612 0x14142858a590962 0x36f42d985b90b6e 0x3e6c74f81051b8e)) (q (w 0x29660e88edd1f3e 0x3e867ce8fa70f39 0xabc1068e050e41 0x1e8c36b86971f06) (w 0x38e63ce8e391efe 0x227457186fd0881 0x5dc1078219108e 0x2374490865504be))) (q (q (w 0x38e40658bbb1952 0x142c1af860f1f42 0x32c7cb46fd80f2 0x176c30786fd0f2a) (w 0x2b8a37ec4c50962 0xc742f382df05c6 0x1b3c34b88470632 0x11e47bf8e4b0dae)) (q (w 0x1bf43bb877f0eb2 0xd7c26884c50962 0x1bf62cd82010a16 0x1e743ff833f0ccd) (w 0x16e45b38f9d00f2 0x141418485b10e7a 0x4146e38dbd0dfa 0x74476e8f9f1f36))))) (q (q (q (q (w 0x116468584b1083a 0x296424f8e9f098a 0x176c7cf8dc71b9a 0x3a7c266833903a2) (w 0x1bf66de8a59084e 0xc640ec826708e9 0x5dc03c89211f4e 0x38ac328868d11ba)) (q (w 0x169c30f41778196 0x1f243e3852314ba 0x2f9c238847902ee 0x19540ba833b0d82) (w 0x23741d1866715e6 0x1cf419c80791c56 0x32c213841d0612 0xe8e71b8bba82ef))) (q (q (w 0x1afc32d86870e0a 0x11d622e8a070d8e 0x3e7c74f810502ed 0x36f452c81d11dba) (w 0x5de6e3873f0dfa 0x80244ecdc70e7d 0x2d9e3338a5d80f2 0x296420e8edd020a)) (q (w 0x146c41c4e37913a 0x11e42ed84590fd6 0x237439e4e398a4a 0x147e28f830902ea) (w 0x32dc3968f0b1019 0x38e427a840f0a3e 0x11c406584590a4a 0x80228fc33f0676)))) (q (q (w 0x178c385865b1c56 0x16e42d38e370a3e 0x3a7c0828dbd139e 0x29640e88edd1f3e) (w 0x32c0bb83330dfa 0x244c39e451f913a 0x5d431188dd12ee 0x14c428d85210b4e)) (q (w 0x32c19d833f0ffe 0x41428f8cf316ce 0x109c20e8edd1d3e 0x5dc37e8dbd14b2) (w 0x74423c8471113a 0x166c44e80cb08ea 0x3b7415881051b7a 0x5de52c841d03a2)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,27202970889757340920266758),(7,145141507874825),(12,846849518089030855946956030024),(13,8560262142083443318919),(15,72846304000435343800713398),(16,1094496220117393614),(26,279794096099992167325771186190),(35,9150666050926625734753),(37,111611974123661),(46,4543774792309250200223153719959688),(66,1013423729169260689),(77,435806883542358030672054009992),(79,1040449725517127830),(80,1035928528602734689),(85,18943588268311194510422012578471608343),(86,34456525915544701768908806),(94,134702255218834),(103,123154966519841),(108,1058470171944280203),(109,117659959279767),(111,9187568539678377894089),(116,711654509138894875),(119,8855419042361449373723),(120,1292558934397468686),(123,102814874558598),(125,16913219770),(130,15704932385),(134,711654512695713825),(135,981886983952621703),(139,386576056749472643801173466243810168381466),(140,1008911880251736097),(141,58035413048530560877863067),(142,69521536658088626178605256),(143,1121528812863496361),(151,126449676312647),(162,31435871780660690543067206),(163,19647221500728248306376718),(168,75264524637605818181296335),(181,222104838832168),(187,70730240923048659233734687),(189,128657894621280),(194,1044962122311000233),(201,1035929631336022183),(202,1085487920612253835),(206,17613589444389926075630562719123488778),(207,1139544312226996437),(208,4612122915974116999197),(210,36271648864101102483046444),(213,1139544310817661106),(218,76473561092630749182853276),(222,11142099159290017587238),(226,34155991682691367767949329),(232,128654806810711),(235,1589895470011703334),(237,1094503917571096746),(244,7674696810111240904840),(246,8707655931444491026493),(255,71335294263840300300902575),(256,1531950),(270,117277610963797497126060049),(272,40712353992089756170376490841924968479),(284,102266997989522),(285,1080969475564880016),(286,1013430876934234263),(305,977397131509285006),(306,931043344219167655751412547668),(312,9187523502581048852648),(313,136904768463029),(322,31131869222130632009891854),(323,75264598474127207284015278),(336,11806461178465904492561),(339,1121529913448865973),(342,136352328261814),(343,11806208971939372072977),(354,851278747542053002),(365,9187577560622870315190),(366,7084252354570109820987),(368,11806479223652350337056),(371,37478951172067865624117276),(402,1121523865061171361),(404,9187577545776375972001),(407,41210408780411560557331122427602919438),(408,216059672625224),(414,3579060206902842753046),(417,76473708761182573486997692),(422,7969961824273397072010),(429,76473745663680668939722921),(441,927828394320977935),(447,9335174031211086225629),(450,9187564032779745763501),(451,827043686533867342118183862342),(463,1053957225595887754),(465,34348745482085125467775979219324438862599016407067),(466,13245271208861257801798),(468,968387729405624455),(469,37480722275694266527842348),(474,1581110),(477,9335174029561348718773),(480,13577312602188029632529),(496,1008893188419747873),(501,119859653853248),(516,123709286916241),(517,132505379938449),(518,132506252378321),(527,9335110970919221928151),(528,837770146475106439),(539,616567590146571189319584022696),(542,123323051700608133906350132),(544,931043344219167655751412285492),(545,102266796220470),(555,1080987069696835665),(571,9334917296341887729697),(574,1121528814205796521),(575,4340945741489597362302450498011150),(581,1121520013012082833),(583,1117015867454570701),(585,136354476007638),(587,1139531116342124698),(588,9150593985088197378198),(601,138553095626845),(602,1824026575072108616),(604,1040455772965273639),(605,1837521980522823709),(606,279798327561762288056119066655),(607,37480131907821365445066780),(615,121510733349021),(618,36271648864106050285371436),(623,1085496716772851885),(640,4206335084793312657414),(649,31435871654537908059422734),(652,73450877604221746274427030),(660,1085496718383653069),(672,626472924476808986263375249577),(674,9150670557827942711496),(685,9335174031210683580598),(688,41875550224941885146564326238527291406),(691,70126220951324129169359015),(699,76473745654659724246352064),(700,4746628607068471912232132890026162),(701,41875732783973988844894913459260096719),(705,4178456185445957092522482012119072),(710,626472924402976964624937893966),(718,130568453148416927244681254),(719,8080642294215360282803),(743,9335137995815923720368),(744,72544293924475519219761333),(745,9335169527061367193780),(747,9298280542513911234761),(751,1292580927314640918),(758,123159933567072),(763,8707921672962785812686),(771,128658296324187),(774,15053101673180065120314),(777,37783396393906147640672288),(780,139104932995265),(788,213856219643910),(789,8486466158039661658246),(790,216055242899462),(791,213308745809960),(792,34456525915544702910005266),(793,222652312666118),(794,124836680667673518697349151),(795,224853617901608),(796,1508763056686546982),(797,279807093454649707523289243680),(798,72846451650959024357851345),(799,3547439),(801,2203913),(802,9187564043225508806832),(803,3350797),(804,3514641),(805,3547409),(806,14206428078128464511811598),(807,3416349),(808,3383583),(812,213310893555784),(813,3547423),(814,3187015),(815,216057524879400),(816,990912328437547147),(817,3186983),(818,1139547611231617208),(819,26297162157928485549760526),(821,1008911880117420065),(822,1085496717980950733),(823,19647258394225192691089440),(825,3481903),(827,10551830369978246414353),(828,3186995),(829,1589797059895279630),(830,1917146),(831,2892087),(832,16624574905800796888285198),(835,3547447),(836,66497856824778177679360139),(837,136355885244595),(843,3547457),(844,3318087),(845,75264155635160452833616006),(846,222656742391880),(847,1090000867430719627),(848,1089990971020664967),(849,224306009833544),(850,7464483870335431241857682461565031),(851,19647258389713345988214801),(852,9335174030111171772494),(854,66499000698567076326113426),(855,34156139369251542462447686),(857,3481935),(858,3514703),(861,3187027),(862,9335147005763957432527),(863,3383639),(864,3449175),(866,3514711),(868,8670956116774760177821),(869,4685796233235572398658551666794634),(873,3023201),(874,837765199746654355),(876,7674777888649368551563),(877,3023207),(878,3449191),(879,1400676665629884454),(885,716152614832693386),(886,111526358554691710335696904),(889,710654055225011279457386168352),(890,1085491219751575712),(897,4868332949770555592031013840355358),(899,36574286124867380446691360),(900,1040449725315760270),(902,1121530462130905259),(903,102266997989527),(904,11806208973589243494429),(905,3416445),(906,132505983885488),(907,3383631),(909,130306356633800),(911,1080969473349263407),(915,1139547611097399374),(921,133053390389264),(943,972895730905047175),(949,9187564034978970435768),(952,2064602),(957,71032730817082911062605962),(965,279805884750272098667825020966),(966,9335137998013873062076),(967,326708294157513406181957256344753058005006),(968,1080959577744744497),(972,9150593984536427307062),(973,673473537104535523494402834440),(983,9150593984536695742522),(989,133056008265914),(994,8855486620552029077654),(999,133053792387131),(1002,29319845722916825407619104),(1008,10551803340134145040398),(1011,8043744286519219970071),(1013,9150666047630171045977),(1014,9150675054829426393177),(1015,9298167937122211668057),(1018,1139547609620979900),(1020,86867928686625),(1024,1008901434823671867),(1026,133055940870240),(1031,131956026589296),(1035,1585388571379499040),(1037,16913350842),(1038,133057014612080),(1041,136355683713144),(1042,16913416378),(1044,14832836817),(1045,113813011112078),(1046,911181903773496907051444265040),(1047,11142342353119804121105),(1048,3383655),(1049,1445673074652561430),(1050,62871780463815627174445190),(1051,1364647868610920486),(1052,9150621011627119288416),(1053,126451958292585),(1054,1058466873409683663),(1055,14508844018487257410486286),(1056,6420237140058287759494),(1057,1058459725644046478),(1058,1292568830941724704),(1059,3449209),(1060,3088705),(1061,299616552525263421529146122272),(1062,596758433233301089616807788576),(1063,1117015867454554321),(1064,1094503917638443206),(1065,3383599),(1066,36574286124865180886564896),(1067,12654903332112488210463),(1068,9335169515515353694236),(1069,83022926962826),(1070,2892063),(1071,34155991687204313848209440),(1072,36573843430029008950460454),(1073,36574286196931022469922886),(1074,8855148803293056737310),(1075,3481959),(1076,1117024664621293736),(1077,9150666051479267770566),(1078,972895730972352647),(1079,8486511180284925698087),(1080,977397681265098894),(1081,1139544862318485724),(1082,116562259992721),(1083,11142297321521979711530),(1084,8670956116774760267930),(1085,74055672631994579234283722),(1086,8265082710607321956496),(1087,11806425149669892284448),(1088,2482463),(1089,1785915),(1090,15705260218),(1091,86446239585456102966550542),(1092,8892344068353730928655),(1093,1008911880251637793),(1094,1094477525801844870),(1095,11437526296992653131814),(1096,76171477324293313964662969),(1097,118211527385238),(1098,72846340956976084891861126),(1099,14508844018487257410519054),(1100,837771247731761298),(1101,139104596893867),(1103,8154325639884241059904),(1104,1139543212648366288),(1105,7490080713748104462364),(1106,1139543212648120490),(1107,1040449725315334286),(1108,1013430877135569050),(1109,1139547611231568050),(1110,1139543212648317130),(1111,19647258394216945615552526),(1112,1085491219751624864),(1113,3514721),(1114,2892097),(1115,24181431311148993462222862),(1116,139101174472872),(1117,3449143),(1118,1292586425543950368),(1119,66196326350660617758793871),(1120,19646778751849431402987537),(1121,1013431426891784399),(1122,1139534415280070816),(1123,1040449725382910154),(1124,139103322218696),(1125,1139531116141191322),(1126,1094495120471548102),(1127,9150449853946866901047),(1128,2398328957002448101393),(1129,123709286916303),(1130,3383607),(1131,36574286084320138514333728),(1132,2629943),(1133,1292563332980850710),(1134,195611453197918226425913270294),(1135,76472860111866094232944800),(1136,279803768576604364068803043350),(1137,26599578080260235488083990),(1138,2547999),(1139,17833685210871661313736710),(1140,1950085030084919310),(1141,26599578134329822517215302),(1142,139103053766856),(1143,1013431426891849943),(1144,3514655),(1145,9150593972441799458873),(1146,130868618266211813188427790),(1147,123158188507169),(1148,98416693690502),(1149,102816619585650),(1150,986402131471908998),(1151,1139547611231699122),(1152,1094504467595583658),(1153,19647258394225192422604814),(1154,1094498968963309715),(1155,1508759207657734176),(1156,1139543211977187537),(1157,1139543210634641553),(1158,1139547611231748312),(1159,23879015370789649801011222),(1160,133605830647955),(1162,2941271),(1163,990912328639283339),(1164,1044962120432017583),(1165,1135009371148263485),(1166,114363102224523),(1167,13208413754460270542886),(1168,19647110820264355939139598),(1169,14508844000472858901004302),(1170,70730683838633239379574991),(1171,9150670557827942449320),(1172,8486340030308973068315),(1173,132505715417264),(1174,3481969),(1175,34156139261156903793066016),(1176,129206173802669),(1177,1135039063399211180),(1178,1080987070167130256),(1179,1040445877024571527),(1180,70730204160228680669446282),(1181,8634062630277010899082),(1182,7084382987553988771984),(1183,8486484158686758821927),(1184,968387732895285383),(1185,968361341193633926),(1186,118208171532426),(1187,113808983597127),(1188,98967926169768),(1189,8892398125844723564721),(1190,1135043461982617789),(1191,8523382168583599734931),(1192,19647258394225192691040270),(1193,936862532081139847),(1194,76170591763467142023053466),(1195,136343804387383),(1196,132505379938511),(1197,85222285721734),(1198,13208332681418425950255),(1199,9335169527061702992077),(1200,129207784136843),(1201,1058466322848465038),(1202,129207784038539),(1203,1139543212648317098),(1204,7084369466306188484638),(1205,5132066196407619980652129329676442),(1206,1139531116342493384),(1207,986406529451647123),(1208,8080642289267893158022),(1209,1117027414004408500),(1210,19647258430258388293386262),(1211,139100906021032),(1212,990912328974688403),(1213,139104060407989),(1214,139104060145781),(1215,1094495670428672202),(1216,851282596369686674),(1217,1103514963975757970),(1218,1085481323139809415),(1219,139102986403949),(1220,1085497268072218825),(1221,138554170409056),(1222,76473561115163589048770715),(1223,1139543212782157992),(1224,1085491220020134095),(1225,1058466323049865370),(1226,8560329705974331482318),(1227,7969961829223347151006),(1228,3023191),(1229,9298276039463032750258),(1230,1040445326866129038),(1231,8486470663288824971407),(1232,8486470663288824971398),(1233,76473708761179823500034248),(1234,1013428127551529110),(1235,1094495120404332698),(1236,120960977551507),(1237,68010194893598406512705680),(1238,995413729243398294),(1239,995413729243439254),(1240,968388282987135177),(1241,139102785249468),(1242,123709622509772),(1243,7084401006900703273116),(1244,968389382498336903),(1245,1139534414742806685),(1246,116562259968199),(1247,136904298930380),(1248,71333707672649395509747776),(1249,1697914241036337190),(1250,121510196502728),(1251,123709890977992),(1252,1139543210836074669),(1253,9187577558973267247304),(1254,76473524289237686672826575),(1255,9335151511563212128460),(1256,71635164107590728847581198),(1257,1085491219147604166),(1258,136355885326525),(1259,1042418959786412277015595376678),(1260,1117016417008984224),(1261,581901340000755290431814746247),(1262,123709823721632),(1263,139104060383445),(1264,126447528566823),(1265,963886330949066886),(1266,29319845722916825407553568),(1267,12987016787981636993041),(1268,26296202859679909463449626),(1269,1094495120471548054),(1270,1139539913039519898),(1271,133605831188693),(1272,1094498968963555482),(1273,4929197528786737898674918973161646),(1274,1058466322915647686),(1275,1139544861244612796),(1276,9335174030110903435477),(1277,136905573990569),(1278,118211594494102),(1279,36572404367797585294180384),(1280,4316799350066922192914),(1281,1121528813870252205),(1282,1292581477406097430),(1283,26599578134303431016529942),(1284,120410617782426),(1285,6973675491067398676618),(1286,1094498968359362743),(1287,1013430876196315281),(1288,127007620407462),(1289,8634067138824709456076),(1290,16926990841650492131688462),(1291,130304812941480),(1292,10588994084000590200861),(1293,1085473625149415596),(1294,8855450584058294812829),(1295,1121528813870252208),(1296,1544788004408262688),(1297,29319698144468883111936022),(1298,113647623771502378138214455),(1299,1292586425275514912),(1300,9335110968719057592490),(1301,64987548258139110620332170),(1302,86871888756769),(1303,114363102093451),(1304,1139539913509396685),(1305,15704998003),(1306,29319698112917294823981078),(1307,13577312604388730871887),(1308,26599578080272879938953242),(1309,623993417178057513059625566343),(1310,1085494518957400233),(1311,12987052816778052313120),(1312,8670987639222433071242),(1313,76171292834334579537576138),(1314,56221766037669437796352171),(1315,1747432393037717551),(1316,118761685926023),(1317,114363102478471),(1318,968389382498762887),(1319,8892389113150192607367),(1320,8486475169637500305608),(1321,8486466158589753508040),(1322,9335115480016877224109),(1323,1121520017039089872),(1325,10551929453568162258970),(1326,102809639051279),(1327,136901614297260),(1328,13208413754460270772294),(1329,542278793642921171429886263318),(1330,1121523315976634537),(1331,101716839465128),(1332,9187577560622870356153),(1333,1121523315976364201),(1334,1121529913046130869),(1335,65894353303314524758671559),(1336,73450914556265487358607560),(1337,9150512907648506642489),(1338,1040455772629491847),(1339,129207784546474),(1340,1085497266461343889),(1341,1139547611231781084),(1342,1094498968695120058),(1343,8671005660219488985293),(1344,113813212414094),(1345,1058469622188753101),(1346,9298276039463033012434),(1347,36574286156395326617550880),(1348,74962293209726507833467080),(1349,91278068836016347458822161),(1350,833265998702715048),(1351,1058466323049701515),(1352,11437373169657520209951),(1353,1121528814205788361),(1354,8707921672962785788108),(1355,279807093454505574191325200401),(1356,1139544312227045589),(1357,132503232192657),(1358,8670983144970466771151),(1359,132506990280809),(1360,1139544861982859464),(1361,98416425255046),(1362,1040450275608510671),(1363,7969961829223145488518),(1364,1121528814205984976),(1365,10551893412126692425745),(1366,8486515704233438339277),(1367,76473708761179823231574216),(1368,133605831123122),(1369,24181431311140196295327758),(1370,255041945144283802426570653710),(1371,70730683825120790760251596),(1372,8634058125577939419334),(1373,119861331779735),(1374,9003105606939157643476),(1375,1085491220019650705),(1376,123708816728209),(1377,299615645461891771489036132384),(1378,596758433233301074223644999712),(1379,34155069322960886986653713),(1380,5132046386646391757549858316468368),(1381,1040449724778430602),(1382,1085495067505336481),(1383,1589872377649922080),(1384,7464674484083645453358037196857361),(1385,1292568831210225696),(1386,1139531116543705242),(1387,1139544860908806301),(1388,9298240006267967611082),(1389,76171182131347190535807180),(1390,76473450479738995181469900),(1391,1020139065046356348182167224352),(1392,849303339624973870246088081440),(1393,33853797224871843798065196),(1394,1058466322915647503),(1395,972895731106144394),(1396,1058466873409667279),(1397,103916265373864),(1398,76473745650166570851860680),(1399,120960977551387),(1400,9335174027361318961352),(1401,4462672361673624434188937089769486),(1402,34155991687204313848217632),(1403,1139543212648267957),(1404,118211594018951),(1405,1062978719844114637),(1406,5132063720829772909830683879964879),(1407,1589819052812550214),(1408,931039717331005828323848421448),(1409,139103053611165),(1410,136354476007629),(1411,9335169527061367455961),(1412,8929206035155875692742),(1413,1085494518957547718),(1414,8966203116541158547657),(1415,9187573052624927908041),(1416,132506990485703),(1417,132506990485680),(1418,76171477315286115515269330),(1419,1094504467595583690),(1420,1139544311555875029),(1421,1044962120432017577),(1422,1139544311555596466),(1423,767590530032437710360200798258),(1424,846853145309220565352855535686),(1425,116008611299462),(1426,1094503917638443079),(1427,1139534413400637597),(1428,8966104026352293486731),(1429,1058466873409265803),(1430,1058466873409495179),(1431,134702188298408),(1432,127008761258150),(1433,1139540462862295195),(1434,71637488802727365671534746),(1435,73450951463264434129682638),(1436,1040450275608019079),(1437,9335137998014275797193),(1438,29319845686869884500394006),(1439,1139543212648243401),(1440,129206643695786),(1441,8929215044004330766538),(1442,1121528813467697312),(1443,1085491220020125856),(1444,9335137998014946812064),(1445,70730278001249820706291850),(1446,8560329705972183711912),(1447,1139544862318362829),(1448,1058466323184050376),(1449,1085496717980852429),(1450,1121528812594897041),(1451,136903762043084),(1452,8560329705974532849870),(1453,1117024664621220021),(1454,1139547611231699154),(1455,1139539913106604205),(1456,1094495670428213395),(1457,1139540462862344349),(1458,1139547610493149365),(1460,1139539913039519931),(1461,181970382438406),(1462,1139543211641249949),(1463,1139539913106366621),(1464,9335174030110903435433),(1465,1089987120515678387),(1466,76473450479738445022986409),(1467,9335174031209408135340),(1468,76473708761182573487063239),(1469,139104597278893),(1470,12416606363),(1471,586849774873455586068528357398),(1472,9335174031209609765079),(1473,123159866687693),(1474,96718677764131256539545629),(1475,986403230916870298),(1476,1121529911972421813),(1477,1139544862318100653),(1478,76473745663681218024734920),(1479,59487902321023029766053903818063274063),(1480,819742003734659211),(1481,76473745663680668939780273),(1482,1044962122311327951),(1483,8486479672687237652682),(1484,1058466323519676623),(1485,851275998628765834),(1486,8929237562002467578061),(1487,1058462474557808840),(1488,9335174029561080512725),(1489,10588822942266880737311),(1490,113809252556943),(1491,117651435413527),(1492,1139544861915488429),(1493,1103511116020621519),(1494,76473708765686172778922184),(1495,837756402579759239),(1496,1058466323519627465),(1497,1058470171206344843),(1498,1040445877025063113),(1499,1008927827197239452),(1500,1842034374364004401),(1501,10551929453568162258958),(1502,9298086856938037305359),(1503,120409073868934),(1504,1916958),(1505,819750800968704143),(1506,121510599155912),(1507,990912328639078547),(1508,1058460275534078091),(1509,1139544861915750605),(1510,1121529913046376658),(1511,1094495119531794579),(1512,9187564043225576104141),(1513,1058460275534569670),(1514,1085485721589465289),(1515,1139543212648243404),(1516,1121528812326559913),(1517,70730204196260227071967433),(1518,76473450479738993235148974),(1519,133604757094517),(1520,9335147000265996673211),(1521,1013430876330262673),(1522,34155991763778153507848224),(1523,12617969311018801094687),(1524,1044962121035997319),(1525,936862535571259531),(1526,8523368657784717525126),(1527,1040449725315375251),(1528,614091710584567810178229362838),(1529,130306356682952),(1530,626472622208523650349258932396),(1531,8634058125027579117706),(1532,9335137990317962666160),(1533,936862535436583047),(1534,8966090515553747280019),(1535,8966104026902922125513),(1536,9335137988668561154249),(1537,1139547609419415733),(1538,1612416774937829414),(1539,9335174031760506552529),(1540,1139547610023592096),(1541,1139544311153000629),(1542,1139544312226742453),(1543,132504104632497),(1544,8892375600151817486536),(1545,1139543211977146528),(1546,1121520016837714127),(1547,26297162157915291007500302),(1548,9335137992516986142927),(1549,74962367014719950362837190),(1550,7626800096939443895885715120914528),(1551,116009685147786),(1552,76473708761182573151494313),(1553,128657491673142),(1554,123709890822301),(1555,1819489987075645487),(1556,133605831155925),(1557,1094503917571219669),(1558,932356186829086859),(1559,981904030141407378),(1560,139102986346675),(1561,74961702841851407526166688),(1562,1117027412326662344),(1563,1121514518809747640),(1564,139102986313901),(1565,138554572750960),(1566,73450914551754191149842636),(1567,1121529913046163637),(1568,995415378242396298),(1569,12987016787981905428497),(1570,76473081472792229632860314),(1571,12987016787981637378080),(1572,968388282986668167),(1573,1139531116342476954),(1574,1085481323207401670),(1575,313091682872998208164800610350533086134406),(1576,972895730300936330),(1577,1094498968694874259),(1578,986406529988247702),(1579,9150670557278186635437),(1580,8966135548799832473746),(1581,130304208887976),(1582,1094498968963571890),(1583,1094498968963571893),(1584,73450582456316567458594962),(1585,8523413684433464967302),(1586,8265082711157211136016),(1587,1040450824424702118),(1588,1040455773166624934),(1589,986402131404865678),(1590,1040449725651321031),(1591,69823804979453883109982342),(1592,1058470171944542378),(1593,76473561110659443088392348),(1594,9335169526511208628397),(1595,129206173646957),(1596,977399330801049742),(1597,1044962121573064870),(1598,128107534688406),(1599,279794095989347741577211330592),(1600,5132029055486026288220689879654604),(1601,1135039063399170237),(1602,127008760782983),(1603,1040450275608436886),(1604,119311173255368),(1605,1139531115805270173),(1606,117659959222411),(1607,1089992620221554834),(1608,7600896314770914394139),(1609,9335146996416699236506),(1610,1121528813870399654),(1611,1040450824827379878),(1612,75264524660117768534352077),(1613,1049465171377447046),(1614,1035947225669755014),(1615,1121528814205796553),(1616,138552290164795),(1617,138551350526011),(1618,1085496717980573866),(1619,1786039),(1620,26296202859679909463449614),(1621,12322934001327489499150),(1622,8855365002462174257199),(1623,7600923336362504347663),(1624,9298276039463032791218),(1625,8523413693231168536710),(1626,1094503917571063974),(1628,1094503917638443174),(1629,1445780281935847462),(1630,995415378779332754),(1631,9335169526511208620205),(1632,1139539913509134509),(1633,571983915489858026226276548746),(1634,1085495068646342832),(1635,29319845682389375690997777),(1636,1139543212648366256),(1637,73450730012249808406995078),(1638,1053963273782313099),(1639,9298276039463033053394),(1640,1139547611231781052),(1641,76171292766769587997114524),(1642,7969961829223346978962),(1643,76473745582604879591497916),(1644,1008927827130237128),(1645,1058466873409249419),(1646,9335142504913243177129),(1647,12987016787981905813536),(1648,1094498969366208720),(1649,133605830893749),(1650,13577348635934797389872),(1651,1085494518957547689),(1652,73450914556265487023046834),(1653,1121528814205984944),(1654,11142342363015744405542),(1655,9039999091788108751027),(1656,864779649611333775),(1657,1085491220020134100),(1658,1139544862318485692),(1659,139104060121269),(1660,1139544860908757149),(1661,9187460452737296728210),(1662,1139544861982810317),(1663,1094503917571219657),(1664,65894353330339971014918343),(1665,8486466157489234174016),(1666,255041945181199821217651351566),(1667,8892398125847945208020),(1668,8892375602350840471697),(1669,121510397894811),(1670,1121524415823773900),(1671,1035928530884812934),(1672,972895730301067431),(1673,1058466322915647630),(1674,138550948642846),(1675,136354474958935),(1676,1080981022584717456),(1677,136354475982937),(1678,75264635318065312367788238),(1679,1914087023150120998),(1680,12281397278),(1681,1139539913106628796),(1682,1013430323420307610),(1683,8302025744398761451680),(1684,1013428127618662560),(1685,7600878300365559554063),(1686,120406858768467),(1687,1058466322848104590),(1688,9298086833846011830353),(1689,108202698242195238399959087),(1690,981899631557959818),(1691,9298194954326089850951),(1692,9150666051479267508390),(1693,9298276032309361516649),(1694,9150598488137800417440),(1695,1058466873409658961),(1696,8707921672960638042284),(1697,9150296691430516383774),(1698,990912328505090187),(1699,8671005660219421343883),(1700,8892393606853006991505),(1701,136355146891321),(1702,9335169527061702738093),(1703,1139540463198101692),(1704,1013431426757615773),(1705,1040455768535589002),(1706,13872496542763753201720),(1707,1099011914909573335),(1708,1094495120471548039),(1709,990912328102273181),(1710,1139547609755197624),(1711,136903225057464),(1712,8855148803289835233310),(1713,69823804974949733793865862),(1714,13208413754460270772262),(1715,1094495120404078731),(1716,1786015),(1717,1302574),(1718,86446092128651529427345434),(1719,8486430115490425069607),(1720,1139543212648267964),(1721,1139547611231748280),(1722,255045269985458178479815516191),(1723,981870484633411611),(1724,100061396852759),(1725,75264524642109965081100456),(1726,8855410050012112601245),(1727,117659958239255),(1728,255032272593907155633241767950),(1729,9150620988537844391975),(1730,1085481323140030609),(1731,1094495120403939478),(1732,1094502817254269129),(1733,1094495120404390089),(1734,1094502817254269082),(1735,11437373169657520111647),(1736,6125438744705404038538038238920710),(1737,1139544311555645621),(1738,11806425149670160719904),(1739,11437247068317056942099),(1740,995409880751382726),(1741,8265069139324829949967),(1742,23878056036510077672480790),(1743,2398328957001978265617),(1744,12322888959833724805134),(1745,10551749296938616569873),(1746,34154552733070276633559054),(1747,13208337187768711438383),(1748,1094495670428459155),(1749,1058466322915647623),(1750,1035949424760234190),(1751,1751932692720738310),(1752,1121530463808970936),(1753,1139539912234213546),(1754,1085496716705767594),(1755,1062978719374221482),(1756,1085496717511073962),(1757,1013428674152865937),(1758,1982698),(1759,8966135553199758000274),(1760,1013430325634900122),(1761,1121529912375124149),(1762,9335137998015349260457),(1763,1917111),(1764,15237276345301798739990),(1765,1013430876934668495),(1766,136352328237113),(1767,1121528813467541680),(1768,1139543212648267893),(1769,1139531666568159420),(1770,1139547611231649980),(1771,1013430876665806993),(1772,132505983983792),(1773,1121520017106231513),(1774,9187491980133442781341),(1775,1139543211977072800),(1776,1072087206259336866963938205728),(1777,14905261979072161218600),(1778,9335174031210683621558),(1779,1085497268072161446),(1780,1139544311153205436),(1781,1139543212648169648),(1782,1085491220019675281),(1783,1085495068646301872),(1784,604188189753721874775044161715),(1785,1139534415279661201),(1786,73450914551752541345202310),(1787,1058470171944542347),(1788,129206173704365),(1789,1139543212715114672),(1790,1139534415279677585),(1791,1139544311555612853),(1792,9335147005214604058805),(1793,1085497268072161425),(1794,1085494517279621265),(1795,1139534415279677597),(1796,9335137998014544224463),(1797,16913350874),(1798,9150404801458388541468),(1799,127558851551271),(1800,11806208971389213605905),(1801,108202661326189092844003375),(1802,9187573052623585460403),(1803,626472924366146531820909822121),(1804,160950038534037874867708354574),(1805,138554170064950),(1806,9187577550176570228920),(1807,1085495067505139857),(1808,1121528812259319953),(1809,136351656190009),(1810,136352327213111),(1811,117659959279639),(1812,23878683279857277890461727),(1813,10551893420373096783894),(1814,34155069282443334821085215),(1815,9335110971468507898056),(1816,75264635367604908268863694),(1817,8302021239699354034383),(1818,9335169524304802873450),(1821,8855446014478036377647),(1822,128657491869774),(1823,23878683284360327426474001),(1824,9150404794861318774800),(1825,792356585258722879859044245536),(1826,7600923328665922953231),(1827,279807093454708262015361998880),(1828,34156139369260889183739936),(1829,279803768724178326555694850080),(1830,76473598080715931871019216),(1831,119859250970654),(1832,14314966168712985772061),(1833,1085484072322023622),(1834,1085494517749383337),(1835,34456636623030741790441478),(1836,1612413468081176614),(1837,113643491624268673533354039),(1838,9150512902143969075257),(1839,5131991910937064201547978931167246),(1840,1139543212648169641),(1841,8966158070098450620623),(1842,128105185681579),(1843,15704998013),(1844,1139543762806513837),(1845,7600761173241753772063),(1846,1099011915513651410),(1847,128656686399566),(1848,931005871798895159290219675704),(1849,136355146842232),(1850,128655343992862),(1851,7600896314764337471503),(1852,136355147104376),(1853,126458467803238),(1854,128658297274470),(1855,614090803558139169737283010694),(1856,128658297012326),(1857,128655344189494),(1858,1058466322848489614),(1859,138554169868318),(1860,8671005660219421614219),(1861,76473745668175471400419512),(1862,123158187483167),(1863,1786042),(1864,1982682),(1865,119859251167286),(1866,86871888371745),(1867,1523837),(1868,2064570),(1869,113252852031503),(1870,1917053),(1871,2064618),(1872,72844864978737964850069660),(1873,12987588745134581940303),(1874,1396198901371297842),(1875,123155906691105),(1876,131957100331120),(1877,76473450479738993033724076),(1878,623995230898868868974619549850),(1879,8302021240799134081227),(1880,76171477324293313964662964),(1881,1040450275608486038),(1882,1058470170803527819),(1883,119860593377358),(1884,8523373161384681005198),(1885,596757829619378413292138127536),(1886,113257281757265),(1887,8043618171433854951451),(1888,139100704579741),(1889,1040445326731919498),(1890,1040455771018895529),(1891,8966104026349407748235),(1892,9150512881256066572303),(1893,1916987),(1894,1053939631262097546),(1895,2064499),(1896,9335147004664445804751),(1897,1441257437633314848),(1898,2064443),(1899,1058466322848006215),(1900,1523827),(1901,1982650),(1902,1917114),(1903,119859250855952),(1904,1085491220087267537),(1905,1139534415481405600),(1906,1499182),(1907,2064626),(1908,73450730016758360065032392),(1909,601709891971112877298493800648),(1910,1094495670428688586),(1911,126458468450406),(1912,131953878524016),(1913,136351925076083),(1914,8634085150472828559449),(1915,128657894359136),(1916,8966176086146227060875),(1917,9335065932723656450247),(1918,133605495578802),(1919,7674777882052298899627),(1920,1058466873409659027),(1921,76171182131347190535807123),(1922,8671005660219421368459),(1923,1499200),(1924,106690101873919229694304270),(1925,34155069282441684479819793),(1926,1013430327178821832),(1927,1917043),(1928,8966171583096624423118),(1929,73450766923757856256327884),(1930,14508844018487257410519057),(1931,8744815161659289624774),(1932,75264524642109967430238414),(1933,972895731106586825),(1934,8966176089445030863055),(1935,8671010166567827783815),(1936,1058470171273437386),(1937,1785971),(1938,626468692313877894762253312090),(1939,118761685377159),(1940,131945757810735),(1941,8634085138376321482785),(1942,8265069192107898028065),(1943,1117025214175879373),(1944,1085496717645291693),(1945,8892389110950229606568),(1946,79169199546399),(1947,100610615795727),(1948,1013428676904624273),(1949,1121520016233603229),(1950,105563720744993),(1951,71335294236807155785498762),(1952,596757225156459598778295984326),(1953,1085497268139434189),(1954,73450582442805770187129014),(1955,16926990787607296603275286),(1956,1139543212648112304),(1957,12322780866295170981919),(1958,277330306866150151540777033775),(1959,14508844000472858901004305),(1960,7084401006900166336668),(1961,138553096519758),(1962,138553901662310),(1963,1139534415615697111),(1964,4543690597877144389958563132596246),(1965,11807033199941621514272),(1966,11807033205447031390240),(1967,1540347084392824919),(1968,9298023790048297885727),(1969,1786049),(1970,8486322008206566809616),(1971,11806997106822568337440),(1972,1786031),(1973,8892344074404670046384),(1974,1044962120432033961),(1975,4543774792309250200229201235247240),(1976,708172432712160592288201039898),(1977,86866720579599),(1978,8855473083357954695207),(1979,72544035498842526474166311),(1980,128657491755072),(1981,1040455772226838663),(1982,1013430876934611147),(1983,12987052816778924843040),(1984,12987052816778589241376),(1985,130869134851607621483626527),(1986,1139531116678127770),(1987,1085481323139833991),(1988,128655746875456),(1989,1139544311086096562),(1990,626465367804920604102992543777),(1991,128655343878160),(1992,128655343976476),(1993,9335106464018911871133),(1994,1085496717980688557),(1996,1121524965713928361),(1997,1917087),(1998,36574286124867380379582496),(1999,1917121),(2002,9335174031760976093372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cea23acc470efd 0x371c6e68f9b02ee 0x5de0e885db1f3e 0x147e4c889cd09e9) (w 0x80237ecf9f0e85 0x2fec43a872b0cee 0x3b740828bbb00ca 0x371c3cc80cb08f2)) (q (w 0x19de22c81d10bb6 0xc641698b350c49 0x2c33b86510d1a 0x12b46498427072e) (w 0x1bf408288cb0956 0x147c4798edd1b52 0x3e7c6de8e9f08e2 0x7442ed8dc708f2))) (q (q (w 0xd0628683408cef 0x2be1a080af08c1 0x1c0433c84410492 0x5ac31b862f0d32) (w 0xc7412e82e30336 0x211c360868d0632 0x1d9432a8651001a 0x296c4f48f470016)) (q (w 0x19dc070810901fe 0x147c3cc88f30196 0x183c082859b1b8e 0xac47cf84591d3e) (w 0x11c437e81770bb6 0x36a40e8847b08f2 0x5dc3a28dbd1dba 0x3a7c7c58dbc801b)))) (q (q (q (w 0x12ac0708d6c8683 0x10746bf845c8a3f 0x2b84379851f0cef 0x371c0068dcd08b2) (w 0x3e7c7cd8e9f020a 0x3637e81d10bb6 0x164c0ba8ced0f45 0x6ec766873d0a42)) (q (w 0xb4418483470a4a 0x186c30b85050bc2 0x128c2d985b70b72 0x3b746de849f072e) (w 0x1b5c31f88ed0dfa 0x1e747bf86cf108e 0x13143cc81050962 0x11642ed8e9f001a))) (q (q (w 0x7446e381770f2e 0x87416f8e5088b3 0x30c07182a10c52 0x4d409987210192) (w 0x20ac5e78065174a 0x1b5c34b865b08b2 0x1e743ad88ed1efe 0x4146e38dbd0f2e)) (q (w 0x1bf40bb81d11dba 0x3426884c50962 0x1a1c1d140e39d3e 0x2f9c50386c70cb6) (w 0x17942dc85b3083a 0xac40828dbd0b36 0x38c14d80cb1dba 0x395a1d1c1d10dfa))))) (q (q (q (q (w 0x2a4422f803d002a 0x1afc18c8bbb14b6 0x1c1434b865b0d0e 0x36f42cd83a30e16) (w 0x32c76e82b1020a 0x74437e80e30536 0xf400980ac802b 0x296c6c78a9105be)) (q (w 0x196c34383191776 0x230439540138d2e 0xc244ce81bb0e7a 0x16dc30d850505a2) (w 0x384415849f0b66 0x36f45dd8a5b00ca 0x32c37e8edd020a 0x5423c88ed01c6))) (q (q (w 0x3474f84c503a2 0x92400080ae8747 0x1a6438086790882 0xb8c0b586370c5e) (w 0xc6418e819b04ba 0x22ec3468d8f1522 0xa6c06586550ca2 0x4c363870b0746)) (q (w 0x5423c847b0eca 0x183c0828dbd0b36 0x13140bb8edd0562 0xa6c74f800d09a2) (w 0x60e886fd01c6 0x1d847bf80130dad 0x38c14d80010fb2 0x3425884c509a2)))) (q (q (q (w 0x4146de859b0dfa 0x74476e82b11d3e 0x2364447400182ee 0xb7c12f850d0632) (w 0x107459085bf0032 0x16cc32e86bb0dfe 0x16e432c869d097e 0x17941d3844506ce)) (q (w 0x1c2c7bf84ef0bce 0x36f42cd86c70dae 0x126c74f860f020a 0x25a43bb877302ee) (w 0x371c7cd8f9f0002 0xfca006c1d108f2 0x2ee431b86b91c22 0x12dc1d384bb0662))) (q (q (w 0x1c7448587848027 0xd7c1f783ed0672 0x11e47bf84ef0026 0x28044474013841a) (w 0x117400c80c50a1a 0x1aac21e841d06c6 0x68c2dc86370b66 0x1afc42385e70bca)) (q (w 0xb7c00986cd0d9e 0x3b741588e9f1b7a 0x11e40bb87730682 0xc6418e81d90d0e) (w 0x25a43bb800d0d2e 0x3e6c7cf81d10002 0x2fea006c1051b8e 0xe2419c8167174a)))))) (q (q (q (q (q (w 0x234c6a2800b1496 0x13144698da91dc6 0x3e4c3ac800d0efe 0x5dc1a080010ef2) (w 0x3e7c7cd8e9f1b7a 0x802000c67d1dba 0x142c1968ae310fe 0x10ac28285bf110a)) (q (w 0x18dc2d985b10e02 0x179c2f281a30b72 0x3a7c307859b0e0a 0xc746de80010e8e) (w 0xc24442400d820a 0x142c2828c5d0027 0x7c439e8181002b 0x197c318866904f2))) (q (q (w 0x36f400087470b36 0x400a87468033 0x317473d40159b7a 0x1d1c6de85051016) (w 0x316c31240af8002 0xd2c10585c911da 0x10ac23785190b66 0x1cf400a80af0026)) (q (w 0x19400c81990426 0x4cc05f80c1018e 0x3432888d50262 0xb4c16f82e3041a) (w 0x3a7c0828319063a 0x366de80010e8e 0x22144538a5d1c79 0x16cc2d8842b0a0a)))) (q (q (q (w 0x179405f80650b72 0x194442381310266 0x414006868d0d22 0x366de80010e8e) (w 0x4c405f8bbf1b0d 0x10ac5ef40139ee2 0xac416c888511ae 0x36f40008747020a)) (q (w 0x4240838aca802b 0x4c405f8d8708de 0x16e42f2870b0cb6 0x10ac62e85b30a0a) (w 0x5400687931846 0x371c0008747020a 0xe444ad400d9b7a 0xd2c7898c4b12da))) (q (q (w 0x3564466846b0a0a 0x3a7c0d5842b18ba 0x566de80010e8e 0x3600684710cfa) (w 0x6618a85db1a95 0x361c23781011595 0x2f02057c42b1d8e 0x231a006c019001a)) (q (w 0xc2c44240e39052 0x40c24b8f9082d7 0x344066800b0616 0x10ac62e8505015e) (w 0x43a38e9f02d6 0x333400540af9b7a 0x3e447b884d116c2 0x10ac74f8e831cea))))) (q (q (q (q (w 0x36f46e380010e8e 0x1d64009875a82d7 0x1c2c32d816b1f26 0x16cc23885b90bca) (w 0x3a7c082842b002a 0x36f46e380010e8e 0x3600680af0032 0x4e010882b1605)) (q (w 0x3122006c00d0cf9 0x186c255401990ea 0x1c6c31240af8586 0x540d58eed0af2) (w 0x36f400087470856 0x3734383416b9d3e 0x2bc0b584b1113e 0x3a7c307810505fe))) (q (q (w 0x11c424d800d0bb6 0x10ac2d985b9002a 0x371c00087470cfa 0xecc312400d9b7a) (w 0x360068edc82ef 0x1e1c11088ed02d5 0x1f442d980150616 0x10ac4558e7305fe)) (q (w 0x36f474f80010e8e 0x22ac2d98e73015e 0x43a38e9f0856 0x3433e80af9b7a) (w 0x1475c8c50801b 0x31bc6348c8506a2 0x20ac5f983d682d7 0x414383874a8303)))) (q (q (q (w 0x13142588471015e 0x340708e9f0956 0x10ac2d985b9002a 0x36f400087470cfa) (w 0x347cf8dcc801b 0x1d1c33e842b1156 0x36f46e38e9f0002 0x560b184f8801b)) (q (w 0x5ca057c12f08b5 0xbc460541059cc2 0x6660358718825f 0x66e40485ff0f65) (w 0x68e19f86391b41 0x7660268051170d 0x7c64188d370a1d 0x1d2a110c4b309d9))) (q (q (w 0x2bdc08242499d2a 0x16547328590820b 0x97e53b856b0bee 0xb7e4438ebf0265) (w 0xb8e21782550b6d 0x29ea056c25b0159 0x46212dcdd5142e 0x3072092c143024a)) (q (w 0xcb640188071072 0x207a198c8cf0f25 0xd063d187cd0536 0x105a12fc25f15b9) (w 0x165c2b9840b06da 0x12f440143638b26 0x1d0a1b3c77f0fb2 0x1c7c44b43919e52))))))) (q (q (q (q (q (q (w 0x7ac53d43a386e6 0x289c09941eb9baa 0x1df42fe878887db 0x15640dd889687df) (w 0x10f66cd877e87e7 0x11063c280790fbd 0x16ca22cc5c919f1 0x11a2259c43104aa)) (q (w 0xafc31144b79df6 0x11a41b683390b8e 0x181c49f44bb89ea 0xa6c4ba44bd82fa) (w 0x94425e8c228a1b 0x9464428e91001a 0x223c14d88d515bd 0x12b464784ae897b))) (q (q (w 0x234c461897e8a33 0x157228fc9f5072a 0x13d22bcc55518b6 0x222a2dfc545090a) (w 0x18143d24607861e 0x1f3c3d5461b8f26 0x24345eb8edc8c63 0x18de29d83331db6)) (q (w 0x373c2fa894b193d 0x14ec19989bf1dc2 0x18e631b881b01f6 0x1f0232cc8010f65) (w 0x1a5c38b831d078a 0x197627686d70d9a 0x384c221c4430f51 0xc3c1e286b10dba)))) (q (q (q (w 0x196432e888b1e5a 0xf746c587471a6e 0x164439e83811eaa 0x37e448084ff1526) (w 0x8bc65281e7044e 0xa4c0d781731292 0x206c07d853b1db6 0x328c3a04659841a)) (q (w 0x3452334c0cf0cbb 0x1b4035873d0622 0xf245928f548cf3 0x1b3438b86791b42) (w 0x34c43f2867989da 0x1a6639b881b1db6 0x25642cb86590be9 0x3ec29d83351762))) (q (q (w 0x196444a46ab9036 0x29245878c3708d2 0xccc76d842b16ae 0x206c07d853b066a) (w 0x104470f81728cb3 0x104629d833516aa 0x1c8c3d683e70cf1 0x206c76d86990bfe)) (q (w 0x19643a386690cf3 0x10440cd853b0d56 0x165c19185f48cb3 0x14ec19a8bb112b2) (w 0x47c1c281728b2f 0x19e43a38b571b16 0x19641828ea70b2e 0x18e4272819b0822))))) (q (q (q (q (w 0x14ec19a83330962 0x3b6c31b881b01f6 0x1f9470987a8823f 0x1d0418885ff0e7a) (w 0x219c36684eb11ee 0x107422d86c30d7e 0x1d1c2d984ff1a6e 0x9a46718f550336)) (q (w 0x12342448bb10546 0x17bc2f88a6908e2 0x206c08f85c5054e 0x3b6c29d863701f6) (w 0x20a4608411f8962 0xef47a142a7889e 0x271c26785c309ca 0x3ec76d82a70bde))) (q (q (w 0x17147998338870b 0x14f440d8edb0b86 0x1a347694411870a 0x1d1c0a081f10286) (w 0x359c6468053009e 0x73c11b8313032a 0xc8c27f8a5f03fa 0x3cc43368db9041a)) (q (w 0x3d5429e85250e2a 0x3b6c40d83850a5e 0x7c6149811f01f6 0xa0614082691519) (w 0x1652189c3c50e89 0x1ad418983dd0502 0x34dc1c0850f0dc2 0x15b43a3899312aa)))) (q (q (q (w 0x8e40b9846b016e 0x16cc27f870f04d2 0x7c419c8427179a 0x133c29e85250be6) (w 0xe144e3852f1eaa 0x3b6c40d841101f6 0x34dc0a241f1823e 0x282420e87471eaa)) (q (w 0x73c48e8d6700a6 0x19b46dc84ff03fa 0x2f1441483391bf2 0x7c4238844f1bb2) (w 0x206c1c285250a5e 0x51608f8edb01f6 0x20a46da81ff1dfd 0x15a430c8577178a))) (q (q (w 0x846ec8cf503c6 0xf0c39385c111da 0x47c4768021110a 0x22aa0f8cedb028a) (w 0x31044e280090472 0x199438683c30ab2 0x170467a85690e4e 0x73c0048c2e8503)) (q (w 0x156413581fd0b66 0x78c5818bc5136e 0x15a467a82811bb2 0x170430c811f110a) (w 0x23b40f88edb028a 0x3b7a08fc11f028a 0x13ac0a181530146 0xefc28886e11166)))))) (q (q (q (q (q (w 0x51619c8525036e 0x11c422788291ae6 0x13fc0be835b0552 0x1cf40b989cb1dde) (w 0xbc46f2855b1d26 0x47c25883010606 0x1d8c46487f1110a 0x3b6c47685c11606)) (q (w 0x150c7008de482a7 0xbea0f8c16f04e6 0x22140f88b0302a6 0x54e76d811f11da) (w 0x24044e58bc51261 0x47c30581531136 0x3b6c2e088ed110a 0x2b3c27541538c3a))) (q (q (w 0x150c0aa84711ae6 0x2ea448083eb1396 0x3b6c2e0816d1136 0x5f40a241fd910a) (w 0x11c44148eef09fe 0x1cf46b98b931aba 0x27ec6f2855b1d26 0x5cc18083030552)) (q (w 0x1d743d981fd05f6 0xb4c30e81f102a6 0x2c0c442811f0962 0x3b6c2e088ed1192) (w 0x11247368ba0828b 0x23240a28c73089e 0x47c47688851606 0x22aa0a2cedb0b82)))) (q (q (q (w 0x86439e415394ce 0x1d0c71385850622 0x1b1437784610ea2 0xcfc28786e11062) (w 0x1d9c0aa8e4883fb 0x7f440687c90ffe 0xa8c3a2855b09fe 0x27d420e81731b86)) (q (w 0xddc1b881530e8e 0x27ec2928d890a6a 0x3b6c2e0890d0cca 0x1b34751874a83fb) (w 0x10743a280af0d7e 0x3b6c0b78153015f 0x54e262811f0962 0x22ac25780b70471))) (q (q (w 0xa942ad854d015e 0x1d1c70e815302e6 0x11c467f84891762 0x47c258857103fa) (w 0x157c0a28edb0b82 0x334476e8e8f098a 0x134474740af9db6 0xbea057c0af02a7)) (q (w 0x33dc0b982a902a6 0x7a433541538c3a 0x1f543a541e98286 0xbe417981e90e86) (w 0xdd4246837b02a6 0xb4c0a284b108e2 0x1cf20a9c0af0526 0x27d418687451c96))))) (q (q (q (q (w 0x1d443a1874b1dba 0x47c25882ab03d2 0xdf41b883770526 0x27ec0b982f305f2) (w 0x2bc30e8cf70b82 0x54c4868145098a 0x14146f8411f9db6 0x1d1a0f4cedb001a)) (q (w 0x3b6c0108eb7171e 0x19416f8e4e83fb 0xca40fe83d9061e 0xc6434686511062) (w 0xfac7778c090286 0xbe4179811f176e 0x14d41bb837102e6 0x54c48689fb0a4a))) (q (q (w 0x3b6c2e0829319ee 0x18741698145066a 0xde433240af815e 0x5140578d73023f) (w 0x3d52057ce991db6 0x206c27f85030a1e 0x1f341f287c0828b 0x7f61cd8b2882a7)) (q (w 0x17d211ccca10f59 0x2c44d64281937e 0x140c53285788547 0x171453682da85e3) (w 0x1c8c2ff87368627 0x11ac4ad84aa8647 0x3bb42158a490736 0x1d742ff876e8653)))) (q (q (q (w 0x86c2af83f286fb 0x1cf468a814d152e 0x2c191808d0116 0x21d4032819b1876) (w 0x27d41ed851f1ca6 0x15e21c2c81b01f6 0x46c77143bf8626 0xee42a08301095a)) (q (w 0x2bb428281e90766 0x35cc1bc853d0a6e 0x27ec5c08dd514f6 0x7ac0068c3102e6) (w 0x3a642e080af110a 0x2d8417d411b9db6 0x46c15482a51132 0x22140068c3102e6))) (q (q (w 0x2bc76d8dd503d6 0x281c39d411b9d32 0x23dc71380e1083a 0x7a664584ad094e) (w 0xfce05c80b71155 0x156c2a681e91d1d 0x7ac15482a505f6 0x26fc238816f1baa)) (q (w 0x15bc4fd8b570e8e 0x3b6c2e08a7b0236 0x3a3a0f4ce99015e 0x153419c8447094e) (w 0x7a46b9854106f2 0x17044fd8b57137e 0x3a6453d811b0ade 0x7c20f4c0af1db6)))))))) (q (q (q (q (q (q (q (w 0x5cc1378273023e 0x375408d856903d2 0x2bc74c81eb14f6 0x32242d940af9db6) (w 0x1f8a08dc5c91862 0x161c1f287db19ca 0x1ef430587fa823f 0x23474241e9815e)) (q (w 0x339436d8a6083e3 0x45e1b2811684df 0xd144ac8beb17a9 0x11e46ac874684e7) (w 0xba423b42a588e2 0xba607f8d248553 0x100c20484131af9 0xd965608d29136a))) (q (q (w 0x34120a8c1511e19 0x3432208c06d0436 0x3a42209c4d709a6 0x122661c8477898a) (w 0x12360f181e719a2 0x1d4a287c4c51e45 0x102438c453d99a2 0x169c2ab8bda8a87)) (q (w 0x8431088d3096e 0x78c0f388c90912 0x131426b84d303ba 0x33c41ec44899872) (w 0x39342c8854506e2 0x188426d88b10802 0xc1c6998794896f 0x182c35887ab0dba)))) (q (q (q (w 0x391468189c10796 0x227c3e187c90f82 0x165e14d884c8797 0x144a2e2c8110f3e) (w 0x37344268d831d92 0x14943a385c5067e 0x39c55a45138b22 0xc3c3a387b51cee)) (q (w 0x144e28983071a42 0xc1c426829b0f41 0xe0c2ac87b71032 0x38321c1c1430702) (w 0x1db43ae884d060e 0x18842dc83830a26 0xe0e30581430e7a 0x213475b830714e5))) (q (q (w 0xf2c3a483830fc6 0x183c27385910a4a 0x18842dc84c509b6 0x13f472681430e7a) (w 0x8bc20684b70c42 0x78c0f3820d044e 0x123461c84d303ba 0x3a43ae41e78912)) (q (w 0x3a66bb87b101ce 0x1f021c1c5c113f5 0x2dd21e5c76105b2 0x1cb2244c5691532) (w 0x23d2246c7350a4e 0x1f3438f87310296 0x144e10c8586896f 0x231c1ec805117d9))))) (q (q (q (q (w 0x45c27545c590da 0x1b3418d831909da 0x194c328864f0d1a 0x269c010411785b2) (w 0x17d60038cca8be3 0xa6452381bd0c5d 0x3146cb41bd852a 0x36f4126800c818b)) (q (w 0x18e62b88a548c6f 0x17ca327c3371931 0x109c5cc85b316fa 0xff44ac8b870b86) (w 0x1bb42c44653872a 0x2baa1b5c36906d6 0x19666ea86650706 0x2cc2334c5031221))) (q (q (w 0x140c1a58cff18a2 0x2ac46148aa68cf3 0x13746f44699884a 0x1d2c0aa87428d57) (w 0x257c5eb46b98e72 0x2e645d883388d77 0x1b6e45087cc8d87 0x1bb66f58e61046d)) (q (w 0x21ca37ecb4f1695 0x10ac57c46ff8b4e 0x149429386da8e03 0x1f4452871e8db7) (w 0x1962383c051009e 0x2bec56e465983d6 0x69c6bd470d8ad2 0x3872387cc9519d6)))) (q (q (q (w 0x1c562e08665137e 0x1c6e2aa89d10ab9 0x454018864300b5 0x2541b583ad0076) (w 0x1c72018c1d50f36 0xc47b288f5061e 0x1a5c18d84ef09da 0x5fc37b88b30c96)) (q (w 0x1be431f81f702f2 0xc627380cf00ca 0x30b201dcf350e85 0x33fc19c41158732) (w 0xedc25341799856 0x362c215841710fa 0x2ebc267883c82ff 0xeb619a8d2f084e))) (q (q (w 0x105e10b806911e9 0x13e225bc4b70f09 0x1ffa321cddd182a 0x1bde3f488111f02) (w 0x3e92396c03b0e75 0xe2c52047598b82 0x1d8618380ae8ebb 0x1d9e180830f11ed)) (q (w 0x7b23b7c02312a5 0x7b618e8319041a 0x13aa303c3010c0d 0xad435347959e12) (w 0x1e9670c879b857a 0x38643d8c2bd0069 0x1ed6401877f0f66 0x1e543d787b10fd5)))))) (q (q (q (q (q (w 0x1e14018882c8f63 0x1ec43c3878110ca 0x1cf403287910f6a 0x1ef470c87868063) (w 0x7d433a88b31efe 0x1ef43cd87868f63 0xad43ba47b78e6a 0x1edc23c89e50f2a)) (q (w 0x38246f547958f62 0x85c1918f8f1dbe 0x1e943d947b7841a 0x371a3d2c77f0e56) (w 0x1c041d447cf8716 0x20f426584208fab 0x2e1c1838825084e 0x292c1fe8e0912b2))) (q (q (w 0x24c479f4421872a 0x3ec1fe878d0ad2 0x14183830d1496 0x137407444cb8842) (w 0x181c76f88730d4e 0xce420084050b8e 0xfac74887610a8a 0x1cf41878e4f0602)) (q (w 0x1f3c07d8569061a 0x181e21083070996 0x1bb61fe8f870dd9 0x1bb41a182d30c0d) (w 0x1418081cf1202 0x15a41868e910ec2 0x1bb6210830701f6 0x226c16989010c0d)))) (q (q (q (w 0x3a4419c85c719ea 0x132c3e780fb0ad2 0x181e3768421060e 0x52c3d284b10f29) (w 0x1edc03281e71872 0x3e1c4c28f491dbe 0x1d7c3a386ed0c0e 0x1cf426587cf17ae)) (q (w 0xc3407d83eb1c9e 0x1d84180830f060e 0x2f920f3cdc70842 0x26e2210cee50432) (w 0x213c249844701aa 0x15c435e84cb8ec2 0x48c17d46079b8e 0x2e642298061021e))) (q (q (w 0x13cc08d830f1366 0xc0420188d307ea 0x1861ba8829000a 0x14942938be91ddd) (w 0x181c03084ca821f 0x43c40740619b8e 0x1082087c1e903ce 0x7a42f6810f08f2)) (q (w 0x1d1c78381e7101e 0x1d8468d410f8ece 0x144a08dc0610ebe 0x108639e81cf18ee) (w 0x7c41ed8f5f12d9 0x1afc4968421011a 0x46c27786cd0da2 0x1d9c3a380051e0e))))) (q (q (q (q (w 0x1843af810f072a 0x1cf2210cdc707ba 0xffc032808b096e 0x33f20f8ce8503e2) (w 0xce4518856f0b4e 0x1b5c0f8896d084e 0xe5408d842109de 0x1d9c1ee810f0e96)) (q (w 0x79c6e380610ebe 0x21ec313411b8602 0x22c3c8879483e3 0x23b474283ff00ca) (w 0xc3439e81f10962 0x1d2c08d89310ae2 0x1d843b3810f072a 0x3c1c1ee8dc703ce))) (q (q (w 0x43e030875f0e8e 0xb4c4978f1d101d 0x171c54c86230abe 0xc343c8814309e2) (w 0x43c20188c511a6 0x371c0f380611e0e 0x50c497406187ba 0x187c46282d30abe)) (q (w 0x112c5cc82250c46 0x100c469883d0e66 0x43e74883dd0f76 0x3a3a030c0611db5) (w 0xc1c6e380611b56 0x46e06a87d480c3 0x24d42588aef0709 0x147c0a587a50f2a)))) (q (q (q (w 0xc8c3c88d150e7a 0x204045808d004e 0x2094003800500ca 0x9e07d8dab072a) (w 0x1cf41878f151a29 0x1564112830d0376 0x276c0c083230ece 0x36ac1ca8c3b10ea)) (q (w 0x34bc070896306aa 0x46c7838747004e 0xc1c07d8761104a 0x7c66e3806103ce) (w 0x9c0f8830f0759 0x3ec08d8f070e8e 0x1d840308307104a 0x2c013cdc703ce))) (q (q (w 0x894474873c80c3 0x1ccc48c81750dae 0x21d41bb8a1109d2 0x394c4fa881d07ba) (w 0x1945f683470fda 0x20147428bb10142 0x12c426487bb11da 0x18c41ca800b1352)) (q (w 0x36f44128e911046 0xc1c05780270602 0x11c71d88968237 0x1d0c6fc8c750e76) (w 0x46439e81cf00ca 0x25b4262830d1d0a 0xc1c05780270602 0x26a448285030376))))))) (q (q (q (q (q (q (w 0x3e408080e1072a 0x94c218800d1326 0xc340e740478236 0x16cc0238eb102e2) (w 0x3418380af0862 0x2c653811b04a6 0x343c1484047804e 0x185c758889102de)) (q (w 0x20f42d985030ab2 0x2bc2188905072a 0x11c0058253001a 0xc1c7478027060e) (w 0x27d443a808e81f3 0xd1c0c0830d061e 0x26a428384c911da 0x3a441ca85590aba))) (q (q (w 0x2c07c8dbd104a 0x11e1838027008e 0x2ec40268eb30a31 0x3e61cb80091d0a) (w 0x1fb437786bf08b5 0xcec39e810f0a26 0xc342af881d0e8e 0xf7470488a712c6)) (q (w 0x12b46a2804d0d3e 0x3e44b688ed083a 0x20943188df70a0e 0xc1c05783011b7a) (w 0x351a07cc047072e 0x1a2c0da410183b6 0x404006881b0496 0x12b407e8053009a)))) (q (q (q (w 0x2bc1808eed094e 0x1d1a080c397060e 0x2fc439e87910f2a 0x30b4032807d010e) (w 0x2841a3882b1ca6 0x13147c88ef702aa 0x39cc26488ed09a2 0xc040068f891036)) (q (w 0xe5c18380af004e 0x11c07c81010962 0x1ed401887b0821f 0x13143838569021a) (w 0x19425880af09a2 0x22439e808700fa 0x1d1c1cb804f0ab2 0x5142ee86148063))) (q (q (w 0x1afc418871308b6 0x1ef43df868d0d1e 0xdf448d81470636 0x66c28f84c70676) (w 0xc8c10b814b0f2a 0x1d1c2af80311a2a 0x12bc6c38559083a 0x13402787430e7a)) (q (w 0x19403e80870112 0x140c2588397015e 0x12844d7410d9bee 0x43469783d71a8e) (w 0x4040878df70a06 0x11c1cb83070602 0x1182023cca701f2 0x24742ac40f99332))))) (q (q (q (q (w 0x2c44c9410d8732 0x329c030810f816a 0x2ffc0184061808e 0x23b47428bb10e86) (w 0x672018cdf70a06 0x34540a588c10f36 0x1940438743042e 0x3c146a3873d0646)) (q (w 0x140c01b85491d12 0x2cf40cd40379bee 0x28bc1ee88c30237 0x7f468a8f3d01c2) (w 0xc401b80d3134e 0xc1c18081010962 0x329c1ca8047017e 0x3444508403180c2))) (q (q (w 0x231c026887906ea 0xde1ca870906a2 0x207420e80f90a25 0x157c39e833b12da) (w 0x258c74283dd1c12 0x134517869f061a 0x141c01b87470a32 0x37dc01888250c62)) (q (w 0xc041ca810f00c2 0x329c02380bf060e 0xd1c50883d28063 0x23b42628ef70142) (w 0x2bc739881b0202 0x11c47e828d060e 0x341298ca7004e 0x2c01bc0311b7a)))) (q (q (q (w 0xc46de800d04a6 0x247402c4027804e 0x1f4517838d00be 0xcec03286668063) (w 0x17e6678a48808f 0x311a030ca831369 0x502069c87f116a 0x316203dc0f300f6)) (q (w 0x1472079cc6308ce 0xa41d440f98ace 0x4066348c6f1786 0x2f120a2ca810671) (w 0xf4c2e2892519fe 0x398a0a3c02106a2 0x840a389591052 0x16540ff81ce828f))) (q (q (w 0x36d41c5856b09be 0x120c774415587ee 0x3c6c528419d866a 0x1ee0ac807a83cf) (w 0x3d120a2c3510289 0x11ba0acc4690a2e 0x16bc2d985170166 0x56428b82e283e3)) (q (w 0x5660f885eb08d2 0x310a0f8c16106c9 0x26fa0fec21b0cf6 0x19020ffc4f9141e) (w 0x37dc3bd42178c5a 0xbb42ba86248523 0xcfc23c845e86cb 0x12c448383c686fb)))))) (q (q (q (q (q (w 0xe1625784ab0702 0xe043668817094d 0x3840998ab30ca2 0x2fe44394385870a) (w 0xea67a4878c871b 0x251c27744219bd6 0x194436086cd08be 0x69c29044538caa)) (q (w 0xfd45e941b18362 0x37140b943f5936a 0x12de37a8c2488b7 0x2e6a265c333155d) (w 0x2d7c2ac810d040e 0x1d5c464856f0c4a 0x118c54187490bfa 0x12141c58bd307ae))) (q (q (w 0x3bb2103c745136a 0x1214464867d1d5e 0x81c6de8e9f0e8a 0x81e240874511a6) (w 0x13ea26fc56f0ee1 0x275c0a186f10d4a 0x1cfc6e6817d1586 0x13a63a187550a4e)) (q (w 0x17843b885b91795 0x18943b844f38e16 0x3cd439d451385a6 0x50c27d830f0812) (w 0x13cc34b85130636 0x3da439e821909d2 0x12044da847109be 0x8424387550a4e)))) (q (q (q (w 0x137e3a182070786 0x1c640be821b0389 0xc0c507873f0e7a 0x3bac01084df0602) (w 0x81c1e189b5090a 0x1d3424387550a4e 0x7145d68ee6838b 0x7162438481090a)) (q (w 0x1034797856b0b7d 0x26d424381c50ea2 0x25ec3b841c58902 0x240433681dd02e6) (w 0x14a4299856b0a06 0xc1c1938f5c89bf 0x1a5c76c8143041a 0x1d5c2dd85e10e16))) (q (q (w 0x2d1c26f8753175a 0x121c3aa848508e2 0x15ac2ca85290a4a 0x714240840d136a) (w 0x13a64e3877089bf 0x137e24284df1192 0x2cdc279c5f90ea5 0x23244e383bd0eae)) (q (w 0x306c2318b148a27 0x1214243860f09e6 0x137e26f81c50902 0x50c3a18dcd11ad) (w 0x73c27d830d0606 0x17dc31c83930582 0x16e42aa890105a6 0x15bc312841f0a06))))) (q (q (q (q (w 0x137c3ab8bad1796 0x714289848108e2 0x121c3aa82070786 0x27da0e2c485136a) (w 0x3433e82bf19de 0x1d3c30087531192 0x1d5a0e7c485038a 0x7143a781cf0bf6)) (q (w 0x19f20e2c1c51dba 0x2f3a0e7c7531aae 0x2c4466a8a850a9a 0xca44e3842b0982) (w 0x17e43a98771119a 0xc1c3ab81c50616 0x10940f342079d3e 0x79e4c884f519e6))) (q (q (w 0x9ce5fe82730015 0x3b9a103c2071d31 0x1cea243c1c503ce 0xc940b3413b8276) (w 0x8426381c50126 0x286471543258252 0x34240b2873d0e86 0x50c3a283250e32)) (q (w 0x1ce40e289eb017e 0x27ac09d8021098e 0x1bd414080210526 0x36b4199853b0bae) (w 0x1d5c0e28487023a 0x9cc2eb411d840e 0x5443b8413b866a 0x474200886d0276)))) (q (q (q (w 0x51a08ec1c5040e 0x14c47a0413b919a 0x112409d8b09138e 0x13a209dc4f508d2) (w 0x47427a813b0696 0xb8c66a413b838a 0x29f450689ef047a 0x10942358e9d0a06)) (q (w 0x47409d840d1dce 0x51a08ec1c50eae 0xa2c12b413b898a 0x30c423584bb0166) (w 0x33cc20381ab084a 0x9ca09dc13b09ea 0x134c278802110da 0x4ec0f388c9098a))) (q (q (w 0x4ee0e2811d1826 0x2b9a0a8c4231cbd 0x101c2118f85122e 0x71426284f519e6) (w 0x47609d8e91023a 0x3a3c09dcd2f0e89 0xb643048e3f0e9e 0x381c6fe87390e32)) (q (w 0x1d0c0e285ff0eae 0x1d4a0f3c30b0e82 0x3be474742079202 0x79c0e0874f1db6) (w 0xc2c3a083110e7a 0x1964209890c8383 0x3a3c6c589c683cf 0x50411e84fd1db6))))))))) (q (q (q (q (q (q (q (q (w 0xc2c0e281c10286 0x7040818e8e8383 0x269c74741c18616 0x704028804d1db6) (w 0x27ac74740518616 0xc2c02889451db6 0x136c27c4051838a 0x9ce0a18f3d0383)) (q (w 0xa2e2f183170b11 0x3a3c74c84c50651 0xc5e76d81c51dba 0x19443468d950401) (w 0x131c05f8f3d0262 0x4743a881c513d6 0xc5c028873b0e86 0x1dc2192cee70ee2))) (q (q (w 0x243c1004413898e 0xd1405f83810e8a 0x27ac4e389a70676 0x3cf40738749119a) (w 0xc5c028873b0e72 0x3b9c20981c501c2 0x104c39c40e7864a 0x1d0c3ab80e705ca)) (q (w 0x2fea172c47701cf 0x269418380d71e4e 0xb9401083fb17fa 0x71407388c9098a) (w 0x265a073c31700a2 0x234c18381ab084a 0x39c27a831700a2 0x3c2c2a142e5838a)))) (q (q (q (w 0x11ac4cb80bf0356 0x1cec3a1811d0ea2 0xb943a284f500a2 0x71407386591b9a) (w 0x15bc674874c85cb 0x1a2c00685250a4e 0xbbc56b8af50c4a 0x102438c8167044a)) (q (w 0x1d0c6e682e5084a 0x13e40288273062e 0x4743a884f507ba 0x71407386590eaa) (w 0x1d22172c317060e 0x1d1452e860302a2 0x1cec2018409081e 0x13d41ee8273062e))) (q (q (w 0x1443a981c501ce 0x105c100415185ca 0xb9611285870df2 0xf7417282ef130d) (w 0x13d427c871902ce 0x1cec3a1815104e6 0x1d4418b80e700a2 0x1d3a028c1c5023a)) (q (w 0x17ec77387710652 0x71407380510eae 0x39e18b82ff00a3 0xc043608677094d) (w 0x2b1c0b386550702 0x4a40a180931556 0x37343798a5a8127 0x38b439e830d0e7e))))) (q (q (q (q (w 0x24c38c81650e86 0x1d54073874701ca 0x3a3c74c84c5015e 0x24e08881430562) (w 0x12542938cff0e99 0x157c49689df0782 0xfa418d892f0d26 0x1d0c38c82d9044a)) (q (w 0x24c39d815f02ba 0x1d5476d8edd01ce 0x50c1588e99015e 0xc34197409388e2) (w 0x38b4112806b0e7a 0x58439d87430e32 0x24c39c89bb02c6 0x3b8c0a180af01ce))) (q (q (w 0x3a6474784c509ea 0x2cfc61a40938562 0x13d4049875110e6 0x3b747478e99098a) (w 0x24e15880e7015e 0x15a459f89df0929 0x24e0498744823b 0x546281866d1879)) (q (w 0x1ea0aeccb50ea5 0x35a43fc407b991a 0x1d643a9415f8e96 0x1d4a172cb57038b) (w 0x126c0af43178ab6 0x20c6978f9a82bf 0x1ae40af874901ea 0x33c3a587f9062a)))) (q (q (q (w 0x125c37f8d408107 0x3b0476e856909a2 0x3d41888edb1d32 0x307c65a43258ff2) (w 0xcec19f81410e9a 0x107400588eb00fe 0x125c68b8b610702 0x3b7405784d11916)) (q (w 0x1d4475e8edb1d32 0x1d2407a830b064a 0xc3c3a3807b02be 0x1d2c3fc83150d72) (w 0x20c3a28143019e 0x50421686ea80f7 0x3b5203fc94518aa 0x1fc76e8cdb09a2))) (q (q (w 0x3d403d830b0e82 0x1fe435c815f0e92 0x1d2c0a18315019e 0x1fe17f8e9880f7) (w 0x3184282854d16c6 0x20e17f830116c2 0xbfc04184d11d31 0x3b6a041c2ff1db6)) (q (w 0x31743a940cf9dda 0x33c268807e8283 0xca2041c2ff0106 0x348c76d80cf82f2) (w 0x134417a86090e9e 0x1d04124808300fe 0x1ec3a182ff060a 0x1cd403587e280ff)))))) (q (q (q (q (q (w 0x20e4f0892280d7 0x32020afca390e75 0x1a43c74325898a 0x1e74437872b0196) (w 0x11e436b89e6865f 0x1a45dd865b1dee 0x3aa40578e731f1e 0x2dc05d84aa8783)) (q (w 0x342628c3104ae 0x3d5c5a340bb910a 0x3414408440f9826 0x104e3d387e31d92) (w 0x2084409821b1b01 0x39c3a3441780d2 0x121e142874c88ef 0xf5a25dc4c50955))) (q (q (w 0x16dc3a944d38802 0x107427f85a509bf 0x13c6065847689d3 0x271a279c2f5164d) (w 0x1d4a289c0211b12 0xbfc6a04517966e 0x14a645587528a3f 0x29ea2a1c23514f1)) (q (w 0x2d5c70b45558042 0x15765ab8c028ab7 0x36f21f4c3e90821 0x24003800d111a) (w 0x159e2fa87528823 0x1d0a192c4d70649 0x18f453845a580f6 0x172c73645b78a06)))) (q (q (q (w 0x3dcc3a245bb962a 0x10ae21587528b7f 0x1d4a125c24b0ea5 0x93c3a9424d849a) (w 0x17262e48752849f 0x1d4a2d8c5b10ea5 0x16cc3a945af8b5e 0x16d62da87528b67)) (q (w 0x1752281c5030ea5 0x22343a945cb8b36 0x14262cd85088bab 0x1d4a2d4c5a90ea5) (w 0x169c3a945ad8b5a 0x9662cd82588b4f 0x1d4a2e0c5c10ea5 0x10943a945c78b8e))) (q (q (w 0x109e2138752884b 0x10d2214c4290ea5 0x166c21c44358b36 0x10c621887528873) (w 0x1d4a217c42f0ea5 0x170c3a945ab8b56 0x95612a87528b87 0x1d4a129c2530ea5)) (q (w 0x166c4c145d7934e 0x141e2cd85068bbb 0x1d4a2fac59b12e5 0x2a143a9460193e2) (w 0x181e53d87528c07 0x1d4a30aca990ea5 0x2c643a9462d962a 0x190658687528c63))))) (q (q (q (q (w 0x1d4a33bc8510ea5 0x2ac43a9467b93de 0x67e0cf87528d17 0x1d4a143c2870ea5) (w 0x23343a9468f962e 0x1a965c087528d3f 0x1d4a35ec59b1685 0x2f3c3a946eb957a)) (q (w 0x1bc62cd8b068ddb 0x1d4a379cc1b0ea5 0x2ffc3a946f59852 0x37e2cd80de8dff) (w 0x1d4a383cbe10ea5 0x31843a9471396c2 0x1d6662f87528e67 0x1d4a16dc2db0ea5))) (q (q (w 0x30fc3a9475f9486 0x1d9e64987528ec3 0x1d4a3bdcc3d0ea5 0x33843a9479194d2) (w 0x1e6e65887528f2b 0x1d4a3d2c8ff0ea5 0x29c43a947b19336 0x1ede6ac87528f6b)) (q (w 0x35323ddcd570ea5 0x29f43a947cf8b36 0x1fa658e87528fab 0x2fd22e9c59b0ba5) (w 0x35cc3a947f98b36 0x204e5c487529003 0x1d4a40bcc590ea5 0x36343a9481d9ace)))) (q (q (q (w 0x208e6c587529043 0x1d4a416cd870ea5 0x36243a9484f9b26 0x219e6ea875290a3) (w 0x1d4a332c6650ea5 0x37fc3a9487b9c02 0x22365368752910f 0x1d4a448cdbf0ea5)) (q (w 0x166c5ce48959bca 0x76e0ed87529133 0x1d4a44ecda90ea5 0x166c412489f9cda) (w 0x22967758752904b 0x1d4a455ccd30ea5 0x166c73448b19d5a 0x15062a087529183))) (q (q (w 0x1d4a402c59b1009 0x24143a948cd98a6 0x6ae0d58752919f 0x1a8246cc59b12bd) (w 0x166c3f646a18b36 0x23a648887528fdb 0x1d4a010c0210ea5 0x3bb43a948eb9e22)) (q (w 0x23fe789875291fb 0x1d4a480c9d70ea5 0xd6c3a949059c2a 0x10de21b875286b7) (w 0x1d4a483cb5d0ea5 0xdfc3a9490d921a 0x243e5c6875286ff 0x1d4a488ccb90ea5))))))) (q (q (q (q (q (q (w 0x166c66e491393e6 0x24767c587529233 0x1d4a009c0130ea5 0x166c28c4925979a) (w 0x7ae0f587528a33 0x1d4a1f9c3f30ea5 0xca43a9492f96ee 0x122624487528653)) (q (w 0x1d4a2f8c5f10ea5 0x4bc3a942f185e2 0x116622c8752825f 0x1d4a189c3130ea5) (w 0x166c30d425b84b6 0xe0e1c187528c37 0x1d4a152c2a50ea5 0xb8c3a946538ca6))) (q (q (w 0x12ce259875285c7 0x1d4a1dfc3bf0ea5 0x1aac3a94147828e 0x19e633c87528d57) (w 0x1d4a38ac7150ea5 0x5e43a946698cd2 0x3ce079875282f3 0x1d4a32cc6590ea5)) (q (w 0x27ac3a946998d32 0x5fe0bf87529263 0x1d4a49ac59b16e5 0x3b443a9405f80be) (w 0x6760ce8752928f 0x1aea1d6c3ad0ea5 0x5643a9459b8b36 0x1aee380875282b3)))) (q (q (q (w 0x1d4a380cdf50ea5 0x79c3a9494b9dfa 0x5460a8875283cf 0x1d4a067c0cf0ea5) (w 0x144c3a94953981a 0x15562aa87528a27 0x1d4a2dbc5b70ea5 0x390439245bb8b76)) (q (w 0x3a4c14d81e88e4b 0x1a2602986888ea7 0x25563f884790ff5 0x1e143bf88650b0d) (w 0x236e46d813690cb 0x13562c384d50b09 0x3c3a247c4d7091d 0x1af24adcf2316d2))) (q (q (w 0x133619b838f099a 0x1af625384470d79 0x3d60ad80f51a49 0xca42408bd70829) (w 0x10ac1d78a130672 0x16ca20ac8fd1046 0x5846dd495f816e 0x58c693801492e7)) (q (w 0x13641fd8d2892ff 0x13660b1897f184a 0x11a42e2842511a5 0x58c3218f3a8b8b) (w 0x25fe26380208c87 0x2d32279c16309e5 0xe3c6ad49838612 0x188c15f8256930f))))) (q (q (q (q (w 0x165c73c49999862 0x78c5fc499b9ef2 0x16424d3c1eb0a7a 0x1c92411c8511046) (w 0x3e745438a7307ce 0x23cc426485188f2 0x164429288510f8e 0x1f8c1f3841290a3)) (q (w 0x27d442888070e6a 0x83458889890a0a 0x140c00043e79626 0x3e72209c41310a3) (w 0x1bda4dcc66b1c4a 0x1a5468288b310a2 0x1cac3ec81ed00da 0x104c4dc87c711e6))) (q (q (w 0x1d1c1f383dd12b2 0x18842dc85a91046 0x78c0f2866b0e7a 0x8bc11682271292) (w 0x5c413b8b13041a 0x12c42ba819f02da 0x1b647684c509a2 0x235411f830b163d)) (q (w 0x7b434680011dee 0x7b613b87c711e6 0xc2c0fb80690eed 0x1b9c2958f8902fa) (w 0x18fc423865f0bc2 0xa6c14e8725052e 0x3dfc7ce86d70d9e 0x1cf40e981ed08f2)))) (q (q (q (w 0x379c6c141ed84ee 0x1e1c0658f4f02ea 0x206430487bd0616 0x18842dc81ed0e6a) (w 0x794335873d12ce 0x8b4113894903c6 0x9dc2bf820d045e 0x12c42ba816d02e2)) (q (w 0x2c4c1af84c509a2 0x1b447685750e8e 0x1b62ba88ed1046 0x18940f2c1e318e9) (w 0x2a1a0f6c57500da 0x23f47398ef71dea 0x103443e85250cd6 0x164c1ee89590816))) (q (q (w 0x7b41038b131392 0xbcc0f181df0b72 0x18945b6836516f6 0x269c2ba819f00da) (w 0x3e54057406d8aea 0x77e03685071e1e 0x77c554882904e1 0x23b429d816d04ee)) (q (w 0x77e03688c10aea 0x77e0ef8365015d 0x3b620f6c5b90bc5 0x1b40ef87cf05da) (w 0x304c46085a480db 0xbe43e741df8286 0x16640f187ce84e3 0x113c247833906f2)))))) (q (q (q (q (q (w 0x17d45bd85751052 0x3b7a0efc17103be 0x8b41f585ed02ae 0x37ea0abc30b00da) (w 0x55e0ab82978aea 0x15d414ec22d1bf5 0xf9c0ab888a87cf 0x55c117829682af)) (q (w 0xa5e26b833882af 0x55c14b8b490cf9 0x15d431286210b8e 0x55e0ef814300da) (w 0x185414bc40d0b29 0xbcc0f186b90aea 0x55e0ef815705f2 0x50c20782f30b49))) (q (q (w 0x55c0a1840e83bf 0x2c4409f83d8881f 0x1514445859118fa 0x51c2e3822f12b2) (w 0x18943108dfb0042 0x103c1f385750f9e 0x4fe036815703be 0x50c5a289091811)) (q (w 0x4fc30c85a4828f 0x14f209fc13f028e 0xbe403685751e46 0x55e5888b0a828f) (w 0x19f20efc14704e1 0xb442f6427180da 0x34d445984ed00aa 0x213434a83dd12b2)))) (q (q (q (w 0x103e3a1829b063a 0xc74305829505cd 0x1b8c34b8e431c22 0x25642c885250a22) (w 0x1cd46c18cc70fc6 0x1f443fd8811100e 0x81c27f85a9081e 0x25241c0873d12ce)) (q (w 0x37e4106822f044e 0x9dc30782710842 0x1b40e9816d02e2 0x1aac0a38111027e) (w 0x16e431284db0962 0x15d417c81df0c42 0x51e2ba82f9053a 0xc620e9c2f307cd))) (q (q (w 0x3c8a0efc5e31092 0xa6c0ef422780da 0xfac664852503bf 0x4fc03681e9110a) (w 0x3b2a138c2b103a6 0x188422a84e11e62 0x9c40f1862500da 0x77a138c1470aea)) (q (w 0x18943de81e3153e 0xa7609f857506ca 0x115427083b71335 0x15d444282ed0c42) (w 0x74c0a3813f00da 0x792173c271053a 0x171c2248cf5113e 0xa741738f3109c2))))) (q (q (q (q (w 0x9c4113814700da 0x13847988f7883cb 0xbb4312862108aa 0x1b42ba81e50f56) (w 0x79613881d3028e 0x79429e82ed015d 0x22120f2c2270aea 0xbb444d8c75040e)) (q (w 0x2e2c2ba806d03c6 0x2bc11381e50b72 0x7942dc8b8b05da 0x7ae1bf81ea83cb) (w 0x7940f585cf18e9 0x1d4c4264271844e 0x1b413b81e907d6 0x16e415881d3027e))) (q (q (w 0x15d413881e30c42 0x7942ba8615081a 0x78c14b4271844e 0x15d430a82710c4a) (w 0x235a0f1c22703ca 0x1eac2dc8cf308e2 0xd9430f87bd0662 0x9c60f585750c2a)) (q (w 0x1eac4e4897d1099 0xa5e2ba87bd0662 0x1b6c27f89c30bc5 0x1f240be8f791982) (w 0x18842dc8597053b 0x1cf4036829705da 0x9c44648989197e 0x1854206813f03c6)))) (q (q (q (w 0x89c0f281eb0aea 0x7ac71281d304ee 0xb9e0e981e5044e 0x20c46608c051141) (w 0x389418c868d1cf2 0xb9c3e888111b06 0x262465f873d052e 0x185403688c9081a)) (q (w 0x78c13881eb0aea 0x4fc0e9822703ca 0xa741f541e384ee 0x1cf42dc806d0fa2) (w 0x10344648989197e 0x14f4312862108aa 0x89c2ba81e305a6 0x32ec4b341e583a6))) (q (q (w 0x14944088d83063a 0x2284426820d1292 0x15d40b6817118ae 0x4fc03681e50cfa) (w 0x262465f873d0b72 0x188422a840d1192 0x78c169853d0c4a 0x389413b82270aea)) (q (w 0xb4c113853d03a6 0x19f209fc57503c6 0x188422a84e11e62 0x51c312806d027e) (w 0x1b62ba81e305a6 0x134411a84211109 0x92417a8ea705fe 0xdbc633413f91ee)))))))) (q (q (q (q (q (q (w 0x4a47b18f3c828f 0x74e0948249098a 0x74e0e984d11e45 0x16920f1c3050b49) (w 0x74c39d83050a1e 0x1d8c0a487f083a7 0x79625d8f8c8293 0x16120f5ca050269)) (q (w 0x365410c8693125a 0x23a4059882c844f 0xce2138c7330282 0x19b42b4819f02ae) (w 0x1ba458041578a06 0x3c3c3618f22852f 0xb9e14d8318853b 0xb7648d82dd0fa5))) (q (q (w 0x161a179c4b119bd 0x147a112c3f1044a 0x21c42d42f98606 0x2844213833887cf) (w 0x258c3b78a810a12 0x1cda207c0230a46 0x386c2fd8413882e 0x143e3f78826891f)) (q (w 0xb7616e891b0f55 0x5f428fc21b1e9d 0x148e3d0872f1016 0x2052209c4130f51) (w 0x215c22e45238a46 0x15d601380da8a77 0x9c05a801901ad 0x147a2c8c575084a)))) (q (q (q (w 0x1ca43fb893f029a 0x1d2c305851f8efa 0x33040b945978e82 0x213c11d82ad0372) (w 0x166618b859705fe 0x173e401886f1eb1 0x173c28f85fd0825 0x1cf475380bf07de)) (q (w 0x6e44bb862087df 0x153417f823b055a 0x24342cc85970b4e 0x164405f873d07de) (w 0xf6c014815d003a 0x2a0419c837712b2 0x21b421284670046 0x119405a802701ae))) (q (q (w 0x767918f690aea 0x24b409a8d6110c9 0x13b436b86d10cb6 0x24cc26883e10f1e) (w 0x157c0ba819102da 0x12b42ac8a110962 0x13c0ec85070e7a 0xe546fb8115009a)) (q (w 0x27d41ee896300ca 0x8c72988750016 0x108c4b1839513ea 0x2d405f801d0856) (w 0x762ba8467004e 0x742ba8f0f0855 0x9c05a8b90822b 0x7664ac876e8373))))) (q (q (q (q (w 0x2d4005802317ed 0x6e400e811508ce 0x39c2ba401d8aea 0x111c11e401d803a) (w 0x4564698449003a 0x119c27e813907b1 0x4e608a801d08ca 0x45409c876f13c5)) (q (w 0x31aa08ac01d061e 0xc3c00e4139872e 0x8ee20287188373 0xf0c0ec84470e4d) (w 0x8f624f8cbc83b3 0x2882156c1150e95 0x346c3b7845d07ba 0x107405f874701ba))) (q (q (w 0xfbe0dc8115016a 0x3741f781d91d3d 0x19f20ecc1b9016a 0x76423284670d3e) (w 0x37320ecc2ad1e1e 0x1d0a209c2930ed6 0x104c188873d055e 0x21cc11086d70d2e)) (q (w 0x1dbc22583dd0476 0x2d406e823d0866 0xe2c15681b9003a 0x25140ec83951576) (w 0x76600e81d90732 0x88600e80d11645 0x8841cb83990cf9 0xa420789388443)))) (q (q (q (w 0x3234015801d0116 0x88405a81b901ba 0xabe32c8e9e8477 0x10d42ee83351395) (w 0xab41f78263055e 0xac00e808b047a 0x76411d80b501ba 0x1dc20ecc1b90442)) (q (w 0x98c21c83ef0cb2 0x22c01581d9072a 0xab411080dd047a 0xc140dc801d016a) (w 0xf9c1ed408b803a 0x206c618825681bb 0x119c4f141d9801a 0x17420dcc1b90056))) (q (q (w 0x26040b78b4d0b16 0x1a2c5d98eb504ae 0x140c347800b0396 0x372110c33503b6) (w 0x7404581b9016a 0x22c08a81e28117 0x19b4791401d803a 0x18dc40d408b9e1e)) (q (w 0x3762318c9c816b 0x254099811300b5 0x2a2a02dc64911e2 0x1a8c323805b0cea) (w 0x10fc2c385650ac6 0x3a02dc21b06d6 0x25c00b80a7042e 0x192c0fb81350266)))))) (q (q (q (q (w 0x16c37c863f0cb6 0x3e10d89e709da 0x1b4431f892d15a1 0x3e10d800f0dae) (w 0xe433a86490129 0x86c0e18897105e 0x3aca007c065001e 0x2d5c00bcaa5003a)) (q (w 0x16ca02dcbd10073 0xb4c210409593aa 0xc741738097841a 0x37440ef40a78536) (w 0x3d2429282d31606 0x44e2b485930842 0x4562818b5302f1 0x33a0dccb991ca5))) (q (q (w 0x19b43dd833908aa 0x6e2067c5030c82 0x6e61ca801706a2 0xe5441e8bd5099d) (w 0x2fc59e41c38856 0xa8c08541df935e 0x264c41e8a2f02aa 0x7b20e1c42b0386)) (q (w 0x3db440041e38a4a 0x24bc294853708c6 0xbb417582bf02e6 0x85e0c4815c83db) (w 0x5aa11dc5030521 0x5ae28180170dea 0xe544b68bb10dfd 0xc2413842638856)))) (q (q (w 0xe3c52042a38a06 0xe6c4b084ac855b 0x131459f8cf2855f 0xf740ef436b866a) (w 0x4540a841df8962 0xf9e19284f482a3 0x21ec4b389491bd5 0x330a1f7c503147a)) (q (w 0x103e0b8824b0f36 0x170432c8b4f16ad 0x38e07180168827 0xd4400b848110e1) (w 0x873 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15704932439),(1,27202970889757340920266758),(6,1917106),(7,2900664380113412069922025073008657),(9,626464461073684928479320195186),(10,1013430876934512797),(11,127008090284239),(12,968390482009923719),(13,8560262142083443318919),(14,14161666199),(15,72846304000435343800713398),(16,995415378846400626),(19,1695927),(24,936862535705043083),(26,279794096099992167325771186190),(27,13893034123),(28,1121523315238363340),(29,105562780213279),(35,60149335686491133622616095),(37,111611974123661),(40,15101255872),(45,1121528813870309583),(46,4543774792309250200223153719959688),(47,76171477238713925323776114),(48,8670983144970735247570),(53,9150512881256066441231),(54,139104395567159),(61,15032918049),(63,123160000913441),(65,569469042572393745457619320846),(66,1013423729169260689),(69,132506319429747),(73,123709018456123),(74,9150580471538992431218),(75,1139543212646965297),(77,435806883542358030672054009992),(79,1040449725517127830),(80,1035928528602734689),(83,792358098593123057195991621664),(85,18943588268311194510422012578471608343),(86,34456525938062699905761286),(87,2039994),(90,16913350837),(93,1139539363686203574),(94,134702255218834),(98,11437373171306787553299),(103,8892389116448727556210),(105,279803768576604373966018437152),(108,1058470171944280203),(109,117659959279767),(110,1035947225468428422),(111,9187460451637516640371),(113,1040453024387555530),(115,1843415),(116,8043618172539943247899),(119,8855419042361449373723),(120,1292558934397468686),(121,38386042735230309766337391595998986354),(122,123709756268701),(123,102814874558598),(124,8560329705972183736494),(125,16913219770),(128,69823804979453883109982376),(130,9335137998014611325100),(134,1062978718636040331),(135,1058466322848080019),(137,5132046387853694033956232042569760),(138,8892389116448593272946),(139,710606902395427608525661249562),(140,1008911880251736097),(141,5111721873476265970493245769334806),(142,9335169526511544508630),(143,911198830801286066893874798640),(146,554663635604325655665584472097),(151,1139531664957284466),(156,986402128183541899),(157,1058466319291236430),(159,9335137991967364071457),(160,1017933926738837618),(162,8523364152535823220878),(163,127008157278374),(164,8265123215508592926751),(168,72846451641947976275509362),(169,8855365002463449587776),(170,8892389103253648261258),(171,9335137998015349612658),(172,616564568016476080483823935602),(174,1058472919313989746),(175,47755816893586479461433370),(181,71032915266509249380204658),(187,1139531665762771132),(188,1058472920589369458),(189,128657894621280),(191,67707926540712351242518642),(192,1067469673812541582),(194,1044962122311000233),(201,1035929631336022183),(202,1085487920612253835),(204,79170139054095),(205,138553499009120),(206,9187514494833447780466),(207,1139540462795399282),(208,4612122915974116999197),(209,31435871731116696058249230),(210,36271648864101102483046444),(213,1139528917520367730),(216,127006882013353),(218,76473561092630749182853276),(220,8892389116448727556303),(222,960732746783178471124440047654),(224,1139534415279685789),(225,4888642612495138361615667000754290),(226,1139547608681250930),(231,1099006967107215474),(232,128654806810711),(233,139103052914721),(235,1589895470011703334),(236,1053963271567491218),(237,1058472919582457970),(239,547234484875516184432147161114),(241,1693488165703065656),(242,76472638710391065552306209),(243,9335174024612942643314),(244,14631256184),(245,26599578134303431016497166),(246,76473745609623726764548210),(248,123709487816849),(254,279803768724034196522601160718),(255,9187491979582747443345),(256,1531950),(259,1062978720179241074),(267,8671010155020405497970),(270,117277610963797497126060049),(272,39050758157558347525740937875790282866),(274,13577312604388260847633),(275,34156139369243294849949728),(284,138552291049550),(285,71032915284523648158122098),(286,995413179554685074),(292,123155906789409),(293,100617462112370),(294,102816485367922),(295,99517816004722),(296,1053968771272007719),(297,100617327632498),(298,102816350888050),(300,819754100241612915),(301,9335174018562608398450),(303,76473450479738995181469876),(305,9335110967620418527346),(306,931043344219167655751412547668),(311,36574175493948582075613232),(312,8338914727845095194738),(313,9335065929973333475361),(320,1121523865665241272),(322,31131869222130632009891854),(323,75264524660127114651353202),(325,7627097171416228316218063256559649),(328,8670987648569691291822),(331,1000369195234265582234898202696),(334,119310904819827),(336,11806461178465904492561),(337,71032915284528045936205938),(338,8080281956762583310425),(339,1085495068377948360),(340,1139514622124212257),(342,71032730817081811550978186),(343,1058470172011749515),(354,851278747542053002),(365,9187577556224219463794),(366,1135012671697158205),(367,86446239720617418101612558),(368,11806479223652350337056),(369,1017931725836279922),(370,9335174016915689930866),(371,11806461178467179749408),(372,1013430325232271517),(376,75264303281175584350568562),(377,12987503185538090393632),(380,1062978719843885228),(393,1121525514999603314),(395,9335174026812032729202),(401,138550948528144),(402,76473192207307015183794383),(404,8670960626972531286130),(406,7626800101776549316084055187292256),(407,2676402520823317751747073096962196836840636447),(408,9150449853955188408377),(414,3579060206902842753046),(416,9150666030035837517881),(417,76473708761182573486997692),(422,7969961824273397072010),(429,76473745650164368942637170),(433,626470506219332373586554446000),(434,1139543211641364653),(435,39881383643377746458808254021031510048),(437,9335137998014946959561),(441,927828394320977935),(446,103367622153040725921095702),(447,9335174030110500823154),(449,1139547609419292786),(450,542281209391555010140188172302),(451,827043686533867342118183862342),(454,76473561187229983072297136),(456,131954280636463),(463,1053957225595887754),(465,39881018525342561399556333858569052186),(466,13245271208861257801798),(468,9335137998013872963760),(469,37480722275694266527842348),(470,4766908538978287230469930816168050),(474,1581110),(477,9335174029561348718773),(479,9187537018878160076914),(480,39881586512048088641509995512298995743),(485,7600923335263932358715),(496,1008893188419747873),(499,76473192207307014848250063),(500,34155954825249060334985233),(501,119859653853248),(502,29319698112917294823981070),(503,76473450479741743289262194),(505,1139547605325471858),(506,8670983143871089336518),(516,123709286916241),(517,132505379938449),(518,132506252378321),(519,41875712476803164821712551397477662834),(520,15705006227),(521,9335174030110165229682),(522,76472675644424257424441458),(523,41875550215019623198408184581956222993),(527,9335110970919221928151),(528,1139543212648005808),(530,118211795902578),(531,120410819158130),(532,117112149532786),(533,120410953375858),(535,118211661160562),(536,120410684416114),(538,963886882650996851),(539,616562451916671906465533198450),(540,1040455223410811022),(542,8265069173412978876431),(544,8855364983772758269967),(545,138550948839478),(553,710640149700285549333606301718),(555,1080987069696835665),(556,1139531664151781490),(557,76473450479741741410156716),(570,871577493332486215196691660830),(571,1843286),(574,1121528814205796521),(575,4340945741489597362302450498011150),(579,69515263994895108306812942),(580,76473450479738444485828722),(581,1121520013012082833),(582,9150620967646654177296),(583,343044507442832873331268809302997765185558),(585,136354476007638),(587,1139531116342124698),(588,9150593985088197378198),(601,1098998718152204402),(602,1824026575072108616),(603,8892344074954693935261),(604,1040455772965273639),(605,1139534415481421978),(606,5131994359914411147643331310567456),(607,37480131907821365445066780),(613,9335169526511208890573),(614,9335110967620351402099),(615,121510733349021),(617,1085491219147604110),(618,7464223873909382567510261274902572),(620,1013428127551463581),(623,124258908258418),(628,97863179329587),(632,123698749366295),(633,139103321989277),(640,4206335084793312657414),(641,129208120270962),(643,15436898419),(644,15705333875),(646,36572404390318332344270870),(647,9298276029016866521177),(649,8597196169775274377330),(651,71335294367430789385797746),(652,8080637785666051260531),(655,39881505367553185154349684130587205654),(657,39881586526902160187200508175780667414),(660,1139547609016713330),(669,240186967199498103152007438358),(670,1139547610761625714),(672,626472923849610675058424225906),(673,1085497266461483153),(674,9150670557827942711496),(682,76473745632143375913828466),(685,626472924366146531271154008233),(686,9335174015815440072885),(688,41875550224941885146564326238527291406),(691,8486470661086043594866),(699,76473745654659724246352064),(700,1058470170803470504),(701,41875732783973988844894913459260096719),(705,4178456185445957092522482012119072),(710,626472924402976964624937893966),(717,76473708761182572748939379),(718,130568453148416927244681254),(719,8080642294215360282803),(722,15033958433),(723,134705409843314),(724,134705409581170),(725,134704335839346),(726,124808731189362),(727,134155586912370),(728,134155586650226),(729,134154512908402),(730,1099002567986659442),(731,40047760311273757084720126559883165810),(733,76171477279255118063509618),(735,113260301246479),(736,139104933027954),(737,136905641074802),(738,69823768090473735042678898),(739,139104664330354),(740,139104664068210),(741,1117027411990839411),(745,9335169523759611019379),(746,842271545871089778),(747,986406529451376754),(751,1292580927314640918),(758,123159933567072),(760,8154429267762761384050),(763,8707921672962785812686),(768,1017933926604423282),(769,9298276030116244635762),(771,1139547610761887858),(774,15053101673180065120314),(777,37783396393906147640672288),(778,1139540463198052466),(780,139104932995265),(781,102266796138550),(788,213856219643910),(789,8486466158039661658246),(790,76171477279255118197964914),(791,213308745809960),(792,1139534964968824946),(793,222652312666118),(794,124836680667673518697349151),(795,15705006261),(796,1139539913509404845),(797,279807093454649707523289243680),(798,72846451650959024357851345),(799,3547439),(801,1121520016166494365),(802,9187564043225508806832),(806,14206428078128464511811598),(807,9187564045424532250829),(808,3383583),(809,75264524660120517112094834),(812,1139547609688113266),(813,3547423),(814,138551351525440),(815,216057524879400),(816,990912328437547147),(817,3186983),(818,1139547609419415666),(819,26297162157928485549760526),(820,1058472916428152946),(822,1085496717980950733),(823,19647258394225192691089440),(825,3481903),(827,1058473471284658290),(828,8671010164368401842290),(829,124259646742642),(830,1917146),(831,2892087),(832,16624574905800796888285198),(835,3547447),(836,8117414163180929843339),(837,124259109585010),(839,1062978720179503218),(843,3547457),(844,8338896712343852466290),(845,75264155635160452833616006),(846,222656742391880),(848,981902925864427635),(850,9335174018015335997554),(851,19647258389713345988214801),(852,9335174030111171772494),(853,1139527816330846322),(854,66499000698567076326113426),(855,34156139369251542462447686),(857,3481935),(858,3514703),(861,986406525491798130),(862,8117553800061971415155),(863,3383639),(864,3449175),(865,1058466323519627468),(866,3514711),(868,8670956116774760177821),(869,4685796233235572398658551666794634),(873,3023201),(874,837765199746654355),(876,7674777888649368551563),(878,3449191),(879,1400676665629884454),(885,9003029041347177382002),(886,986399381619105906),(888,9335169523761758806131),(889,74962256311735308865028210),(890,124259378307186),(891,871584749544235018415329902624),(894,5132053817309458581753037564625034),(896,71032915262005098922950770),(897,4868332949770555592031013840355358),(899,9335070435223637811314),(900,1040449725315760270),(902,76473450479738995382894798),(903,75264524664630714949877934),(904,11806208973589243494429),(905,990912325082046578),(906,76473745564587181741637746),(907,3383631),(909,581900130225930512271197724686),(911,1080969473349263407),(918,105563720646689),(940,1017933926738862194),(942,71032730763038616022532234),(943,76171182131349938308202610),(944,1121520564580032626),(947,9335038901779036323954),(951,114363102060679),(952,2064602),(957,71032915275520298536501362),(965,279805884750272098667825020966),(966,9335137998013873062076),(968,9187577556224555032690),(970,1017937225139748978),(972,9150593984536427307062),(978,1139547610090455154),(983,9150593984536695742522),(984,9298276030114096889970),(986,71032952232058840738758770),(987,986407080079450226),(989,1099002568590942322),(994,8855486620552029077654),(1002,1017931727581429874),(1008,10551803340134145040398),(1011,8043744286519219970071),(1012,1139534962686836850),(1013,9150666047630171045977),(1014,9150593984536695955545),(1018,1139547609620979900),(1020,626472622134709627167352127603),(1024,1139547610493157490),(1026,123157785501792),(1031,131956026589296),(1033,1121511768487010418),(1035,8338874179505261527154),(1037,16913350842),(1038,986406527370879090),(1040,1049459124130234482),(1042,16912957555),(1044,14832836817),(1045,113813011112078),(1046,986406526230118514),(1048,3383655),(1049,1445673074652561430),(1050,62871780463815627174445190),(1051,1364647868610920486),(1052,9150621011627119288416),(1053,126451958292585),(1054,1058466873409683663),(1055,14508844018487257410486286),(1056,6420237140058287759494),(1057,1058459725644046478),(1058,1292568830941724704),(1059,3449209),(1061,299616552525263421529146122272),(1062,596758433233301089616807788576),(1063,1139534963089514610),(1065,3383599),(1066,36574286124865180886564896),(1068,9335169515515353694236),(1070,2892063),(1071,34155991687204313848209440),(1072,36573843430029008950460454),(1073,36574286196931022469922886),(1075,1139547609687883890),(1076,1117024664621293736),(1077,9150666051479267770566),(1079,8486511180284925698087),(1080,977397681265098894),(1081,1139544862318485724),(1082,116562259992721),(1083,11142297321521979711530),(1084,8670956116774760267930),(1086,8265082710607321956496),(1087,11806425149669892284448),(1088,2482463),(1089,1785915),(1091,1139534962821079154),(1092,8892344068353730928655),(1094,1121520564311597170),(1095,11437526296992653131814),(1096,8338910223695174844530),(1097,118211527385238),(1098,9335174026812368273522),(1100,8302021239149329752179),(1102,990912327095312498),(1103,1099007517198532722),(1104,1139543212648366288),(1105,7490080713748104462364),(1106,581901340000777810079152406642),(1107,1040449725315334286),(1108,1013430877135569050),(1109,76170628638939238846660722),(1110,1139543212648317130),(1111,19647258394216945615552526),(1112,623994324019964650324212531314),(1113,3514721),(1114,2892097),(1115,24181431311148993462222862),(1116,139101174472872),(1117,3449143),(1118,1292586425543950368),(1119,66196326350660617758793871),(1121,1013431426891784399),(1122,1139534415280070816),(1123,1040449725382910154),(1124,139103322218696),(1125,1139531116141191322),(1126,1017931725567844466),(1127,1017933924591100018),(1128,2398328957002448101393),(1129,123709286916303),(1130,3383607),(1131,36574286084320138514333728),(1132,9335169526510470668403),(1133,16624574865262352122691598),(1134,195611453197918226425913270294),(1135,76472860111866094232944800),(1136,279803768576604364068803043350),(1137,26599578080260235488083990),(1138,2547999),(1139,17833685210871661313736710),(1141,8634067138824910782578),(1142,139103053766856),(1143,1013431426891849943),(1144,3514655),(1145,9150593972441799458873),(1146,130868618266211813188427790),(1147,123158188507169),(1148,98416693690502),(1149,102816619585650),(1150,990912328974811250),(1151,69823546729544850863652978),(1152,1042382087290659613793833115686),(1153,19647258394225192422604814),(1154,9187537010630480781426),(1155,1139547610090717298),(1157,1139543210634641553),(1158,1139547610493419634),(1159,76473745654662473360932978),(1160,1058473471284396146),(1161,4685783854137226491796772124737650),(1162,2941271),(1163,990912328639283339),(1164,9335137993614417010803),(1166,1139531116543623282),(1167,13208413754460270542886),(1168,19647110820264355939139598),(1169,14508844000472858901004302),(1170,1121520566325100658),(1171,9150670557827942449320),(1172,8486340030308973068315),(1173,132505715417264),(1174,3481969),(1175,9335174016363585175666),(1176,986407080079573106),(1177,1135039063399211180),(1178,950359589014364275),(1179,1040445877024571527),(1181,8634062630277010899082),(1182,7084382987553988771984),(1183,8486484158686758821927),(1184,968387732895285383),(1185,968361341193633926),(1187,9335106467318923386994),(1189,121510330515570),(1190,1135043461982617789),(1191,8523382168583599734931),(1192,19647258394225192691040270),(1193,1139540460714762354),(1194,9150593986729276547159),(1195,136343804387383),(1196,132505379938511),(1197,139101979762803),(1198,13208332681418425950255),(1199,1098993768202395762),(1200,129207784136843),(1201,1058466322848465038),(1202,129207784038539),(1203,1139543212648317098),(1204,7084369466306188484638),(1205,5132066196407619980652129329676442),(1206,1139531116342493384),(1207,986406529451647123),(1208,8080642289267893158022),(1209,123709554925713),(1210,19647258430258388293386262),(1211,139100906021032),(1212,990912328974688403),(1213,139104060407989),(1215,8302030246898272804978),(1217,8560329705972519321768),(1218,1085481323139809415),(1219,8670960626971792859293),(1221,138554170409056),(1222,76473561115163589048770715),(1223,1139543212782157992),(1224,1085491220020134095),(1225,1058466323049865370),(1226,8560329705974331482318),(1227,7969961829223347151006),(1228,9335151500564605853842),(1230,1040445326866129038),(1231,8486470663288824971407),(1232,8486470663288824971398),(1233,76473708761179823500034248),(1234,1013428127551529110),(1236,120960977551507),(1237,68010194893598406512705680),(1238,995413729243398294),(1240,968388282987135177),(1241,139102785249468),(1242,123709622509772),(1243,7084401006900703273116),(1246,116562259968199),(1247,136904298930380),(1250,121510196502728),(1251,123709890977992),(1255,9335151511563212128460),(1257,1085491219147604166),(1260,1117016417008984224),(1262,123709823721632),(1264,126447528566823),(1266,29319845722916825407553568),(1268,26296202859679909463449626),(1270,1139539913039519898),(1274,1058466322915647686),(1275,1139544861244612796),(1276,9335174030110903435477),(1278,118211594494102),(1279,36572404367797585294180384),(1281,1121528813870252205),(1283,26599578134303431016529942),(1284,120410617782426),(1285,6973675491067398676618),(1288,127007620407462),(1290,16926990841650492131688462),(1293,1085473625149415596),(1294,8855450584058294812829),(1295,1121528813870252208),(1297,29319698144468883111936022),(1298,113647623771502378138214455),(1300,9335110968719057592490),(1301,64987548258139110620332170),(1302,86871888756769),(1304,1139539913509396685),(1305,15704998003),(1306,29319698112917294823981078),(1307,13577312604388730871887),(1308,26599578080272879938953242),(1309,623993417178057513059625566343),(1310,1085494518957400233),(1311,12987052816778052313120),(1312,8670987639222433071242),(1314,56221766037669437796352171),(1315,1747432393037717551),(1318,968389382498762887),(1319,8892389113150192607367),(1321,8486466158589753508040),(1323,1121520017039089872),(1325,10551929453568162258970),(1329,542278793642921171429886263318),(1330,1121523315976634537),(1333,1121523315976364201),(1335,65894353303314524758671559),(1337,9150512907648506642489),(1338,1040455772629491847),(1339,129207784546474),(1343,8671005660219488985293),(1345,1058469622188753101),(1348,74962293209726507833467080),(1351,1058466323049701515),(1352,11437373169657520209951),(1354,8707921672962785788108),(1357,132503232192657),(1358,8670983144970466771151),(1360,1139544861982859464),(1361,98416425255046),(1364,1121528814205984976),(1366,8486515704233438339277),(1369,24181431311140196295327758),(1371,70730683825120790760251596),(1372,8634058125577939419334),(1375,1085491220019650705),(1376,123708816728209),(1377,299615645461891771489036132384),(1378,596758433233301074223644999712),(1380,5132046386646391757549858316468368),(1382,1085495067505336481),(1385,1292568831210225696),(1386,1139531116543705242),(1387,1139544860908806301),(1388,9298240006267967611082),(1389,76171182131347190535807180),(1393,33853797224871843798065196),(1394,1058466322915647503),(1396,1058466873409667279),(1398,76473745650166570851860680),(1400,9335174027361318961352),(1401,4462672361673624434188937089769486),(1402,34155991687204313848217632),(1403,1139543212648267957),(1404,118211594018951),(1406,5132063720829772909830683879964879),(1407,1589819052812550214),(1408,931039717331005828323848421448),(1410,136354476007629),(1416,132506990485703),(1421,1044962120432017577),(1429,1058466873409265803),(1430,1058466873409495179),(1431,134702188298408),(1432,127008761258150),(1433,1139540462862295195),(1436,1040450275608019079),(1437,9335137998014275797193),(1438,29319845686869884500394006),(1440,129206643695786),(1443,1085491220020125856),(1444,9335137998014946812064),(1446,8560329705972183711912),(1447,1139544862318362829),(1448,1058466323184050376),(1449,1085496717980852429),(1451,136903762043084),(1452,8560329705974532849870),(1453,1117024664621220021),(1457,1139540462862344349),(1458,1139547610493149365),(1460,1139539913039519931),(1461,181970382438406),(1462,1139543211641249949),(1463,1139539913106366621),(1464,9335174030110903435433),(1468,76473708761182573487063239),(1471,586849774873455586068528357398),(1473,123159866687693),(1474,96718677764131256539545629),(1475,986403230916870298),(1482,1044962122311327951),(1483,8486479672687237652682),(1487,1058462474557808840),(1489,10588822942266880737311),(1491,117651435413527),(1493,1103511116020621519),(1495,837756402579759239),(1497,1058470171206344843),(1498,1040445877025063113),(1500,1842034374364004401),(1501,10551929453568162258958),(1502,9298086856938037305359),(1507,990912328639078547),(1508,1058460275534078091),(1509,1139544861915750605),(1513,1058460275534569670),(1515,1139543212648243404),(1516,1121528812326559913),(1518,76473450479738993235148974),(1521,1013430876330262673),(1523,12617969311018801094687),(1527,1040449725315375251),(1536,9335137988668561154249),(1539,9335174031760506552529),(1543,132504104632497),(1545,1139543211977146528),(1547,26297162157915291007500302),(1548,9335137992516986142927),(1552,76473708761182573151494313),(1555,1819489987075645487),(1558,932356186829086859),(1559,981904030141407378),(1560,139102986346675),(1561,74961702841851407526166688),(1562,1117027412326662344),(1563,1121514518809747640),(1565,138554572750960),(1569,12987016787981905428497),(1570,76473081472792229632860314),(1571,12987016787981637378080),(1572,968388282986668167),(1573,1139531116342476954),(1574,1085481323207401670),(1575,313091682872998208164800610350533086134406),(1578,986406529988247702),(1585,8523413684433464967302),(1586,8265082711157211136016),(1588,1040455773166624934),(1589,986402131404865678),(1590,1040449725651321031),(1592,1058470171944542378),(1593,76473561110659443088392348),(1594,9335169526511208628397),(1596,977399330801049742),(1597,1044962121573064870),(1598,128107534688406),(1599,279794095989347741577211330592),(1601,1135039063399170237),(1602,127008760782983),(1603,1040450275608436886),(1608,7600896314770914394139),(1611,1040450824827379878),(1613,1049465171377447046),(1614,1035947225669755014),(1618,1085496717980573866),(1620,26296202859679909463449614),(1621,12322934001327489499150),(1622,8855365002462174257199),(1623,7600923336362504347663),(1625,8523413693231168536710),(1630,995415378779332754),(1632,1139539913509134509),(1634,1085495068646342832),(1638,1053963273782313099),(1642,7969961829223346978962),(1643,76473745582604879591497916),(1644,1008927827130237128),(1645,1058466873409249419),(1647,12987016787981905813536),(1651,1085494518957547689),(1653,1121528814205984944),(1657,1085491220020134100),(1658,1139544862318485692),(1661,9187460452737296728210),(1664,65894353330339971014918343),(1665,8486466157489234174016),(1667,8892398125847945208020),(1669,121510397894811),(1672,972895730301067431),(1673,1058466322915647630),(1674,138550948642846),(1675,136354474958935),(1676,1080981022584717456),(1677,136354475982937),(1678,75264635318065312367788238),(1679,1914087023150120998),(1682,1013430323420307610),(1684,1013428127618662560),(1685,7600878300365559554063),(1686,120406858768467),(1687,1058466322848104590),(1691,9298194954326089850951),(1692,9150666051479267508390),(1693,9298276032309361516649),(1694,9150598488137800417440),(1695,1058466873409658961),(1696,8707921672960638042284),(1697,9150296691430516383774),(1699,8671005660219421343883),(1700,8892393606853006991505),(1703,1139540463198101692),(1704,1013431426757615773),(1705,1040455768535589002),(1706,13872496542763753201720),(1711,136903225057464),(1713,69823804974949733793865862),(1714,13208413754460270772262),(1717,1302574),(1719,8486430115490425069607),(1720,1139543212648267964),(1722,255045269985458178479815516191),(1724,100061396852759),(1725,75264524642109965081100456),(1727,117659958239255),(1729,9150620988537844391975),(1730,1085481323140030609),(1735,11437373169657520111647),(1736,6125438744705404038538038238920710),(1738,11806425149670160719904),(1740,995409880751382726),(1742,23878056036510077672480790),(1743,2398328957001978265617),(1745,10551749296938616569873),(1746,34154552733070276633559054),(1747,13208337187768711438383),(1749,1058466322915647623),(1751,1751932692720738310),(1752,1121530463808970936),(1753,1139539912234213546),(1754,1085496716705767594),(1755,1062978719374221482),(1756,1085496717511073962),(1760,1013430325634900122),(1762,9335137998015349260457),(1764,15237276345301798739990),(1765,1013430876934668495),(1766,136352328237113),(1769,1139531666568159420),(1771,1013430876665806993),(1773,1121520017106231513),(1775,1139543211977072800),(1776,1072087206259336866963938205728),(1777,14905261979072161218600),(1779,1085497268072161446),(1781,1139543212648169648),(1782,1085491220019675281),(1783,1085495068646301872),(1785,1139534415279661201),(1787,1058470171944542347),(1789,1139543212715114672),(1790,1139534415279677585),(1793,1085497268072161425),(1794,1085494517279621265),(1795,1139534415279677597),(1796,9335137998014544224463),(1797,16913350874),(1798,9150404801458388541468),(1799,127558851551271),(1801,108202661326189092844003375),(1804,160950038534037874867708354574),(1805,138554170064950),(1806,9187577550176570228920),(1808,1121528812259319953),(1809,136351656190009),(1810,136352327213111),(1811,117659959279639),(1812,23878683279857277890461727),(1813,10551893420373096783894),(1814,34155069282443334821085215),(1815,9335110971468507898056),(1816,75264635367604908268863694),(1817,8302021239699354034383),(1818,9335169524304802873450),(1823,23878683284360327426474001),(1827,279807093454708262015361998880),(1833,1085484072322023622),(1834,1085494517749383337),(1836,1612413468081176614),(1837,113643491624268673533354039),(1838,9150512902143969075257),(1839,5131991910937064201547978931167246),(1840,1139543212648169641),(1843,15704998013),(1845,7600761173241753772063),(1847,128656686399566),(1848,931005871798895159290219675704),(1849,136355146842232),(1850,128655343992862),(1851,7600896314764337471503),(1852,136355147104376),(1854,128658297274470),(1855,614090803558139169737283010694),(1856,128658297012326),(1857,128655344189494),(1858,1058466322848489614),(1859,138554169868318),(1861,76473745668175471400419512),(1862,123158187483167),(1863,1786042),(1865,119859251167286),(1867,1523837),(1868,2064570),(1869,113252852031503),(1871,2064618),(1872,72844864978737964850069660),(1874,1396198901371297842),(1875,123155906691105),(1876,131957100331120),(1877,76473450479738993033724076),(1879,8302021240799134081227),(1882,1058470170803527819),(1883,119860593377358),(1884,8523373161384681005198),(1885,596757829619378413292138127536),(1889,1040445326731919498),(1890,1040455771018895529),(1893,1916987),(1895,2064499),(1899,1058466322848006215),(1900,1523827),(1902,1917114),(1903,119859250855952),(1904,1085491220087267537),(1905,1139534415481405600),(1906,1499182),(1911,126458468450406),(1912,131953878524016),(1913,136351925076083),(1915,128657894359136),(1920,1058466873409659027),(1921,76171182131347190535807123),(1923,1499200),(1927,1917043),(1931,8744815161659289624774),(1932,75264524642109967430238414),(1935,8671010166567827783815),(1936,1058470171273437386),(1937,1785971),(1938,626468692313877894762253312090),(1939,118761685377159),(1940,131945757810735),(1941,8634085138376321482785),(1947,100610615795727),(1948,1013428676904624273),(1950,105563720744993),(1956,1139543212648112304),(1957,12322780866295170981919),(1958,277330306866150151540777033775),(1960,7084401006900166336668),(1961,138553096519758),(1962,138553901662310),(1965,11807033199941621514272),(1968,9298023790048297885727),(1969,1786049),(1970,8486322008206566809616),(1971,11806997106822568337440),(1973,8892344074404670046384),(1975,4543774792309250200229201235247240),(1978,8855473083357954695207),(1979,72544035498842526474166311),(1981,1040455772226838663),(1982,1013430876934611147),(1983,12987052816778924843040),(1984,12987052816778589241376),(1985,130869134851607621483626527),(1988,128655746875456),(1991,128655343878160),(1992,128655343976476),(1994,1085496717980688557),(1996,1121524965713928361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24dc46985c310d1 0x81c53b856d073a 0x9b416581730af2 0x6b42d784df102e) (w 0x321400380050cee 0x9b60ae818f0a06 0x1e54482863d0de5 0x19dc28183350d16)) (q (w 0x211c2f28754887f 0x37342dc81f30ce2 0x1b2c10683270b62 0x2d1c68385950376) (w 0x1bcc2388a77080e 0x8433c8b390672 0x9b421f84330872 0x140c642867702ea))) (q (q (w 0x1cf400280070052 0x6360ae818f031a 0xce41d783b109e9 0x14d41df85c30bd6) (w 0x6b4281818d05b6 0x6360ae818f0cee 0xce4010837709e9 0x1f5453b843902f2)) (q (w 0x57418482030412 0x6342818c630cee 0x21a4214892483e7 0xe741ec88d30c7a) (w 0x10ca136c1ad0016 0x9b40048817087e 0x80c10481db14ee 0x318c33b815d0612)))) (q (q (q (w 0x7ce0f9818d0a06 0x137a05ec0bd024d 0x49e0ae85030512 0x57428182890d15) (w 0x3444219420983e6 0x29dc0bc81270412 0x240f9815d0a06 0x151c199875e824f)) (q (w 0x2234443868b1a0e 0x15c34785790496 0x19dc0d68503024e 0xe72093c1f302ba) (w 0xccc1838a41004e 0x19dc0d685030a8e 0x49c0ae81f30316 0x17ac4e28f7c8413))) (q (q (w 0xa242d884df0672 0x6b42818535077e 0xfbc20787b084db 0x82431e828f0512) (w 0x19dc0ae850304da 0x2a104c12703e6 0x20d2129c68b04a6 0xc3c30b84e312e6)) (q (w 0x171446986eb1b96 0x76c53b839d02f2 0x49c1298209040e 0x5740c681f30316) (w 0x15c431641278a06 0x61c1418b2f0502 0x29dc19c8b31040e 0x185c27a418b8a06))))) (q (q (q (q (w 0x18b45328982831b 0x10cc0c58817031a 0xe7437580091122 0xd1c1b683710696) (w 0x5e40ed82070672 0x62e093850314ee 0x5e42e187910be5 0x7ce281818b14ee)) (q (w 0xb400583990f69 0x15f40b68d390a8e 0x2644537402d8a06 0x81c2148425005a) (w 0x49c53b817903b6 0x140c0c5867b066a 0x28543cb420983e6 0x195c3598f4b14e6))) (q (q (w 0x50c39d8889026a 0xbfc18584f5017e 0x205c39e846b168e 0x28f4299818506b2) (w 0x32944c88b2f1476 0x76c1c082070676 0xcd40938a7702f2 0x62c345823f0cf6)) (q (w 0x8242dd85030b5e 0x260c40b425383e6 0x11ac69c8547051a 0x94c2be802d02da) (w 0x29dc0bc81db040e 0x62c3458335024e 0x7ce10481f30a06 0x241ce83cd0f29)))) (q (q (q (w 0x49c53b81db03e6 0xbea0f9c5030316 0xc8415f83cd143a 0x188c61884f509f2) (w 0x7cc4b385710b8e 0x5e40c5868b0cf6 0x140c10381db14ee 0x171c0da418b824e)) (q (w 0x106419c8df302ca 0x13d427c8c3106da 0x185c01086ea83e7 0x8820f9c1f30cf6) (w 0x227c214800b006e 0xd1c19c88c90b8e 0x140c16581f306aa 0x5e42b4818b0aa2))) (q (q (w 0x63201bc1270ade 0xdc2d8868b137a 0x49c281856f02f2 0x63646985f6806f) (w 0x13d40f9c4631a01 0x63454a85170666 0x140c09380370c2a 0x8861a38b9e8413)) (q (w 0x4d403588d707d5 0x211c2f4875484a7 0x1cec27882530caa 0x1cfc0b08dcd0a4a) (w 0xbec18681850622 0xc8416284710286 0x16e459782d30582 0x18e44bd84fb09be)))))) (q (q (q (q (q (w 0x2f2c312860709ea 0x88454a85170412 0x18543478057031a 0x62c0938503006e) (w 0x295c2f587b4806f 0x140c0f985af0c5a 0x61627a8037024e 0x6120f9c42f0015)) (q (w 0x88454a85170666 0x1a3c0938503031a 0x2a541e684f4831b 0x63419b86f50cf6) (w 0x63609385030d1e 0x1f52104c5030f29 0x264410485b70596 0x1bd4345867b0ebe))) (q (q (w 0xdc2818335066e 0x8260c5818d0aa2 0x140c0b7824b1699 0x15e40c382568443) (w 0x61e28189110442 0xce41de83b90309 0x1b520c2c209031a 0x2cbc5a68891060e)) (q (w 0x331437581a703f6 0x2cc41b8834b0ebe 0xdc09385030666 0x62c0c681e10aa2) (w 0x199c39f41a78412 0x13ec09e81430e76 0xcec102875d060e 0xce41dc8bb3077a)))) (q (q (q (w 0x19428183510e8e 0x49c0d381850302 0x8240c5818d0aa2 0x5bc29b85d8827b) (w 0x7ec21b8d3883f7 0x137a0fdc6eb0a3a 0x4f43ae841d0baa 0x6045d981fb040a)) (q (w 0x2d4c1dc835506a2 0x8240d38339030a 0xdc0c6855103c2 0xde28181270316) (w 0x1652093c0210825 0x1374313413d8816 0x2b4c098418588a2 0x63642281328317))) (q (q (w 0xb4c6f388ed0c49 0x69e0fb831b02ea 0x2b6c1ca8f211b55 0x81620484f683f7) (w 0x42a104c30b1db1 0x26b2110c4ad1352 0x374c19c4253893e 0x11ac62a89fd0586)) (q (w 0x1e046a1878484db 0x146c3a280790e06 0x23dc378855f0a9a 0x11c420f8b5708c6) (w 0x3c8c1ca838f1d9e 0x31f4450834d1e1e 0x25e41368a2b1126 0xbfc18482530e7a))))) (q (q (q (q (w 0xe3c76c82091d9e 0x94e7878f23072a 0x1cf410489410b7d 0x19476c82530612) (w 0x3b64129896f0016 0x16fc39e42099e46 0x25c41ca82538612 0x8244a18f0f1e46)) (q (w 0x344129426d9db2 0x824136802b12c6 0xae0328f231e1e 0x3c3c791856f1b6d) (w 0xae0158ed881a3 0x11047238a730b05 0x141c1a585210a4a 0x5bc2ae8eb50322))) (q (q (w 0x9641348caf087a 0xc1c16881d30e7a 0x15a430e830b0612 0x12c426288ed0abe) (w 0x3442ac82ff1a5e 0x3b640e68109165a 0xac00280090736 0x3b3c7878f2300ca)) (q (w 0x34625186248057 0x3122104c3950bad 0x113c24c4253880a 0xf4056426988d6) (w 0x296c5dd827f1b1e 0x2002136c65b0d0e 0x1ec2141c5411f32 0x18419442898a06)))) (q (q (q (w 0x78c2d840618856 0x5d400685031222 0x211c13d827d047e 0x25b440d41e39176) (w 0xd5c005810900aa 0x20b44fe846f016e 0x15633e800d0856 0x140c4988a3102f1)) (q (w 0xce40bc8c86851f 0x11ac59c81f2858b 0x155453b8057160a 0xdc2b7868f0716) (w 0x140c31882c5051e 0x2c12147c05503e7 0x3ec0e381730ec2 0x29dc0ae8189051e))) (q (q (w 0xdc2818b3902f2 0xa3e1ab846f0856 0x2421786990c59 0x2d6c0c342db8a06) (w 0x5bc73f431184ae 0xecc0e583110f62 0x1094162833314ee 0xb6c0058503102e)) (q (w 0x10942354311851e 0xb160bc82c50643 0x2c1d98eb50621 0xb6c16285030ad6) (w 0x1c6c0774311851e 0x115c38f83a306e6 0x3b140db8125013a 0x1ec40b982fd030e))))))) (q (q (q (q (q (q (w 0x1cf42818965006e 0xb7a04ec73b0602 0x3d4c03c81f91102 0x253413a81250d12) (w 0x92c69c85b102ea 0xc3c39d809d02de 0x1cf42b583110602 0xee45d980490be2)) (q (w 0x72c0e481cd0d1e 0xb6c005805300ae 0x29dc0dd8337051e 0x12601b8503058a) (w 0x140c535888d02e5 0x118c18982f080af 0x73402b8c63102e 0x241c981cb0392))) (q (q (w 0x140c1628a77051e 0x291202bc1f30092 0x93c101819102da 0x23340ac84df1222) (w 0x15c005842f05c6 0xb1453b828f0092 0x502024c1f30a06 0x12440e882d11f2)) (q (w 0x140c14782c514ee 0x1dc03886288093 0x1c63868af680af 0x2762dd85c9113d) (w 0x4c2038c07104bd 0x3aa2077c27b11ca 0x496787800d11f6 0x5720acc8751791)))) (q (q (q (w 0xa6147802906ae 0x344a0c3c26715c5 0x1414361883d076e 0x2c40a089310ace) (w 0x2542058c0b9016e 0x13b440140b9841a 0x27d20c8c3dd11a6 0x122023cd2f008e)) (q (w 0x135c27d40cd819a 0xcec72c41b79a52 0x3a609480e88393 0x1b620e5c6190aed) (w 0x1a9c3e541f3868e 0x271a101c7830e5e 0x313c312424b934a 0x23b4211818112f6))) (q (q (w 0x3f4184882b12da 0x1c2401380530606 0x93e0448005072e 0xc242838df71465) (w 0x97e04483970e12 0x65c2be858f0415 0x252c12b816f02e2 0xedc28284e50ab2)) (q (w 0x97c47e8271138e 0x1402980fd049e 0xc241eb882b0012 0x9c04483970e12) (w 0x65e044839718d6 0x234c25384471355 0xf5c4158085138e 0x40c18183970112))))) (q (q (q (q (w 0x177c52d408581fa 0x424057420b8196 0x288c0af879c849f 0x30b419d8e271a2e) (w 0xe5c04483d707ba 0x2140818f3d01c2 0x9c0cb8747049e 0x224635830301fa)) (q (w 0x310c3904085872e 0x1dfa044c7a30f3a 0x66a0afc73d065e 0x65e1918d15029a) (w 0x4e4043807d1d4d 0x190c2268c32849f 0x1cb42548123002a 0x11403e8397098e))) (q (q (w 0x93c0a18139010e 0x4e4043807d145a 0x271c46181f28247 0x131c51641f3810a) (w 0x12a471984fa84bf 0x50c091824f04be 0x4e4043807d072e 0x389c0f5873a8247)) (q (w 0x93e20e874708e2 0x386a12fc48f0a45 0x1d1c39e825f0196 0x274c4fa8e8704bf) (w 0x1f40428027072e 0x7cc26288c30246 0x9d609c80870cc2 0x15644588c8305a1)))) (q (q (q (w 0x1e9a147ce871a2a 0x157c10d85ef04de 0x1c843d184ff0b4e 0x199c6fb85590f3e) (w 0x13c03e828f04be 0x10743a384c50986 0xcec00484c1086a 0x7cc127827506e2)) (q (w 0x4e403280870246 0xe5c01380850e7a 0x59a0f9c661138e 0xdc40f98def064e) (w 0x19412784fd04ea 0x271c263812300fa 0x21c01386611186 0x26c41cb84af0272))) (q (q (w 0xe5c33089c71186 0x141c6fb8f0e83e7 0x12b407183970bae 0xfc4007424f872e) (w 0x3e39087a30f42 0xf04333833b1899 0x206c7418e7511da 0x1f403280850e7a)) (q (w 0x7cc0918139010e 0x12b4013824f0e8e 0x97e1cb84af083a 0x345c53181eb0efd) (w 0x326c64e890d1c4e 0x7cc0918065188a 0x21c01380050e8e 0x93c00485190272)))))) (q (q (q (q (q (w 0x12b42578449083a 0x5f40fe426f872e 0x1dcc3c2871d0f02 0x3dd4496822483fb) (w 0x195c2a587431eca 0x2eec291883f1246 0x3c38f80650196 0x244c0af81fd001f)) (q (w 0x1cf417f826f1ca6 0x21c03e8065010a 0x1d1c0f981230272 0x93c0048519004e) (w 0x12bc25684490962 0x3a0fec25f072e 0x199c70d400f85fe 0x3c729826f8676))) (q (q (w 0x48c09c807d00ca 0x112420e824f0e8e 0x12bc0fe825f095a 0x21439e8027072e) (w 0x3e0fe81f31316 0x214007826f1225 0x1d1c091813900ca 0x93c0048519004e)) (q (w 0xe5c25784ad083a 0x4e4043873b03fa 0x1e6457f8f7e801f 0xcec64d85ef0f4e) (w 0x1d1c4ac8e53008e 0x169c1de86c30e76 0x13c2ac81db1bee 0x12b42588449001e)))) (q (q (q (w 0x2428c84af083a 0x21c09181f3049e 0x141cb80270272 0x2eec1ee88bc83fb) (w 0x1b4c2c3425f808e 0x1e8c04483f10436 0x1cf40fe825f0e42 0x156439d855f0e8e)) (q (w 0x12b4258800f009e 0x7cc12784af083a 0x19403e80870246 0xe5c01380850272) (w 0x57c4ac80468113 0x76c39d80890f3a 0x146420e8449001e 0x93c3a384af095a))) (q (q (w 0x13c043812303e6 0xe5c004813900fa 0x236a007c085004e 0x77c395886f00d2) (w 0x24cc0ca83e10e76 0x8fc12b80bf02e2 0x2a74264894b135a 0xee439f88fd0856)) (q (w 0x344c6a385070302 0xe5c0048df70ab2 0x384042873d004e 0x42402680fd00a6) (w 0x9c2023c00f0206 0xe5c002862b1466 0x3c084804d004e 0x9fa023c0470a0a))))) (q (q (q (q (w 0x3f4124404f848e 0x28b203ec00f0206 0x40c07e807d0806 0xe5c007804d07ae) (w 0x3c081873a80fb 0x28e423c8ef6810b 0x3a0c0578e73128e 0x14c07081db1036)) (q (w 0x1c243a383d70212 0x11c1ed833b004e 0x1f4007804d072e 0x4245194087810a) (w 0x46a044c00f010e 0x25b441e8a9d0962 0x384065820b083a 0xf6c19d882b0212))) (q (q (w 0x21403e83d707ba 0x15640c087090e8e 0x1341cb808900a6 0x21c30d8047001e) (w 0x3e013800f0212 0x11e0078f010015 0x9c2026c42b0955 0x4340aa407d85c6)) (q (w 0x235a042c3f70ad6 0x313452940878b72 0x40e2628af68113 0x22cc22e8d2d09d5) (w 0x43634686950d7e 0x46e48683830f89 0x1dd2091c503102d 0x1f4a09cc7ab029e)))) (q (q (q (w 0xe120a7c789029e 0x2c14361415587ca 0xda40d24171802e 0xc6c18e8c4704c2) (w 0x9e20c0c68d0d9a 0x8cc72a419582ea 0x14b41d58a36834b 0x3b920f9c223043e)) (q (w 0x5f413e41fd984e 0x139c03f8f628417 0x86e073874a80ff 0x3ce2123c5031699) (w 0x1fc10d4249890a 0x15bc28182f880ff 0x97e217895e849f 0x169202ac04900a9))) (q (q (w 0x1eca03fc07f01ce 0x53c40440e78272 0x53e4fe83388273 0x16ca137cf610f11) (w 0x96416842758b86 0xa3e2b7860684b3 0xb162368c7908dd 0x4ba16dc4b11efd)) (q (w 0x3c3c33e80b509a2 0x9fc11f84e8816b 0x2b1216fc17d1c26 0xb5c18d42f187ba) (w 0x2ae0558a2285f3 0x1b3a17ec4d10ec9 0x372413d430983c6 0x140c03843118d0e)))))))) (q (q (q (q (q (q (q (w 0x1b5c18886cc8627 0xc9e470873c8623 0x7aa197c4271249 0x196c09a4337883a) (w 0xd5e3678f7e869b 0xbde2e482f719e9 0x2eea1acc22b0279 0xb4c05c43699746)) (q (w 0xdb6278873e8173 0x2fc06580490e8d 0x1f8c0538796870b 0xb5c6f143938f82) (w 0x18a4319821d0542 0xa862998b1a843b 0x1eba16bcd991571 0xfd21cbc471002e))) (q (q (w 0x16221cec01706a2 0x1d720c0c3e50302 0x312a018c3f90062 0x3d2419c838d0896) (w 0x116a1c6c8d90842 0x1bbc0c043a39536 0x184425a82968757 0x1b5c3858a3f1efe)) (q (w 0x60c02181f8852f 0x32406186630c52 0x38ac0998213148e 0x18fc32d8f8305c2) (w 0x1cf473b82970d2e 0x142c0948277061a 0x10e3df857f0f7a 0x35e430981e306ad)))) (q (q (q (w 0x1efc02187930662 0x33c0ab87470f5e 0x1ecc3de8ed91d1e 0xe0435b8caa8087) (w 0x60e10c871b11ea 0xa5e1f281291cee 0x1d1c1c283091f01 0xc3415187930662)) (q (w 0x1ee41f282970e7a 0x3a3c3de87b30086 0x209a021ced90a06 0xa8e0ab82978bfe) (w 0x180406483370c59 0xb8628180e11b5e 0x1a7458084451efd 0xf8c1ef88470d9a))) (q (q (w 0x4cc1f686550ca2 0x291c32f86e705c2 0x1e4285829f03fa 0x7f6107821308f2) (w 0xd7c423852b04c9 0x18bc19c86910b7a 0xc6446b86e50df6 0x38415b82e10c02)) (q (w 0x9962ff85030a16 0x17942f381870631 0x19441f188470d1a 0x99409983ed0caa) (w 0x38a4109820f03fa 0xc3439e807908f2 0x15fc021850b0546 0x33c3a385030cda))))) (q (q (q (q (w 0x61e76c8e8f02ae 0x195417382b714b5 0x7f614d81e30d22 0x61c6bc82970886) (w 0x3a3c0ab80cf0e8e 0x60a067c0431db2 0x60e03c881f07ca 0xc3439e8e2d0ea1)) (q (w 0x83e0678043030f 0x1344109c7130015 0x3943b3876d1ef6 0xbe41d5426581c2) (w 0xa544ba429f8d1a 0x1b9c32f82d50482 0xa7c0f9821f0446 0x195c3288473125a))) (q (q (w 0x99452d8a35167a 0x28c40c1873d01b2 0x207c14b83e50c1e 0x140c2a4850b0f4e) (w 0xb9c3ad40d9867a 0x39415b8697092e 0x28d436b841d01c2 0x1d441f28c470a76)) (q (w 0x9c43a380d908f2 0x311a0c1ce8f0a06 0x110c61d829b0622 0x35e406c84790306) (w 0x33c10782710e8e 0x10c76c85031d1e 0x258441040438e96 0x5041468aa31222)))) (q (q (q (w 0x33e28180490052 0x2b92021c0430e89 0x23b457440d987ba 0x19a44c941839c12) (w 0xa4453a800b0862 0x10c0078ed90a06 0x240a021c7431d1e 0xb746628175041a)) (q (w 0x130426385311662 0xe0455941f3938e 0x109c1ee80e1094e 0x7cc67984f50c02) (w 0x1d140ab850300f2 0x33c0a8830d0e7a 0x54674780431db2 0x10646b18df3175d))) (q (q (w 0x26541bb88690ece 0x1314518817909ea 0x18b20abc0cf0a06 0x140c2608ad9047a) (w 0xb40b68d4083e7 0x63c0ae8b311a72 0x33c520800b071e 0xb61868503119e)) (q (w 0x5440ab81f3055e 0x3a3c02180cf119e 0x33e76c85030252 0x180421386690245) (w 0xddc4ca41238a06 0x28c40bc833909ea 0x1a420a8c503098a 0x83e173818f83c6)))))) (q (q (q (q (q (w 0x1d0414b81fd0e7d 0x1d1c6bc812302a2 0x3b64067850304e2 0x2632067c0431d1e) (w 0x372c25682211756 0x3c1ca84c5118a 0x271c4618bb4843f 0x100476c86f28483)) (q (w 0x2ba402383fb06aa 0x10c06783950482 0xf4a021c7431d1e 0x10a067c34707fe) (w 0xea120c12911ee 0xb201dc1431bda 0x52c191402d82ae 0xb403f812302a2))) (q (q (w 0x3cf42638cdb0076 0x3a3c09480430482 0xb40918dd71db2 0x131c01d8cdb0286) (w 0x4a402182411e7a 0x234a016ced91d1e 0xb441e8ae9084e 0x90479e84c71db2)) (q (w 0x1d0c0218e8f0252 0x1ef47bf87b2805b 0x55e0168f0e8087 0x1b3435684b10085) (w 0x4d40f58651083a 0x23ac19c42418252 0x80c48584b11c0a 0x39416c820d022e)))) (q (q (q (w 0x3e443048e290fc2 0xb4186873d00f2 0xb440d8e8f0252 0x1ce2101c02d1cde) (w 0xd8c15041a18342 0x38a40b9820d0a66 0x2db401688eb08b2 0x1d041018e8f09a2)) (q (w 0xc3439e8e6f02ae 0x1d2c016881b005a 0x39bc71681248407 0x1d04016830d0e7a) (w 0x80e09488f70406 0x7f2132c0c70269 0x20b43a341fd8196 0x3bc15b820e851b))) (q (q (w 0x3402a823f017e 0x1cfa150c73f0536 0x1d04150874703fa 0xb4101875502ae) (w 0x39c3048f2a8407 0xb4094820301cf 0x23b2150c0270407 0x8c0598999130a)) (q (w 0x9c402a85a91546 0x21c400f4023801e 0x1d9c56a834707fa 0x38403282d31196) (w 0x32c4f48ca9041e 0x3411f80230e8e 0x1d5401687930662 0x3a3c0ab82030542))))) (q (q (q (q (w 0x7f401187468167 0xb40598e83001a 0x55c15082030eaa 0x8e016881b1d1e) (w 0x7e1a383fd003d 0x28d400583dd0edd 0x5c23880e117de 0x19fc13e40b3817e)) (q (w 0x31ec258817509d6 0x2fc0598821009a 0x10ac238829b013e 0xa8e00780170e7e) (w 0xabe150802d1d05 0x23542c087051cb5 0x1b3c548831d1f02 0x340f1823f0d22))) (q (q (w 0x32c14d81fd0f72 0xb41518747055e 0x55c3aa82a10406 0xb477b80231d1e) (w 0x8e094802d01ce 0x8e011802d1f11 0x130426188ef11fd 0x1034049874081cf)) (q (w 0x8c01684c511d6 0x1cf2049ce8f02ae 0x38b43a041579e52 0x1cf40498e6f024a) (w 0xb440d802d061a 0x3f41cf40939e0e 0x13ec27c8d250d7a 0x3a3c0948f3d098e)))) (q (q (q (w 0x1fc0a18023005a 0x12540e040fd8126 0x131c03f814313ba 0xdcc2b041259e7a) (w 0x13ec10c83dd0812 0xc3439e81430ea2 0x23ac092803b0296 0x24c07e8f3d098e)) (q (w 0xb40948e8f0046 0x1c62049c0271e0e 0x2ec01140fd9b46 0xb440d802d0126) (w 0x39c75788fc8047 0x2f8c3964093802e 0x2ec40d40e78286 0x39442c84ac824b))) (q (q (w 0x3c00541fd81c2 0x25ca0fdcf0303f6 0x1b0c10f420388e2 0x26dc63a82fa843f) (w 0x40e1b581030686 0x34f2150cc210911 0x7c40b0840913ba 0x29c282416189b6)) (q (w 0x1d920f8c73f04e2 0xbf2151c4bb092e 0x35405042af898a 0x187c2d38d4081ab) (w 0x38d4268849716da 0xb562bf8e730eda 0x43206ac0d51059 0x38418d8951025a))))))) (q (q (q (q (q (q (w 0x27b47a48766821b 0x13442d586fc85b3 0xb643b4800d1276 0x3543a3810d041a) (w 0x3840508005054a 0xaf415b80e50c12 0x356186873d004e 0x21cc31285a717b9)) (q (w 0x38fc7c7410d8ad2 0x3bdc3b487dd157e 0x35415182af021a 0x384186873d05aa) (w 0xaf415b80e50c12 0x1d1206ac757004e 0x8c06a8027030e 0x3563a08e8f1db2))) (q (q (w 0x61e05f80cb0519 0x38343ad828d92ea 0x110c14d828c8547 0x143439f428d904e) (w 0x1343a387551af2 0x354151828d09a2 0x1d0407282bb056e 0x35676c80e11d1e)) (q (w 0xa36282863115f9 0xd145eb83210671 0xa8e14682c5010a 0x3d42033c0670439) (w 0x8ac21089270226 0x3ba089c06d0ad2 0x15120c5c18b0566 0x397a10ec5691676)))) (q (q (q (w 0xabe59d821d07ba 0x2c2e389851345 0x131403042b78b5e 0x15340c2814e858b) (w 0x25b416986ad071e 0x2c4173850511da 0x9c4416893113fa 0x129a058c42b0e7e)) (q (w 0x23b4206887d021a 0x67c7a48deb027a 0xad418d413d8ad2 0x4f476e41859c32) (w 0x19443468185041a 0xc3439e80270266 0xa9405042b59db2 0x12c421e83cb13ca))) (q (q (w 0x5cc082836b05ee 0x8cc117840b1346 0x15a409e819f041a 0x1e41b987e31cde) (w 0x9c186873d056a 0x35474787410252 0x612050c0231db2 0x1a34186873d02ae)) (q (w 0x1d12082c1330ca2 0x1d0401381051e6e 0x9e3ab80d50142 0x1db2050c42b055d) (w 0x13444798105822e 0x2bcc0c584b1098a 0x4cc05087470196 0x204476c8e8f01aa))))) (q (q (q (q (w 0x1e9c73987bd0046 0xd6439e40a1804e 0x67c050807900d6 0x3b647478e730ad2) (w 0x29c39f406b8786 0xdf2050c6510d1a 0x3a047418ef70196 0x7c43a380a10176)) (q (w 0x195432886c10d1a 0x872050ced90046 0x10ac16280bb82fe 0x35e439f87470226) (w 0x44e1e18ed90046 0x14147418271174d 0x1e439e8113022f 0x1ac05081310266))) (q (q (w 0x3a3c06a8ed90046 0x2de44fa406b804e 0x39cc3f180a19c12 0x28605083928227) (w 0x3a0c11f829b13d1 0x7c43a380a1001a 0x2860118ed90226 0x87447681830829)) (q (w 0x2fc6bf842b13fa 0x194409881170227 0x8c03580a10d1a 0x9c74780d51db2) (w 0x10ac4cf80b080d7 0x11c425883288143 0x1ee4058cc4719be 0x28405f818b0f66)))) (q (q (q (w 0xb141e1868d0d9a 0x28639f829b0252 0xe3c2a6819f0671 0x4c405f89fd12da) (w 0x9c43aa80a10ca2 0x38940c540a18856 0x35401387bd0f4e 0xdf4623880c822f)) (q (w 0x9745dc415788f2 0x27a418e87b90c1a 0x1cfc14d82e70316 0x4c4328868d022e) (w 0x8c05087471af2 0x3a3c013849b01aa 0x2862a4806b1db2 0x41625884d10209))) (q (q (w 0x1cf40468ed7182d 0x20f420e8047006a 0x2360328ed6806b 0x20f420e803508c2) (w 0x13140828806806b 0x296c32a86c1006a 0x1f8c13187470196 0x4163de881f0f4e)) (q (w 0x62a08bc2630e89 0x1e5c3d68a731af2 0xc741338bb882ff 0x1ee43068e7105ce) (w 0x195442387930662 0x1e720c2c6510d1a 0xd425884c51efe 0x1b3432a86c10f46)))))) (q (q (q (q (q (w 0x62a01ac1310ca2 0x4c40c280350536 0x152424d8ed90046 0x3e042588d3e806b) (w 0x2ab410f41859efe 0x1c841d688748317 0x1940338d130c56 0x1b5c34b865b0266)) (q (w 0x1e4c0c5879d030a 0xd406480cb0186 0x45c3a3817f072a 0x35401180a1020a) (w 0x4a476c8e8f004e 0x27a43a3403580d6 0x3a0c138823f0536 0x19e2828e73001a))) (q (q (w 0x9c03380350ead 0x3b6401180d51d1e 0x185467940279d2e 0x19e21580ba806b) (w 0x60c7048b110111 0x1ae1ca82630ad2 0x22609880e114c5 0x3a34013c0270e85)) (q (w 0x2ee09480e68143 0x1bbc30f85b90515 0x1ac438b855f108e 0x28c2061c3c50d5e) (w 0x237c064cbcb0b4e 0x27740e08d190672 0x50c7c783231dc6 0x35676c8f3d098e)))) (q (q (q (w 0xcfc25383810185 0x1d543a284270a4e 0x3b8c0b0875107ba 0x131c03f87470286) (w 0xa5c3de40c39e7a 0x3540618e9881cf 0x3b6479e84c70076 0x4a474780a10e9a)) (q (w 0x2ec01180270296 0x4a479e80a1098e 0x2a0a011ce8f004e 0x8c3a140278192) (w 0x301c2e6840a8047 0x35ea01dc5691142 0x6940b9822b16ca 0x2862978a03143e))) (q (q (w 0x102c4ca848313f1 0xc72050c52f0142 0x99205dc2990446 0x2d5c32c407580ea) (w 0x11c432c40c3851e 0x3aac0ee84208193 0x38c206acbdd12ce 0x41621585c10d4a)) (q (w 0x10ac2e086a51a39 0xec28480a0822f 0x19a4255403b8a5e 0xdc33e40a1902e) (w 0x3ce44e3417f9e46 0x140c09241a589f2 0x5fc76c830104e2 0x6960b281a48383))))) (q (q (q (q (w 0x76a0eec4c50ead 0x26a411081d900a6 0xf741e38381095a 0x56180801509ea) (w 0x1ab433480b70019 0x2acc1ee84fb02c6 0x12ac25380e10702 0x542388be7083a)) (q (w 0x195c36086b303ba 0x4a403c8e2b0caa 0x1d1c06583030e7a 0x14e0918150802b) (w 0x5205bc2391cde 0xc040e080b71d2e 0xc0439f817f1db2 0x18e41278c6c802b))) (q (q (w 0x140c181863118c6 0xc0433e80fb0052 0xc9c3fb40b78042 0x1ff433e83130606) (w 0x1fc44aa87d70bfe 0xc9c3dc417f8c16 0x19f407d83130606 0x5fc3d787b30f5a)) (q (w 0x2bc05b87470196 0x5679183b5002a 0x11ac236842318d9 0x1d1c76c8054816f) (w 0x9fa0bfc0bf0196 0xab20e0c1f90572 0x2cc46598339000a 0x48c13881c102ea)))) (q (q (q (w 0xc04304874f0a06 0x19cc3a081c18e7a 0x1e432a86571176 0x3b64181873d1c56) (w 0x5ca00ac17f002a 0x4bc005817f8312 0x13445b7871319b6 0xed400a8744825f)) (q (w 0x2d040b688be802b 0x151c43c80e30442 0x6e41ca89f50d86 0x942848c7b192e) (w 0x3c4a7800b190a 0x5c1a888a71e46 0x4a405f80cb0e8e 0x107c78740e3802a))) (q (q (w 0x5b600b8825100a 0x5b42738b050539 0x87a0b6c015002e 0x20944028f0f1132) (w 0x76642e80888373 0x3c3c3f68395030a 0x4a40dc41db9de6 0x6e6791816d002a)) (q (w 0x1d1c0dc84e703b5 0x540718f2302da 0x5c241814481c7 0xed405780e2828b) (w 0x182411d874e81c7 0x6e6071801502db 0x3405a80a504ad 0xf403983950006))))))))) (q (q (q (q (q (q (q (q (w 0xc045dd8a5b0112 0xe08880cb0936 0xd841d38e67097d 0x10c7c081850876) (w 0x1b043668be708be 0x44400186550ca2 0x139c3a380cb0936 0x26743b340038f7a)) (q (w 0xe241ca87231036 0x224032806901c2 0x2260658bbb14b6 0x10742588bc70019) (w 0x2f9c02181850482 0x114c36086cd00ca 0x139c06586550ca2 0xe5c00180890f7a))) (q (q (w 0x139c181873d0372 0xed43a380e3002a 0x8ec09240038e96 0xc0407180150606) (w 0x140c76540038006 0xc071830104e2 0x1b5c032834c8087 0x12c422784eb1d72)) (q (w 0x11c400780b3009a 0x10ac04f80bf002e 0x22402187b28113 0x38c00a80030126) (w 0xe05787411106 0xe540c2847903b1 0x14c46738246802b 0x6946ed81fe8087)))) (q (q (q (w 0xc0948ea6814b 0x3b64181816c8167 0x2041e88c62816b 0x56419c8a41133a) (w 0x140c17a86ab0062 0x182c33e80fb0292 0x2d476c80030602 0x702018c3030166)) (q (w 0x2f9c363863f0d0e 0x2ef42878603083a 0xc0439f80cb0252 0x3b64001807f0e8e) (w 0x2ce2ff80af0e7a 0x4ac15d82bd0d01 0x2d603f87470196 0x236c09b82b901e1))) (q (q (w 0x10f40978e6a81c7 0x5d405a80e300f2 0x2cc51883391662 0x1cfc06581290246) (w 0xc4001807f0e8e 0x3b6476585030e7a 0xc618188830602 0xce2021c5030085)) (q (w 0x2ce28181230cda 0x492018c0310e81 0x290205ac0310602 0x349466d80a1094a) (w 0x28601b8503098e 0x2940d289d90ef5 0xdc11d80a1145a 0x4a418080b50606))))) (q (q (q (q (w 0x3b64001807f0286 0x13445b140038062 0x85410888e68063 0x296001874c8143) (w 0x2d610480b10fb5 0x8e2078c1df1079 0x3d54073837d002a 0x28443b4111815e)) (q (w 0x149c41b81f88143 0x3bbc40781e9127e 0x31c09681870a02 0x1b3405a412d81c2) (w 0x4d41428651101a 0x2ef426888a2816b 0x175c10480b500f2 0x1362a48129009a))) (q (q (w 0x1f6c36086cd02ad 0xa1432a86511022 0x149c36f40b59776 0x35bc3f1850104fe) (w 0x1e403984410fb6 0x39a05ac129016a 0x2d41ca801503fa 0x384057804d0e8e)) (q (w 0xaf409682bb01ca 0x181430580ed01d6 0x140468f404d8a92 0x149c13f80730d06) (w 0x203c0f4893f050a 0x34bc21e40b59dde 0x1343ff828500ca 0xaec15e812d016a)))) (q (q (q (w 0x4a407080ed01d6 0x13630586050a92 0x23f42a680310ead 0x16e443140b5899e) (w 0x3d5461d80e704be 0x268400782630216 0x11c419d80b5175e 0x24c427f846f13fa)) (q (w 0xc040c382710856 0x2fc05780030252 0x1402075c0cb0e8e 0x19cc28881f9037e) (w 0x4cc32a86570dba 0x1814075874881db 0x3ae76585ff0c16 0x4b67ba80b11add))) (q (q (w 0x110415c80a10fb5 0x9fc03c807300de 0x4a409680a181c6 0x19cc32a88bb0c0a) (w 0x4c432886cd0cae 0x30ec69d8da6825b 0x13fc09682631eaa 0x17fc057860504e2)) (q (w 0x4b609886550dba 0x2846c181571add 0x195436088bb0252 0x194436686570ce6) (w 0x23407140a18262 0x13fc4088d830a2a 0x1d1c0508291002a 0x1b74057873d025a)))))) (q (q (q (q (q (w 0x1402046c1310caa 0x1444039806f048a 0x20e4037c0e304fe 0x18143ff880310de) (w 0x24fc293806e8143 0x234777880f03d2 0x195445d86dd0142 0xc0402680eb0262)) (q (w 0xc0c39e8ecb0a92 0x182c05786050006 0x1cf2026c3010e7e 0x32c0018303090e) (w 0xc0439f807f0e8e 0xaf415d804d0256 0xdcc742833880df 0x38c355856f00ca))) (q (q (w 0x65c7b282f50062 0xc09483e10a3e 0x1cfc03f87470196 0xc0c39e806f0602) (w 0x53476586050c16 0xeb41ae408d809a 0x28674289630672 0xcec22f8915123d)) (q (w 0xbd4355887507b2 0x3ec0f4814912aa 0x1d1442180a1101e 0x5f4071806500f2) (w 0xc094808d014a 0x1cfc03f87470196 0x1cf403780af0602 0x134302860b0606)))) (q (q (q (w 0x3194050408d9d96 0x19421e80691a26 0x2342f6886f01c6 0x181403783030e7a) (w 0x1fc3a3873f0196 0x4a41808ecb009a 0x8d42c9404d8006 0x34bc410854d06e6)) (q (w 0x19418082710bae 0x10ac07881c280df 0xf3c5bc408d8252 0x35c2075c2a308da) (w 0x3ec074802105ea 0xc046bf80e1105a 0x2f5c07540f1817e 0x2bc416812d81f6))) (q (q (w 0x32c0358442825f 0x4bc09bc7470fce 0xc0405f80f1010a 0x3d52078c0e10006) (w 0xa142a689290062 0x1cfc138806f0bae 0x1cf400181290602 0x1e4142406f81c2)) (q (w 0x5267778e931d6e 0x3d542218bbd0509 0x1d6c6ba8c9082af 0xc427f820d1252) (w 0x55c2b480d5027a 0xc040a4806f0e8e 0x1be39e80030252 0x7417a8b3b0685))))) (q (q (q (q (w 0x82409780fb01d2 0xc04280e1015e 0x5403580e6825f 0x286c6fd4015815e) (w 0x1b42b482f505ee 0x5474980fb01d2 0x3c4037812f0e8e 0xc0407282bb057a)) (q (w 0x1be30586050006 0x26844fe80b5175d 0xc0441682710856 0x2d605f80030252) (w 0x1894076831f1e49 0x31c060856900f2 0x7a475b8021127e 0x2d47778e9301f6))) (q (q (w 0x17fc30580030602 0xc046bf86050c12 0x2bc046812c816b 0x2d409b80c7810a) (w 0x18140018301017e 0x5f407140b58c16 0x4a47aa8bbd01d3 0x19c11a813c81db)) (q (w 0xc180873f01da 0x3b2c39e80af0c0a 0x1e407140f1809a 0x182c7498eb7127e) (w 0x22e44a98172825b 0x4f4118822d025f 0x3c43a381110ad2 0x18140018301025a)))) (q (q (q (w 0x2d409886550d82 0x3b2c181806f0e7a 0x72423440f1809a 0x24fc00e80d517ae) (w 0x2340638eef01f6 0x114a046c0850e7a 0x24fc4aa80e300ca 0x2343a380151d26)) (q (w 0x4c432a86dd01e2 0xc0c39e806f016a 0x2bc30280030602 0x560268ecb0c16) (w 0x21bc21e811301c5 0x1d9407283030e7a 0x66c2b4806b0062 0x4a4180879d0bda))) (q (q (w 0x3b2c05786050006 0xa140524031809a 0x32c09582bb057a 0x5439f807f0e8e) (w 0xc0c39e83010062 0x4f44bd8c0e80df 0x4b40768569027e 0x32c30280030252)) (q (w 0x5439f807f0e8e 0xc0c39e83010062 0x236037804d1d96 0x1ac03280e91ea9) (w 0x28630281290142 0x3ec76f85690a85 0x1bc04680850142 0x53406583030e7a))))))) (q (q (q (q (q (q (w 0x5403f87470e7e 0xc040268ecb0062 0x9f200ac7410006 0x5f4039827f015a) (w 0xa447914031807a 0xc409a403d8a0e 0xc632d86870262 0xc0439f84f10029)) (q (w 0x42c087824a809b 0x54104806109b2 0x3a62037c00f0252 0x1814001806f0316) (w 0x1be09480150e82 0x92439e84170645 0xc45282c50606 0x1d04302804d0bfe))) (q (q (w 0x34da026c06f002a 0x3842388a3909e6 0x58c2638dc109f2 0x16d2046c0150006) (w 0x129c50580a18a9a 0x27dc5508427122e 0x13e44ee8c35092a 0x29626289d91152)) (q (w 0x5943a6819915e5 0x1d1409484c5014a 0x1343a3808d1d32 0x1d0430280af0006) (w 0xc0439f806f002a 0x8a46f7404d9d1e 0x1b0c79c8371011e 0x27d457484c3138e)))) (q (q (q (w 0x10040078a4f1a26 0x5cc195895280df 0x1b41508ddf1bd6 0x1bc74980fb0ad2) (w 0x5409483010802 0x1be76c80af009a 0x25fc2898acd1155 0x18445282c51dc2)) (q (w 0x15a408e803480c3 0xc0308e99098a 0x3b64057804d002a 0xa84097400380de) (w 0x3a4c07d856900da 0x13400a83010006 0x1b0a001ced9015e 0x13cc0524035955a))) (q (q (w 0x4a43a085ff0eae 0x50c03f8ed9015e 0xe74780150006 0xc0400181250029) (w 0x2c444fa40038e76 0x5670481830ad2 0x9c2001c3050005 0x1d32026c0b103ae)) (q (w 0x512030c471002e 0x36ac005406f81be 0x29619f80aa811b 0x2f5a01ac2c50069) (w 0x2ae6098b491512 0x2b65a38d51096d 0x2102047c1ef011d 0x7bc11b40b583de))))) (q (q (q (q (w 0x2460f78090818f 0x24f206fc1ef0325 0x7bc56440e383de 0x3a60f7828681cb) (w 0x2902076c1ef1699 0x7bc63140f183de 0x43e0f78d7a8217 0x352088c1ef0521)) (q (w 0x7bc36c40d583de 0x4960f7870e8227 0x3ca080c1ef0201 0x7bc07c40f383de) (w 0x4a60f7816a81f3 0x91a095c1ef02bd 0x7bc09e412d83de 0x4de0f7823a825f))) (q (q (w 0x43201ec1ef0079 0x7bc021410d83de 0x4f603f87468087 0x8e00180230e75) (w 0x1a4209fc0030e85 0xcc43d5887f1202 0x1ef4293800304ee 0x35ac011414982fa)) (q (w 0x3bbc2938900829b 0x55e13b8263127e 0x61423c8ac31ddd 0x1a5445981570e8e) (w 0x1d4414d887f0d22 0x4fc3a08ed90c16 0x3642f64157829a 0x20e410c8da515ea)))) (q (q (q (w 0x9dc0ab880310de 0x1ec0a6813f0536 0x169206cc755027e 0x11e405241578006) (w 0x5f41f5804d0f86 0x1f340a987c10a4e 0xc3d587c90f8e 0xae463f404d84ee)) (q (w 0x8640be814910ee 0x29643f868d10a6 0x3bbc1f280b10ded 0x1a5445980a50fb6) (w 0x53406c8ed910fe 0x3b64026829b0ea2 0x200a058c14d01b2 0xa6c05887ff014a))) (q (q (w 0x53406c8ed9009a 0xe1c0628b6a809b 0x1b841d286870d6a 0x182c02080770dc6) (w 0x5f43c581a3123e 0x54c3e08d030a4e 0x1eac3e487c70f9a 0x1fc09e807b0006)) (q (w 0x152406c814d009a 0xbc47c040418eaa 0x102c10e404d88f2 0x2562033c0670856) (w 0x9ec10e823f0356 0x1ac07580bf003a 0x17b203bc08517ae 0x1ac03b8747009a)))))) (q (q (q (q (q (w 0x235414d85691db2 0x29c34a88b30d1a 0x19a03bc041027e 0x11ba033c569033e) (w 0x43413e833b017e 0x3bbc010817d12ba 0x35427f8ed900ce 0x1f62042c14d0082)) (q (w 0x1d1c02687ff1c26 0x20c44598077010a 0xa6c346869511aa 0x35427f8569014e) (w 0x1de09f8041029a 0x384a035c06b03d1 0x8343a38de10dc6 0x1f8c0f4812f00ce))) (q (q (w 0x1dc3de881100d6 0x35427f8ed9027e 0x4fc03d8041029a 0x1ae001865c8083) (w 0x472020c0411d31 0x1de703815b015a 0x2a43dc85011ac9 0x9f415c8011007e)) (q (w 0x5f443b89ff03ee 0x1a3441888d510a6 0x1672008c29b063a 0xfe293887f0d2e) (w 0x3ca4008407b9de2 0xa6c2a4817d00f6 0x460a6874d027e 0x4403b81031d1d)))) (q (q (q (w 0x3a6401180410006 0x231401a8e8e8023 0x9ac0504035807a 0x185431181b5094e) (w 0x9c19c8c35088e 0x131407a84f913ba 0x11c46fe40278006 0xcfc1f488611dbe)) (q (w 0x5f401a8eb70a4e 0x3bbc407813f0536 0x4f403f8143004e 0x8c008814d1db2) (w 0x15a405540358082 0x440a18041006a 0x82008c7551d32 0xa3a01ac0c3022e))) (q (q (w 0x3cf201eca7f076e 0x9cc4df872d1582 0x4605780108083 0xc008802d0e75) (w 0x22d402640779ad6 0xe5428c404d814e 0x12406680f280f7 0xfaa042c5030052)) (q (w 0x28600185030222 0x16c4598823f0329 0x28c42dc86870672 0xfac42a86d70246) (w 0x2843e08153188e 0x11e428180d50f9a 0x1dc04287470f8e 0x3b64001802d0e76))))) (q (q (q (q (w 0xc6e682770022 0xae433740a184ee 0x29610c8c7f0566 0x17941d38445097d) (w 0x1c142778f7f0e22 0x1a1446a88b30d1a 0xacc04385b0814f 0x1fac053888f047e)) (q (w 0x2cc40ba80a51006 0x48c518833906be 0x140c06a860f0936 0x1cec03b80850e8e) (w 0x4476c8003005a 0x28414d874104ee 0x211c5128910810f 0x21fc052869102ea))) (q (q (w 0xa6c043880f0bda 0x1d1c28180d50142 0xb439d8077010a 0x9dc0088ed90006) (w 0x28c425c40878e82 0x9dc0f480a50246 0x140c06a881f0f7a 0x1f4403b80111db2)) (q (w 0x15c0fb40a18006 0x23540ba81bd018a 0xce414f8b3110a6 0x4dc0918a3114e6) (w 0x201c10c80a103d2 0x21c3de87d1103e 0x1cec04287470a16 0x140c06a8003005a)))) (q (q (q (w 0x9dc0088ed900ee 0xdc09b805280af 0x1cec03b808500ae 0x9dc0088003005a) (w 0x34c11c40539db2 0x66c3a384791876 0x44407d40578536 0x214281806b00ae)) (q (w 0x3b6439d82771ad6 0xc0298011005a 0xa2202bc05301ce 0x10c4076816f04ae) (w 0x48c059862d0a62 0xb439d8d6b0a06 0x15c07d806b8006 0x9dc0088ed900a6))) (q (q (w 0x19dc43484f480af 0xce4598834f0312 0x3c4005838f0ef6 0x18b421881f31656) (w 0xdc09b812300d6 0x14c6b5808500ae 0x140c001802d0e76 0x14e76c82770022)) (q (w 0x9c01b405782ae 0xc016873b00ae 0x1fc0a18ed90022 0x1294454402780a6) (w 0x10c40f98b2b01e2 0xdc091806b0c5a 0x1fc0138d6b00ae 0x1cec28180530286)))))))) (q (q (q (q (q (w 0x9dc001802d1db2 0x2d6453240038022 0x8642c240118a6e 0xe0578002804f) (w 0x1352016c0070a31 0x122c39b40538abe 0x50c3c4826f0296 0x1ae476896a80af)) (q (w 0x157c45982f30c0d 0x1de6ca863b0d2a 0x14f4258855f1c8d 0x1de03b82d310ce) (w 0x1de2001c0031db9 0x1ddc3bf878500ee 0x6a45ab8644810b 0x43c07c857316e2))) (q (q (w 0x21e297851d024a 0x16c050c105024d 0x111c153890e814b 0x8fc0ba8529028e) (w 0xa4c4868a911b1e 0x2943a3852f1002 0x29e4ac857a814b 0x512001c0030e7d)) (q (w 0x9d2054c0390666 0xc3c01140ab8852 0x2e5a001c0af0006 0x33c04740238a9a) (w 0xe5402388ed1d0a 0x1a6c05a4047801e 0xe4037838b1b66 0x32f432c406f808e)))) (q (q (q (w 0x193c35440ad985e 0x45407440af8786 0x2ce04c80c68163 0x2d60fb8e0f0791) (w 0x3161418e1d04b5 0xa066c2b10005 0xbac00140cf849a 0x3660e3800281ab)) (q (w 0xa073c1cd0005 0x42400140eb8baa 0x3c6083800281db 0xa079c0ff0005) (w 0xb4400140f5858e 0x3ee177800281f3 0xa07fc3070005 0xc2c00141038402))) (q (q (w 0x41e1658002820b 0xa084c2cd0005 0xbfc001410d859e 0x44615f8002821f) (w 0xa08ac2c10005 0x95400141178586 0x49617680028247 0xa093c2c90005)) (q (w 0x334306412f965a 0x4fe5b48002826f 0xa0a2c6ed0005 0x1c1c00141479666) (w 0x52e3b080028293 0xa0a6ca8f0005 0x213c00141539026 0x56644e800282af))))) (q (q (q (q (w 0xa0adc9770005 0x3ad400140f781ee 0x58e364800282bf 0xa0b2ccc10005) (w 0x18dc001416b9f2a 0x5be174800282db 0xa0c1c2a90005 0x12cc001418585c6)) (q (w 0x62e56b8002830f 0xa0c9c3650005 0x256c00141958822 0x6664c38002832f) (w 0xa0cdc1ed0005 0x334136419f92de 0xe12c80028347 0x2a018c0cd0061))) (q (q (w 0x17e215807d00be 0x53c476817712d9 0x1284433407d93fa 0x19ec66640cd81ea) (w 0x1eec215805f0bb2 0x3540b9405f8eb2 0x696067817282ef 0x6d66e68a910e7d)) (q (w 0x363c0d1807514e5 0x241a03ac0cb0d0e 0x3cf2066c7a5019a 0x2fc50a416f82de) (w 0x10c404a81588347 0x389c531874a812b 0x6e60cf87471a36 0x1d0c1b38e470e89)))) (q (q (q (w 0x67c00580191b9a 0x6f607381bb0206 0x74c0de81b90a31 0x154431189f70962) (w 0x2b542e985cb0abe 0x3c8c3a8810f022a 0x174c0f087f88373 0xb20dcc1b9022a)) (q (w 0x34bc14e808f1e4e 0xdcc38d402d8206 0x15444fb802d08ae 0x141c56a85d30b96) (w 0x39c08181b90e3e 0xb6087811513da 0x1cc43e6834111a1 0x40c01687851eea))) (w 0x3c8c78781b9021e 0x2d9d9e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15704932439),(1,56826228947471803238989939),(6,1917106),(7,14698537099),(8,9187519004480456212649),(9,626464461073684928479320195186),(10,1139543212648259791),(11,127008090284239),(12,968390482009923719),(13,8560262142083443318919),(14,14161666199),(15,8892371093803075444918),(16,995415378846400626),(17,586854611499697320099380330703),(19,13577312604388730609711),(20,1058472920454586482),(21,14429347855),(22,5030631862444421301096829496279155),(24,1072090532207275337998464704534),(26,76473745627646373356224626),(27,1058472921126355058),(28,1121523315238363340),(29,76473745654668520271782003),(30,626472924181679089984504176754),(31,2454456322406842484918067816349728),(32,9335174021312192692257),(33,72846451641938078321229871),(35,626468692793686942745235603503),(36,1058472920454709362),(37,111611974123661),(38,344405803104593280469449782231131922817056),(39,11437499269896189689875),(40,15101255872),(41,7464513553994379998260925821222956),(42,127008022642802),(43,623997043734002280382778056737),(45,1121528813870309583),(46,4543774792309250200223153719959688),(47,623996741834741925980799418482),(48,118211392356441),(51,42041866001037801908814889798954762354),(53,626472924366164547868888203418),(54,139104395567159),(55,42041886268590915609762218872748793903),(56,9335137998015014060238),(58,4828500659719883984879414827332607612526264351),(59,5132066158321991996705743103713312),(61,71032472540147878844317811),(62,76472638732920062295376022),(63,1761313),(65,569469042572393745457619320846),(66,344407132413691494812243957335319178903582),(67,76473745654668521614262319),(68,571994494771501847447356047391),(69,132506319429747),(70,8670956117324985417866),(72,7600770205733803311151),(73,8523409192380924551282),(74,9150571452794127147122),(75,1139543212646965297),(77,435806883542358030672054009992),(78,9150643533480057020530),(79,1040449725517127830),(80,9335174030109829611634),(82,767599298102590438951554048031),(83,5111783787106199810167836115632335),(84,1121523315238363278),(85,1121513417150193778),(86,76473745551076383328977010),(87,9335174030111171854543),(88,75264524660127114046881839),(89,58034970263615799257325615),(90,6775072593529606585026371066912782),(91,8523382169133892862102),(92,57128275416953138807308302),(93,11806425149669825126432),(94,606657117106701645274896547980),(97,9335174026811630346354),(98,5132066197616545818278406691127410),(99,7084346956007787855919),(100,1139547609687277657),(102,9335174021863760420978),(103,12148170866),(104,9335115471219240435867),(105,279803768576604373966018437152),(106,16980091061),(108,15772000427),(109,117659959279767),(110,1035947225468428422),(111,1035929631335964719),(113,7084382987553854324783),(114,5132046386646391757549858316222511),(115,15771984011),(116,75264524660127114650861615),(117,98415552807026),(118,14698111115),(119,16926990841650492131721238),(120,14698111123),(121,14698127515),(122,12685041819),(123,10537361542),(124,103366039781530),(125,16980091037),(126,10552186154348875866138),(127,183),(128,69823804979453883109933103),(129,46),(130,159),(131,1466539),(132,1466523),(133,8523413684433464639535),(134,1400987),(135,193),(136,1548467),(137,7674777888648294653999),(138,1548459),(139,1548443),(140,1008911880251736097),(141,626472924366146531821647741042),(142,9335169526511544508630),(143,911198830801286066893874798640),(145,12013690994),(146,16980091053),(147,12684976283),(148,71032915266509249379713071),(149,39881505382408465625774246879419555872),(150,71032952232041246001872943),(151,129207382007947),(155,1837536825339363418),(156,9298167925029865488417),(157,1058466319291236430),(158,704545),(159,139103993290957),(160,1017933926738837618),(162,120410080436338),(163,139104060407963),(164,1139534965237260402),(165,136904365744242),(166,129207314825355),(167,968390482211733654),(168,5132031531366104849971841668333682),(169,136903292002418),(170,542281209981927381692559122446),(171,139103388999794),(172,120960977100914),(173,16980091048),(174,1058472919313989746),(175,129207784521867),(176,9335169517713907490961),(177,1058466322848481437),(178,139103993348269),(181,132506923581613),(182,1917109),(183,8302021227051547344929),(184,74962071826276326244540623),(187,139100905898152),(188,1058472920589369458),(189,128657894621280),(191,1040430481513177223),(192,560846487607681651636061299331575784505376),(193,139100905783329),(194,124259243548786),(195,134155116634226),(197,139104597278877),(198,19647110820264355939172366),(199,97024819964834275916177430),(200,871582331028445444661406564384),(201,139104395952301),(202,1917075),(203,16980222067),(204,1058466873409642653),(205,9335174024612271333490),(206,9187514494833447780466),(207,120410953302163),(208,5755947154283021475896),(209,45639015973513976258748430),(210,98417834786930),(211,3568530334905864208099545302053484225104183310),(213,1139528917520367730),(216,127006882013353),(218,93700901469985510829473823),(219,1139534415212970144),(226,1139547608681250930),(229,9335174030109829619916),(231,1099006967107215474),(232,128654806810711),(233,139103052914721),(241,127247965455200005283831830),(242,76472638710391065552306209),(243,9335174024612942643314),(245,26599578134303431016497166),(253,9298240006267967594703),(257,123705595404377),(258,8302025743848803926161),(259,1062978720179241074),(261,11437445227251558113302),(263,4685536234389827135951622015025174),(265,8117553767071521751154),(267,8671010155020405497970),(269,1761376),(270,626472622171607642006491906256),(274,13577312604388260847633),(275,34156139369243294849949728),(286,995413179554685074),(296,1053968771272007719),(297,1085485721588998279),(305,9335110967620418527346),(308,9150593988386933588118),(320,1121523865665241272),(326,5132063720829772909830683879923826),(334,119310904819827),(336,76473708761182573151199346),(339,1085495068377948360),(347,2821381867769768285201828621824797949308256370),(354,9335110970919221911666),(363,8634071641874446803142),(365,12987503189936136970272),(367,7261870192064704909931283600498710),(370,9335174016915689930866),(395,9335174026812032729202),(402,76473192207307015183794383),(406,7626800101776549316084055187292256),(407,1121520566727778418),(416,9150666030035837517881),(417,76473708761182573486997692),(429,76473745650164368942637170),(436,26296202859673312393682958),(438,123707272192023),(441,927828394320977935),(447,9335174030110500823154),(449,1139547609419292786),(454,626472622171607635956560248947),(456,131954280636463),(462,1058472921126330575),(465,76473450479741741410123921),(468,9335137998013872963760),(469,68457675951880885720917222853313921056),(477,9335174029561348718773),(479,9187537018878160076914),(499,76473192207307014848250063),(505,1139547605325471858),(517,132505379938449),(521,9335174030110165229682),(528,1139543212648005808),(533,120410953375858),(535,118211661160562),(544,8855364983772758269967),(556,1139531664151781490),(570,871577493332486215196691660830),(571,1843286),(574,1121528814205796521),(575,4340945741489597362302450498011150),(581,1121520013012082833),(582,9150620967646654177296),(585,136354476007638),(588,9150593985088197378198),(606,5131994359914411147643331310567456),(613,9335169526511208890573),(614,9335110967620351402099),(617,1085491219147604110),(618,7464223873909382567510261274902572),(641,129208120270962),(643,15436898419),(660,1139547609016713330),(670,1139547610761625714),(674,9150670557827942711496),(685,626472924366146531271154008233),(686,9335174015815440072885),(710,626472924402976964624937893966),(717,76473708761182572748939379),(719,8080642294215360282803),(723,134705409843314),(724,134705409581170),(726,124808731189362),(728,134155586650226),(729,134154512908402),(736,139104933027954),(739,139104664330354),(745,9335169523759611019379),(747,986406529451376754),(768,1017933926604423282),(769,9298276030116244635762),(771,1139547610761887858),(778,1139540463198052466),(792,1139534964968824946),(794,124836680667673518697349151),(806,14206428078128464511811598),(808,3383583),(809,75264524660120517112094834),(812,1139547609688113266),(813,3547423),(818,1139547609419415666),(822,1085496717980950733),(825,3481903),(830,1917146),(837,124259109585010),(843,3547457),(848,981902925864427635),(850,9335174018015335997554),(852,9335174030111171772494),(853,1139527816330846322),(861,986406525491798130),(863,3383639),(864,3449175),(865,1058466323519627468),(866,3514711),(878,3449191),(890,124259378307186),(896,71032915262005098922950770),(906,76473745564587181741637746),(907,3383631),(911,1080969473349263407),(918,105563720646689),(947,9335038901779036323954),(951,114363102060679),(952,2064602),(966,9335137998013873062076),(978,1139547610090455154),(986,71032952232058840738758770),(987,986407080079450226),(1012,1139534962686836850),(1018,1139547609620979900),(1024,1139547610493157490),(1044,14832836817),(1046,986406526230118514),(1049,1445673074652561430),(1052,9150621011627119288416),(1053,126451958292585),(1054,1058466873409683663),(1055,14508844018487257410486286),(1059,3449209),(1061,299616552525263421529146122272),(1062,596758433233301089616807788576),(1065,3383599),(1071,34155991687204313848209440),(1075,1139547609687883890),(1076,1117024664621293736),(1077,9150666051479267770566),(1079,8486511180284925698087),(1080,977397681265098894),(1081,1139544862318485724),(1083,11142297321521979711530),(1086,8265082710607321956496),(1087,11806425149669892284448),(1097,118211527385238),(1098,9335174026812368273522),(1104,1139543212648366288),(1108,1013430877135569050),(1110,1139543212648317130),(1111,19647258394216945615552526),(1113,3514721),(1115,24181431311148993462222862),(1117,3449143),(1123,1040449725382910154),(1125,1139531116141191322),(1130,3383607),(1132,9335169526510470668403),(1133,16624574865262352122691598),(1134,195611453197918226425913270294),(1137,26599578080260235488083990),(1138,2547999),(1142,139103053766856),(1144,3514655),(1147,123158188507169),(1150,990912328974811250),(1152,1042382087290659613793833115686),(1153,19647258394225192422604814),(1155,1139547610090717298),(1160,1058473471284396146),(1164,9335137993614417010803),(1166,1139531116543623282),(1168,19647110820264355939139598),(1169,14508844000472858901004302),(1171,9150670557827942449320),(1173,132505715417264),(1174,3481969),(1175,9335174016363585175666),(1176,986407080079573106),(1178,950359589014364275),(1187,9335106467318923386994),(1193,1139540460714762354),(1195,136343804387383),(1196,132505379938511),(1201,1058466322848465038),(1203,1139543212648317098),(1204,7084369466306188484638),(1213,139104060407989),(1218,1085481323139809415),(1223,1139543212782157992),(1224,1085491220020134095),(1227,7969961829223347151006),(1233,76473708761179823500034248),(1241,139102785249468),(1242,123709622509772),(1247,136904298930380),(1255,9335151511563212128460),(1264,126447528566823),(1270,1139539913039519898),(1283,26599578134303431016529942),(1284,120410617782426),(1288,127007620407462),(1290,16926990841650492131688462),(1300,9335110968719057592490),(1318,968389382498762887),(1325,10551929453568162258970),(1329,542278793642921171429886263318),(1337,9150512907648506642489),(1352,11437373169657520209951),(1361,98416425255046),(1364,1121528814205984976),(1371,70730683825120790760251596),(1372,8634058125577939419334),(1378,596758433233301074223644999712),(1386,1139531116543705242),(1398,76473745650166570851860680),(1400,9335174027361318961352),(1403,1139543212648267957),(1404,118211594018951),(1410,136354476007629),(1432,127008761258150),(1437,9335137998014275797193),(1440,129206643695786),(1447,1139544862318362829),(1448,1058466323184050376),(1451,136903762043084),(1464,9335174030110903435433),(1471,586849774873455586068528357398),(1473,123159866687693),(1474,96718677764131256539545629),(1475,986403230916870298),(1482,1044962122311327951),(1483,8486479672687237652682),(1501,10551929453568162258958),(1509,1139544861915750605),(1513,1058460275534569670),(1515,1139543212648243404),(1516,1121528812326559913),(1536,9335137988668561154249),(1539,9335174031760506552529),(1545,1139543211977146528),(1548,9335137992516986142927),(1560,139102986346675),(1562,1117027412326662344),(1563,1121514518809747640),(1578,986406529988247702),(1588,1040455773166624934),(1592,1058470171944542378),(1593,76473561110659443088392348),(1598,128107534688406),(1602,127008760782983),(1611,1040450824827379878),(1620,26296202859679909463449614),(1622,8855365002462174257199),(1623,7600923336362504347663),(1642,7969961829223346978962),(1643,76473745582604879591497916),(1644,1008927827130237128),(1653,1121528814205984944),(1657,1085491220020134100),(1658,1139544862318485692),(1661,9187460452737296728210),(1669,121510397894811),(1677,136354475982937),(1685,7600878300365559554063),(1687,1058466322848104590),(1700,8892393606853006991505),(1703,1139540463198101692),(1705,1040455768535589002),(1706,13872496542763753201720),(1711,136903225057464),(1719,8486430115490425069607),(1729,9150620988537844391975),(1730,1085481323140030609),(1736,6125438744705404038538038238920710),(1738,11806425149670160719904),(1742,23878056036510077672480790),(1743,2398328957001978265617),(1746,34154552733070276633559054),(1749,1058466322915647623),(1752,1121530463808970936),(1753,1139539912234213546),(1754,1085496716705767594),(1756,1085496717511073962),(1762,9335137998015349260457),(1766,136352328237113),(1775,1139543211977072800),(1781,1139543212648169648),(1793,1085497268072161425),(1797,16913350874),(1801,108202661326189092844003375),(1808,1121528812259319953),(1809,136351656190009),(1811,117659959279639),(1813,10551893420373096783894),(1815,9335110971468507898056),(1834,1085494517749383337),(1838,9150512902143969075257),(1840,1139543212648169641),(1852,136355147104376),(1854,128658297274470),(1858,1058466322848489614),(1861,76473745668175471400419512),(1869,113252852031503),(1871,2064618),(1872,72844864978737964850069660),(1874,1396198901371297842),(1879,8302021240799134081227),(1885,596757829619378413292138127536),(1889,1040445326731919498),(1895,2064499),(1927,1917043),(1931,8744815161659289624774),(1932,75264524642109967430238414),(1935,8671010166567827783815),(1937,1785971),(1940,131945757810735),(1950,105563720744993),(1956,1139543212648112304),(1958,277330306866150151540777033775),(1965,11807033199941621514272),(1971,11806997106822568337440),(1973,8892344074404670046384),(1975,4543774792309250200229201235247240),(1978,8855473083357954695207),(1979,72544035498842526474166311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546962 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3692047c10f0e85 0x6e6081829b13c2 0x1d1c07c893518a9 0x240c05f80cb05a6) (w 0x6e46c187e31b3a 0x40c10c850718e2 0xb47918c711d36 0x1cfc081808f0a0e)) (q (w 0x25a40be803e8373 0x6e43c087730f0e 0x1d44081810f011e 0x22a408c403f9e1e) (w 0x74c49a80f901f6 0xfc791814303ca 0xb6767802d021e 0xfe03280790275))) (q (q (w 0xa4c2ad87471776 0x214c478868d10fe 0x8644f688770cea 0x3640b9874d0206) (w 0x3c3c791802d0376 0x10b403e40d9811e 0xb4c3a38ad50006 0x248c48180bf0196)) (q (w 0x8647918e9b0206 0x36463889e10206 0x23c7878f230a0e 0x1d4439d873f0206) (w 0x90c14a82788007 0xe0018ece80fb 0x4e206cc04111ed 0x17e406c87d300ae)))) (q (q (q (w 0xe087802d0006 0x5cc3f28e210e6d 0x15a408a85d2805b 0x2e43a1405792ce) (w 0x15a41c681bb0ba6 0x3b3c283810312ce 0x1f9205ccf0f1e46 0x19403c8d2f00ae)) (q (w 0x3c8c28381030172 0x22da05cc5f91e1e 0xe047a483dd041a 0x2bc40dd817308fa) (w 0x259c2b486a9115a 0x3c8c767816b0206 0xb208ccf0f0116 0x46403c80690d52))) (q (q (w 0x22c081810f0172 0x141c787816b0bf2 0x15a016c0030e76 0xb40878ecf01b2) (w 0xe28380031e1e 0x1d52016c0c1009d 0xc74149829b0aba 0x32c34687470e86)) (q (w 0x7dc491810f10a6 0x40c0be8ecf13da 0x3c8c01f8f0f1e46 0x1d3439d81031e1e) (w 0x354210403f8006 0x23a027cf0f1d9e 0xc02781031e52 0xfe39f803f041a))))) (q (q (q (q (w 0x30c44bd855101f1 0x3c8c0e984ad01aa 0x3c3c01f80031d9e 0xfe16f84608007) (w 0x141c791810d18e1 0x22b409380d0809f 0x364202bc9670ad2 0x86405d807d005a)) (q (w 0x11046578d6f1b2a 0x7da016c07900e6 0x384a034c17d0722 0x7dc46d8cad0b46) (w 0x13c081874d02fa 0x3b3c7918057021e 0x195436e80cb0a0e 0x38452d86570ce6))) (q (q (w 0x19cc346802d0006 0x195432b86511176 0x13c070810314b6 0x3b3c7918057021e) (w 0x1d32016c5070006 0x4cc32b867300d2 0x15c01687470056 0x141c0818f23021e)) (q (w 0x1cec767800301c2 0x11d2001cf0f0e7e 0x2d2015c471136a 0x1a3429288530e2e) (w 0xb610c887f10be 0x2da027cf1f008d 0xea202bc8d90b36 0x8346e28deb02ee)))) (q (q (q (w 0x1944339868d034e 0x2fc09a80698cae 0x15a4036810300ae 0x248404b831880af) (w 0x1d1c0348bba80e7 0x15a4036810300ae 0x1cec0018f23011e 0x16e442640579e1e)) (q (w 0x1a62b48cf50f1a 0x380c03480d50745 0x32bc1b987e314e6 0x43c081805700f2) (w 0x15a4036873b0006 0x4545a040579e1e 0x173448c8d5f0672 0xec60380c701c6))) (q (q (w 0x21c6758aa90a5e 0x40c036856900ae 0xee0018f0f021e 0x1d4401683e50435) (w 0xec3a289570206 0x11ec7a6402d8006 0x90c40f85e50bc6 0x32a4490887f0b42)) (q (w 0x1a3432a88470196 0x353a02bcbbb0ca2 0xeac26a88070abe 0x365441f82d303aa) (w 0xd0414d82950432 0x24b434680571cba 0x32c5dd86570ca2 0x142c791802d0e8e)))))) (q (q (q (q (q (w 0xec39d8003021e 0x1cec74d808f0206 0xeac10d402d8206 0x8646ca883f03aa) (w 0x4d4328868d0ea2 0x2d5c3a280b7017e 0x1cec2858f23032e 0xc2ed81030076)) (q (w 0x3ca40814069805a 0x14d4140874a80fb 0x1d143a883390302 0xa4c16981d50fea) (w 0x1f418e831b107e 0x3c8c496868d099a 0x32c5dd86570ca2 0x3c3c28580690e8e))) (q (q (w 0x176c081803b0e76 0x43c3a18003005a 0xb474d8102805b 0x4fc350402d8e76) (w 0x40c054803900de 0x1940278f228077 0x45c4768cd680d3 0xa7403d8a110836)) (q (w 0x1c6d58081004a 0x3c8c023804f099a 0x3c3c01d80af0206 0x3c8a012c02d0006) (w 0xc787839d02e2 0x15a01dc025005a 0x23c012850b12ae 0xc01d87470e76)))) (q (q (q (w 0x3c3c08180690206 0x3c8a001c02d0006 0x3c3c0168003002a 0x3e2001cecf0e7e) (w 0x3c476140158a9e 0x960078d2f12c6 0x31a45ca81ad0201 0xe07f8002805b)) (q (w 0x57a01dc0d50775 0x43c0b740478732 0xc47b80030286 0xe791808f062a) (w 0xa027c55301f1 0x2e1439c4003820a 0x1d3202bc7570ea2 0xfa034c73f0416))) (q (q (w 0xe540cf403f867e 0x16b451480f880df 0x39c0a6839b025e 0x26a03dc1870016) (w 0x24bc1ad849106f6 0x31cc06a812502b6 0x54310407d8b82 0x244055807d01f6)) (q (w 0xd4081800b01d6 0x170418b807b112a 0x11405140158006 0xe0c0d989b300ba) (w 0x44474582ab06b6 0x2405681530a52 0x1ec44a8035002a 0x2600185c1062e))))) (q (q (q (q (w 0x11fc3ce80770f45 0x3ac02c8065142a 0x15342a780f9047e 0x3a2c31081210526) (w 0x17040b480fb0316 0x389c18b8103010a 0x225401a88f70e86 0x3a2a004c0090006)) (q (w 0x2484457829305a6 0x2142e083730e3e 0x56001810311ee 0x21fc07a82931d15) (w 0x1a3405687510a52 0x4c4005865101da 0x170400480e107e6 0x1d0c00a8103010a))) (q (q (w 0x225401a8e2711ee 0x16b407c40098006 0x18842a6854f095e 0xdd47b740458b82) (w 0x56c497806306b6 0x11406a812501f6 0xc4f687670066 0x285439f4005800a)) (q (w 0x3a2c149874500f2 0x389c08180850b82 0xc294823f11ee 0x225401a85290222) (w 0x32450340338006 0x2b400280e10942 0x240038033083a 0x1d1c7138743002a)))) (q (q (q (w 0x21444a8317006a 0x16001810311ee 0x54c2a78d0b01f1 0x56c1558621019e) (w 0x170433283830cb2 0x2e0c5eb4009862e 0x225401a8009000a 0x26fa002c00301fe)) (q (w 0x2400280159796 0x170407f8895006a 0x25402740058006 0x53406b8aa3030a) (w 0xc21585d7105a 0x140c1a5810a8067 0xcb201ac0030206 0x211c4968045823e))) (q (q (w 0x86443f86910d26 0x15bc19c80350e86 0x18942dc85c70abe 0x1d446e681030c46) (w 0x61406b40358006 0x20e2024c5030092 0x13e10c8227023e 0x187c2dc883b1095)) (q (w 0xb4c3aa804f0abe 0x24b40108035009f 0x1243a1887f0d26 0x146e680030ea2) (w 0x14019810311ee 0x1d1431a802a8067 0x10ac50487b7026e 0x40c10c80030936))))))) (q (q (q (q (q (q (w 0x16e42af80448057 0x86402786230c4a 0x1a4c4968691108e 0x23dc6e6874310fe) (w 0x22cc01580210206 0x1d0c43f868d0d2a 0x152408180330052 0x23dc0028dcd0c1e)) (q (w 0x632015c0030ea2 0x8643a2873b00f2 0x146e681030e86 0xac070875111ee) (w 0x1d469581348057 0xcec22f86c70cb6 0x1cec380810b02ea 0x1d1c00181030a06))) (q (q (w 0x1e8c7ba83688067 0x1d1406987850882 0x23dc6e687430e96 0x38ac2f387e2806b) (w 0x1b1c35f865b0e0a 0x574292833b08be 0x5940b981891222 0x140c39d803302ae)) (q (w 0x1d1c7138d1b006a 0x373400181030056 0x21f2015c8f7000a 0x398459d85590816) (w 0x5cc2e385a7022a 0x2bdc0c988730c4a 0x15a403380710042 0xa402440218006)))) (q (q (q (w 0x8600180210053 0x1e4328868d00e5 0x1d0c39d87451c56 0x23dc01580211c4e) (w 0x860028dcd0206 0xdc0a482c502a1 0x82015c0030a06 0x3ddc490403380a2)) (q (w 0x1d1439f807911ba 0x3a6c49040358e76 0xd43a140458432 0x1aac0b040359b9a) (w 0xc79e872d0306 0x136c75081728093 0x249c6098cf312a6 0xa8408e861502b6))) (q (q (w 0x389c02480350ad2 0x40c010802b0066 0x1607f80050006 0x863a88e270089) (w 0x9844968053040d 0x22bc32b81bb03aa 0xc03c8e2b107e 0x1d4408182190a16)) (q (w 0x40c3a180210e8a 0xc0148e270e76 0x3c64074402b91ee 0x140c08185db0056) (w 0x1d0a015c0030052 0x1ed2010c8f70042 0x27419a81730a66 0xce281816b0c06))))) (q (q (q (q (w 0xcc20e8e9b03d5 0xac6e68d1b0042 0x1cec002810311ee 0xc0148e270e8e) (w 0xefc29a8b508043 0x40c1978011025a 0x4600180370a06 0x86440f81e30f45)) (q (w 0x1e471589210caa 0x21fa015c0030206 0x1f7c3cb87e3031e 0x1cec08187430056) (w 0x5e4102402b8006 0x3cc26381990c02 0x140c0a18f3d0e5a 0x1a2a019c003006e))) (q (q (w 0x1ed419c8533034a 0xac0b5866d0086 0xdc0088dcd0066 0x140c0148e270042) (w 0x1d2a008c0030206 0xc3b8842b02aa 0x1d143a8810300f2 0x8647b80050e76)) (q (w 0xa639f89e111b9 0x20b423880f30341 0x1d2c3ab87711262 0x40c01480bf0006) (w 0xce2014c73b0e8a 0x193461b81bb1b72 0x1d343b8817d0856 0x1cfc14980030206)))) (q (q (q (w 0xae08180791c46 0x20b40a7810d1b71 0xac05f87710856 0x1d140ce873b0006) (w 0xc01080291c46 0x14008874311ee 0x40c01f874c800b 0x8636e86c11176)) (q (w 0x40c71586550e7e 0x389c3a2873b0053 0x4447b80050e8e 0x1cfc0108476800b) (w 0xdb40818e2b0caa 0x1cec00280110e8a 0x1b14101845e8043 0x5f419f827d0d0a))) (q (q (w 0x389c2458dcd0e9a 0x3cf439f872d0e8a 0x840a1807f027a 0x3fc0818011000a) (w 0x33543528dcc800b 0x65411f859f04f6 0xc006816d0cfa 0x1d4403b874a8023)) (q (w 0x8608180030142 0x15411f81a30e7d 0x1e40108dcd001a 0xae3a280030206) (w 0xce548887f0f45 0x26ca01ac5c10189 0x2dc40d78e5505a6 0xa4c15583190066)))))) (q (q (q (q (q (w 0x1d1c0018103006a 0x8fc45d868d036a 0x40b686550ca2 0x1d143a381031c56) (w 0x23dc002802b1c4e 0x1474f402b8e86 0x2394008402b8056 0x19f2008c1031c56)) (q (w 0x4405f84990856 0x1401585050c62 0x23dc3a180210006 0x1474f87450e7e) (w 0x389c01487468023 0x23dc01580110e8a 0x8602880118e76 0x181c2388b7f137d))) (q (q (w 0xa4c71184c50cca 0x1e40018a150cfa 0x1cfc0818001047e 0x143a187451d3e) (w 0x8471387470022 0x122c0248e9e8043 0x840a18f3d0e5a 0x3fc39d8011000a)) (q (w 0x2d3c4df8658800b 0x4600185c106fe 0x1ffc40388391201 0xc081879d10de) (w 0x170400a80088043 0x41400240158006 0x118c5e98cfa800b 0x74217811b1052)))) (q (q (q (w 0x98c08180ff0252 0x265a014c0030186 0xa4294811105ca 0x182014c00301fe) (w 0x3c5a015c5e51aaa 0xce430f8893068a 0x7408a8db309c2 0xac2dc85b318e6)) (q (w 0xc0d582630eaa 0x189403280128067 0x6ec2a7855303ea 0x40c01980fb01f2) (w 0x1d52009c00304c6 0xc2d885b90056 0x6407e873a8057 0xcc00980e101ee))) (q (q (w 0xc3a881ab0056 0x1dba009c0290206 0x9a466a80d71052 0x3fc2d485ad0c46) (w 0x9a015c0030246 0x157c00c8225091a 0x18c4023855701d6 0x4c08881070056)) (q (w 0x211c34688530ca2 0x24b409486910042 0x3fc0148f5b0d26 0x40c00187510432) (w 0x3fc0148dcd0e86 0x1e12009c051000a 0x19414981eb10fe 0xde434b83d91002))))) (q (q (q (q (w 0x124436380dd06ea 0x2b4223845d000e 0x389c3a38103083a 0x1e238800301fe) (w 0x44429e89b30045 0xf436180070a52 0x3fc44a83170012 0x4c3a180050006)) (q (w 0x2cc40bf810a800f 0x1a2c0b28e2f068e 0x3fc08185030fd2 0x20f43f940098006) (w 0x9f4258849d02fa 0x117439f84eb083a 0x1a5446a86bf1166 0x1d2c7b387470d1a))) (q (q (w 0x85a00ccd1b1c4e 0x594075817306aa 0x140c0048157008e 0x373400c40098006) (w 0x3fc0818743000e 0x1e00980050012 0x21fc34688d500d1 0x1d446e687431c4e)) (q (w 0x4c00380150033 0x1400480ff0206 0x14f408a8db4800f 0x4e00185690396) (w 0x228410e801d18f9 0x6aa00ac5690a8a 0x25641a1801d8222 0xc009801507fa)))) (q (q (q (w 0x1343c340138012 0x562b487730efe 0x1d5438c84051589 0x346c3a180151b3e) (w 0x373471387470ad2 0x352426d8166802b 0x10046ef89910a8a 0x4c057811d002a)) (q (w 0x40c00480070ad2 0x712003c00501fe 0x2600180390336 0xf640ac86bb0015) (w 0xf742588ab90226 0x1a5445984ef09d6 0x2c143a1887f0e96 0x11c41a881030ea2))) (q (q (w 0x1407f8dcd002e 0x24c33e40138006 0x1c00280090026 0x4440e240098006) (w 0x14142e081ce8027 0x5600180070012 0x10ac46a8ea50931 0x19f4346823f0e7e)) (q (w 0x40c3a1887f001a 0x14400180ff1b9a 0x242828631002a 0x2600180070ea2) (w 0x1cac12980eb0019 0x3c0818d9f0112 0xc215809f017e 0xb4c015800c802b)))))))) (q (q (q (q (q (q (w 0xb400a8787041e 0x3fc39f805b0206 0xc215809f017e 0x256400e89b2801b) (w 0x3455b40158006 0x37340038b050e86 0x5c00a80ff00b6 0x3aea006c0050012)) (q (w 0x3abc1d080e50132 0xf640068325036e 0xd4400a88c70226 0x140038103002e) (w 0x118c16b400d8012 0x163420989070d4a 0xc31889590786 0xadc57c80ea802b))) (q (q (w 0xa34007842b0282 0x18c40c28959002a 0xc004800d0a0a 0x2bb2004c007000a) (w 0xe0c64b8b8319b2 0x3fc01a82ab0352 0x36001803b000a 0x79c4df801303a1)) (q (w 0x243a385db001a 0x642006c0070006 0xf6425884c910fe 0x19425588b30d1a) (w 0xd54070868511aa 0x16b4077827b142a 0xc000823f01d6 0x21a2009c00f0206)))) (q (q (q (w 0x146c43583d90a72 0x4c0758355190a 0x19f40018001001e 0x1d1c3a1873f0e76) (w 0x346e680071c4e 0x3600280ff0012 0x11c40408a630255 0xaac0d98383005e)) (q (w 0x131438a823d01be 0x232c0358349139e 0x2b400780cd01d6 0x17043d289070246) (w 0x389c3a381030076 0x34003850501b6 0x24001800501fe 0x24081800d0032))) (q (q (w 0x2b54438400d81fe 0x194070833b05a6 0x4d4098845f0632 0x235447886c50d1a) (w 0x1cfa009c4710d0a 0xa4c07f8013014a 0x1d1c3a185c11b62 0x14a2009c003000a)) (q (w 0xa9c22388670222 0x1cec0098c010922 0x389c2c680110a5e 0xc1e180ff0012) (w 0x2472009c005001a 0xc19c87670212 0x15cc0a388ca802b 0x7c33e88ed002a))))) (q (q (q (q (w 0x4c00680070926 0x5600280ff0012 0x24ac43881b10165 0x16ca00bc335068e) (w 0x30d422386230222 0xf9c0c98017092a 0x544a38ddf064a 0x1c00181030026)) (q (w 0x4e00680050012 0xd4155895917b1 0x1634008814b0dea 0xc00283c301fe) (w 0x4c282800d0012 0x6c4c24011800e 0x5b40b980eb0a7e 0x56001806d0002))) (q (q (w 0x2b146c2816d131d 0x367c00a87a70e42 0x1cec00780ff0206 0x5244ac89a30e86) (w 0x14140068e270e8e 0x3fc6e68013000e 0x124c68d8003000a 0xb6a00ac0110012)) (q (w 0x8fc01884bd0dae 0x39f41288e7902f6 0x1cfc08180030002 0x346c00a87430e76) (w 0x4c0038e270e8e 0x607f80110012 0x3cc22c80bd0315 0x2640b3804b01f6)))) (q (q (q (w 0x3dac0ac836f07b2 0x13145cb84950326 0x14140048c190292 0x44a384cb1bbe) (w 0x4c0028003000e 0x1c33e800d0022 0x23dc02080488003 0x140c0fd40018002)) (q (w 0x1400080031d3e 0x3a7a003c0010ee2 0x400181030162 0x2932003c005000e) (w 0x38441940098856 0x40c0b18b8700ae 0xe540a2800b1b56 0x20a006c00f0006))) (q (q (w 0x3a141ff80650e3e 0x2c6d58103001a 0x3c0018395028a 0x1d0c39f800d800a) (w 0x51400580091c4e 0xc07f8395001e 0x1cec00280070002 0xf5441488fc8023)) (q (w 0x2d5c1a986bb0712 0x6140a08cd501d6 0x3c00180ff0856 0x40088e9e8027) (w 0x194c0a2808c8023 0x56001800f072a 0x14141978013014d 0x140018011002a)))))) (q (q (q (w 0x1dc2003c0070002 0x354a003c0070002 0x140c1ca8025028a 0x474f800f0006) (w 0x460008771000a 0xe5403780090015 0x1dc40028003001e 0x17c70540098002)) (q (w 0x4400080090a0a 0x2600180ff000e 0x38419d8d1b11c5 0x1d1c697896309a6) (w 0x27841b4400b872a 0x40c006800b00ca 0x1407f87471b9a 0x43b880ff0e7e))) (q (q (w 0x1c0048e270022 0x474f874301fe 0x131c10940078e76 0x3a7c6d58003001e) (w 0x100c79e80010ee2 0x1400388f70e5a 0x10f020a 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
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
  intro h12 h59 h61 h76 h95
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4136,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u95 Z1160 95),Z2045,(R u63 (R u61 Z3135 61) 63)⟩,⟨Z333,(R u95 Z1368 95),Z2250,Z3575⟩,⟨Z657,(R u127 (R u95 Z1586 95) 127),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3849⟩,⟨(R Z940 u17 17),Z1852,Z2878,Z3975⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4164,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1199,(R Z2089 u33 33),(R (R Z3225 u125 125) u128 128)⟩,⟨Z404,Z1412,Z2309,Z3639⟩,⟨Z712,(R u95 Z1635 95),(R (R Z2645 u119 119) u123 123),Z3901⟩,⟨(R u18 Z981 18),(R Z1903 u97 97),(R u61 Z2919 61),Z4045⟩⟩,⟨⟨(R u1 Z207 1),Z1236,(R u34 Z2131 34),Z3352⟩,⟨Z524,(R u95 Z1475 95),Z2356,Z3719⟩,⟨(R Z772 u111 111),(R Z1769 u33 33),Z2693,(R (R Z3924 u12 12) u76 76)⟩,⟨Z1038,(R u98 Z1950 98),Z2992,Z4067⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1299 18),(R (R Z2196 u47 47) u59 59),Z3493⟩,⟨Z618,Z1513,Z2377,Z3791⟩,⟨Z818,(R u34 Z1800 34),Z2755,Z3949⟩,⟨(R u82 Z1109 82),Z2014,(R (R Z3092 u59 59) u64 64),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4140,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u95 Z1172 95),Z2052,(R u63 (R u61 Z3139 61) 63)⟩,⟨Z342,(R u95 Z1378 95),Z2257,Z3602⟩,⟨Z664,(R u127 (R u95 Z1594 95) 127),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3861⟩,⟨Z953,Z1880,(R (R Z2884 u55 55) u64 64),Z3980⟩⟩,⟨⟨(R u65 Z128 65),Z1217,Z2100,Z3317⟩,⟨(R u1 Z420 1),Z1438,(R Z2324 u111 111),Z3649⟩,⟨Z724,Z1644,Z2655,Z3908⟩,⟨(R u82 Z998 82),(R u34 Z1918 34),Z2947,Z4049⟩⟩,⟨⟨(R u65 Z226 65),(R Z1260 u17 17),(R u98 Z2148 98),Z3397⟩,⟨Z530,Z1481,Z2361,Z3745⟩,⟨Z781,Z1779,Z2700,(R (R Z3930 u12 12) u76 76)⟩,⟨Z1059,(R (R Z1983 u47 47) u55 55),Z2998,Z4073⟩⟩,⟨⟨Z308,(R u82 Z1316 82),(R (R Z2217 u111 111) u123 123),Z3500⟩,⟨Z628,Z1530,(R (R Z2456 u47 47) u64 64),Z3799⟩,⟨(R Z826 u76 76),(R u34 Z1813 34),Z2781,Z3956⟩,⟨(R u82 Z1119 82),Z2021,(R Z3097 u64 64),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4156,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1186,Z2056,(R u61 Z3183 61)⟩,⟨Z352,(R Z1391 u123 123),(R Z2271 u76 76),Z3616⟩,⟨Z671,(R u127 (R u95 Z1599 95) 127),(R (R Z2616 u55 55) u59 59),Z3872⟩,⟨(R Z964 u81 81),Z1887,(R (R Z2906 u119 119) u128 128),Z4030⟩⟩,⟨⟨(R (R Z165 u2 2) u12 12),Z1226,Z2109,Z3324⟩,⟨(R u65 Z443 65),Z1447,Z2329,Z3683⟩,⟨(R (R Z747 u31 31) u47 47),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2679,Z3914⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),(R (R Z2960 u123 123) u125 125),Z4055⟩⟩,⟨⟨(R u65 Z233 65),Z1274,(R u98 Z2157 98),Z3460⟩,⟨Z556,(R Z1498 u125 125),Z2365,Z3761⟩,⟨Z791,Z1789,Z2736,(R (R Z3936 u12 12) u76 76)⟩,⟨(R Z1072 u81 81),Z1997,Z3010,Z4077⟩⟩,⟨⟨Z316,(R u82 Z1329 82),Z2223,Z3539⟩,⟨Z643,Z1539,Z2476,Z3828⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),Z2788,Z3963⟩,⟨Z1135,Z2031,(R (R Z3119 u123 123) u128 128),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4160,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1191,Z2060,Z3221⟩,⟨Z387,Z1399,(R Z2275 u76 76),Z3620⟩,⟨Z695,(R (R Z1629 u31 31) u64 64),Z2636,(R (R Z3895 u12 12) u76 76)⟩,⟨Z970,Z1894,(R Z2911 u128 128),Z4039⟩⟩,⟨⟨(R u1 Z199 1),Z1230,(R Z2116 u97 97),Z3333⟩,⟨(R u65 Z450 65),(R u61 Z1465 61),Z2343,Z3690⟩,⟨Z755,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2683,(R (R Z3918 u12 12) u76 76)⟩,⟨Z1021,(R u98 Z1943 98),Z2965,Z4061⟩⟩,⟨⟨Z244,(R Z1285 u81 81),Z2170,Z3465⟩,⟨(R Z560 u76 76),Z1503,Z2370,Z3774⟩,⟨Z805,(R Z1794 u97 97),(R (R Z2750 u119 119) u125 125),Z3940⟩,⟨(R u18 Z1087 18),(R (R Z2009 u111 111) u119 119),(R Z3017 u114 114),Z4105⟩⟩,⟨⟨Z320,(R (R Z1363 u31 31) u59 59),Z2229,Z3553⟩,⟨Z651,Z1546,(R (R Z2484 u111 111) u128 128),Z3832⟩,⟨Z924,(R u98 Z1839 98),(R Z2802 u114 114),Z3969⟩,⟨(R (R Z1155 u31 31) u55 55),Z2041,(R u63 (R u61 Z3125 61) 63),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4137,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u95 Z1166 95),Z2046,(R u63 (R u61 Z3136 61) 63)⟩,⟨Z335,Z1369,Z2252,Z3577⟩,⟨Z659,(R u127 (R u95 Z1588 95) 127),Z2525,Z3854⟩,⟨(R Z941 u17 17),Z1866,(R (R Z2880 u55 55) u64 64),Z3976⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4165,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1200,Z2091,(R (R Z3226 u125 125) u128 128)⟩,⟨Z405,Z1424,Z2311,Z3641⟩,⟨Z719,(R u95 Z1637 95),(R (R Z2646 u119 119) u123 123),Z3902⟩,⟨(R u18 Z983 18),Z1905,(R u61 Z2930 61),Z4046⟩⟩,⟨⟨(R u1 Z211 1),Z1239,(R u34 Z2132 34),Z3353⟩,⟨Z525,(R u95 Z1476 95),Z2357,Z3721⟩,⟨Z777,(R Z1770 u33 33),(R Z2696 u114 114),(R (R Z3925 u12 12) u76 76)⟩,⟨Z1039,Z1958,Z2994,Z4068⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1302 18),Z2198,Z3495⟩,⟨Z620,Z1514,Z2380,Z3792⟩,⟨Z819,(R u34 Z1802 34),Z2756,Z3951⟩,⟨(R u82 Z1113 82),Z2016,(R (R Z3093 u59 59) u64 64),Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4153,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1178 u119 119),Z2053,(R u63 (R u61 Z3140 61) 63)⟩,⟨Z344,(R u95 Z1379 95),Z2261,Z3613⟩,⟨Z665,(R u127 (R u95 Z1595 95) 127),Z2594,Z3864⟩,⟨Z961,Z1881,Z2897,Z4019⟩⟩,⟨⟨(R u65 Z129 65),Z1218,Z2102,Z3318⟩,⟨(R u1 Z421 1),(R Z1441 u76 76),(R (R Z2325 u111 111) u125 125),Z3651⟩,⟨Z726,Z1646,(R Z2670 u50 50),Z3909⟩,⟨(R u82 Z999 82),(R u34 Z1922 34),Z2948,Z4050⟩⟩,⟨⟨(R u65 Z227 65),Z1265,(R u98 Z2151 98),Z3399⟩,⟨Z531,(R u95 Z1484 95),Z2362,Z3756⟩,⟨Z785,Z1780,(R u61 Z2709 61),(R (R Z3931 u12 12) u76 76)⟩,⟨Z1065,(R (R Z1984 u47 47) u55 55),Z3001,Z4074⟩⟩,⟨⟨Z309,(R u82 Z1319 82),(R (R Z2219 u111 111) u123 123),Z3517⟩,⟨Z630,Z1533,(R (R Z2458 u47 47) u64 64),Z3800⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1814 34),Z2782,Z3957⟩,⟨(R u82 Z1120 82),Z2025,Z3111,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4157,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1187,Z2057,(R u61 Z3187 61)⟩,⟨Z353,Z1394,(R Z2272 u76 76),Z3617⟩,⟨Z680,(R u95 Z1600 95),(R (R Z2619 u55 55) u59 59),Z3874⟩,⟨(R Z965 u81 81),Z1888,(R (R Z2907 u119 119) u128 128),Z4034⟩⟩,⟨⟨Z174,Z1227,(R Z2112 u97 97),Z3325⟩,⟨(R u65 Z446 65),(R u61 Z1454 61),Z2332,Z3684⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1735 98),Z2680,Z3915⟩,⟨(R u82 Z1010 82),(R u98 Z1937 98),(R (R Z2961 u123 123) u125 125),Z4056⟩⟩,⟨⟨(R u65 Z237 65),Z1277,(R u98 Z2158 98),Z3462⟩,⟨Z557,Z1500,Z2367,Z3762⟩,⟨Z792,Z1790,Z2745,(R (R Z3937 u12 12) u76 76)⟩,⟨Z1076,(R (R Z2005 u111 111) u119 119),(R Z3013 u114 114),Z4078⟩⟩,⟨⟨Z317,(R u82 Z1332 82),Z2224,Z3540⟩,⟨Z646,Z1541,Z2479,Z3829⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1829 98),Z2793,Z3964⟩,⟨(R (R Z1151 u31 31) u55 55),Z2034,(R (R Z3120 u123 123) u128 128),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4161,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1192,Z2063,Z3222⟩,⟨Z400,Z1401,Z2276,Z3632⟩,⟨Z700,(R (R Z1630 u31 31) u64 64),(R (R Z2641 u119 119) u123 123),Z3896⟩,⟨(R u18 Z971 18),Z1898,Z2912,Z4040⟩⟩,⟨⟨(R u1 Z200 1),Z1232,(R u34 Z2122 34),Z3335⟩,⟨(R u65 Z452 65),(R u61 Z1466 61),Z2344,Z3697⟩,⟨(R u95 Z756 95),Z1746,Z2690,(R (R Z3919 u12 12) u76 76)⟩,⟨Z1023,(R u98 Z1944 98),Z2966,Z4062⟩⟩,⟨⟨(R Z272 u2 2),(R u18 Z1290 18),(R (R Z2191 u47 47) u59 59),Z3467⟩,⟨(R Z561 u76 76),Z1504,Z2371,Z3784⟩,⟨Z807,(R Z1795 u97 97),(R Z2751 u125 125),Z3944⟩,⟨(R u18 Z1088 18),(R (R Z2010 u111 111) u119 119),Z3071,Z4108⟩⟩,⟨⟨Z328,(R (R Z1364 u31 31) u59 59),Z2231,Z3559⟩,⟨Z652,Z1547,(R (R Z2485 u111 111) u128 128),Z3842⟩,⟨Z934,(R u98 Z1840 98),(R Z2804 u114 114),Z3970⟩,⟨Z1156,Z2042,(R u63 (R u61 Z3126 61) 63),Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4138,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1167,Z2047,(R u63 (R u61 Z3137 61) 63)⟩,⟨Z336,Z1370,Z2254,Z3578⟩,⟨Z660,(R u127 (R u95 Z1589 95) 127),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3858⟩,⟨Z950,Z1867,(R (R Z2881 u55 55) u64 64),Z3977⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4166,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1202,Z2093,(R (R Z3227 u125 125) u128 128)⟩,⟨Z406,Z1429,Z2320,Z3642⟩,⟨Z721,(R u95 Z1638 95),Z2647,Z3903⟩,⟨(R u18 Z985 18),(R u34 Z1911 34),Z2932,Z4047⟩⟩,⟨⟨(R u65 Z221 65),Z1247,(R u34 Z2134 34),Z3375⟩,⟨Z528,Z1478,Z2358,Z3722⟩,⟨Z779,Z1777,(R Z2697 u114 114),(R (R Z3928 u12 12) u76 76)⟩,⟨(R Z1048 u17 17),(R (R Z1979 u47 47) u55 55),Z2995,Z4069⟩⟩,⟨⟨Z300,(R u18 Z1303 18),Z2200,Z3496⟩,⟨Z621,Z1516,Z2381,Z3793⟩,⟨Z823,(R u34 Z1810 34),Z2757,Z3952⟩,⟨(R u82 Z1114 82),Z2019,(R (R Z3094 u59 59) u64 64),Z4113⟩⟩⟩,⟨⟨⟨⟨Z88,Z4154,Z88,Z88⟩,Z1182,Z2054,(R u61 Z3149 61)⟩,⟨Z345,Z1381,Z2266,Z3614⟩,⟨Z666,(R u127 (R u95 Z1597 95) 127),Z2604,Z3866⟩,⟨Z962,Z1882,Z2898,Z4022⟩⟩,⟨⟨(R u65 Z130 65),Z1223,Z2103,Z3319⟩,⟨(R u1 Z423 1),(R Z1443 u76 76),(R (R Z2326 u111 111) u125 125),Z3670⟩,⟨Z735,(R u34 Z1720 34),(R Z2671 u50 50),Z3912⟩,⟨(R u82 Z1000 82),(R u34 Z1923 34),Z2958,Z4053⟩⟩,⟨⟨(R u65 Z231 65),Z1268,(R u98 Z2152 98),Z3445⟩,⟨Z551,(R u95 Z1485 95),Z2363,Z3758⟩,⟨Z786,Z1781,Z2732,(R (R Z3934 u12 12) u76 76)⟩,⟨Z1069,Z1985,Z3003,Z4075⟩⟩,⟨⟨Z310,(R u82 Z1323 82),(R (R Z2221 u111 111) u123 123),Z3519⟩,⟨Z632,Z1535,(R (R Z2459 u47 47) u64 64),Z3813⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),Z2783,Z3959⟩,⟨Z1126,Z2028,Z3112,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4158,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1189,Z2058,(R Z3203 u64 64)⟩,⟨Z377,Z1395,(R Z2273 u76 76),Z3618⟩,⟨Z691,Z1606,(R (R Z2620 u55 55) u59 59),Z3875⟩,⟨(R Z966 u81 81),Z1892,(R (R Z2909 u119 119) u128 128),Z4035⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1228,(R Z2114 u97 97),Z3327⟩,⟨(R u65 Z447 65),(R u61 Z1456 61),Z2341,Z3686⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1736 98),Z2681,Z3916⟩,⟨(R u82 Z1011 82),(R u98 Z1938 98),(R Z2963 u125 125),Z4059⟩⟩,⟨⟨(R u65 Z238 65),Z1280,(R u98 Z2160 98),Z3463⟩,⟨Z558,Z1501,Z2368,Z3763⟩,⟨Z793,Z1791,(R (R Z2747 u119 119) u125 125),(R (R Z3938 u12 12) u76 76)⟩,⟨(R u18 Z1081 18),(R Z2006 u111 111),(R Z3015 u114 114),Z4103⟩⟩,⟨⟨Z318,(R u82 Z1334 82),Z2226,Z3542⟩,⟨Z648,Z1542,(R (R Z2482 u111 111) u128 128),Z3830⟩,⟨Z917,(R u98 Z1836 98),Z2794,Z3965⟩,⟨(R (R Z1153 u31 31) u55 55),Z2039,(R (R Z3122 u123 123) u128 128),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4162,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1196,Z2064,Z3223⟩,⟨Z402,Z1403,(R u61 Z2282 61),Z3633⟩,⟨Z701,(R (R Z1631 u31 31) u64 64),(R (R Z2642 u119 119) u123 123),Z3897⟩,⟨(R u18 Z972 18),(R Z1900 u97 97),(R u61 Z2917 61),Z4041⟩⟩,⟨⟨(R u1 Z205 1),Z1233,(R u34 Z2125 34),Z3337⟩,⟨(R (R Z509 u66 66) u76 76),(R u61 Z1467 61),Z2345,Z3706⟩,⟨(R u95 Z758 95),Z1751,Z2691,(R (R Z3922 u12 12) u76 76)⟩,⟨Z1025,(R u98 Z1948 98),Z2981,Z4063⟩⟩,⟨⟨Z275,(R u18 Z1293 18),(R (R Z2193 u47 47) u59 59),Z3488⟩,⟨(R Z562 u76 76),Z1510,Z2374,Z3787⟩,⟨Z812,(R Z1796 u97 97),(R (R Z2752 u119 119) u125 125),Z3945⟩,⟨(R u82 Z1103 82),Z2011,Z3085,Z4109⟩⟩,⟨⟨Z330,(R (R Z1366 u31 31) u59 59),Z2235,Z3560⟩,⟨Z653,Z1548,(R (R Z2486 u111 111) u128 128),Z3847⟩,⟨Z935,(R u98 Z1841 98),(R Z2805 u114 114),Z3971⟩,⟨(R u95 Z1157 95),Z2043,(R u63 (R u61 Z3127 61) 63),Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4139,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u95 Z1169 95),Z2051,(R u63 (R u61 Z3138 61) 63)⟩,⟨Z341,(R u95 Z1372 95),Z2255,Z3579⟩,⟨Z663,(R u127 (R u95 Z1592 95) 127),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3860⟩,⟨Z952,(R Z1877 u33 33),(R (R Z2883 u55 55) u64 64),Z3979⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4167,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1212,Z2096,(R Z3228 u125 125)⟩,⟨(R u1 Z417 1),Z1433,(R (R Z2323 u111 111) u125 125),Z3644⟩,⟨Z722,(R u95 Z1640 95),Z2652,Z3906⟩,⟨(R u82 Z997 82),(R u34 Z1916 34),Z2946,Z4048⟩⟩,⟨⟨(R u65 Z225 65),Z1251,(R u98 Z2145 98),Z3380⟩,⟨Z529,Z1479,Z2359,Z3724⟩,⟨Z780,Z1778,(R Z2699 u114 114),(R (R Z3929 u12 12) u76 76)⟩,⟨Z1058,(R (R Z1982 u47 47) u55 55),Z2997,Z4070⟩⟩,⟨⟨Z302,(R u18 Z1306 18),Z2211,Z3498⟩,⟨Z622,Z1525,Z2435,Z3794⟩,⟨(R Z824 u76 76),(R u34 Z1811 34),(R Z2778 u50 50),Z3955⟩,⟨(R u82 Z1115 82),Z2020,(R (R Z3096 u59 59) u64 64),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4155,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1184,Z2055,Z3177⟩,⟨Z347,(R u95 Z1384 95),Z2270,Z3615⟩,⟨Z670,(R u127 (R u95 Z1598 95) 127),(R (R Z2615 u55 55) u59 59),Z3868⟩,⟨Z963,Z1886,Z2901,Z4025⟩⟩,⟨⟨Z139,Z1224,Z2106,Z3321⟩,⟨(R u1 Z426 1),(R Z1445 u76 76),(R (R Z2328 u111 111) u125 125),Z3680⟩,⟨(R Z746 u47 47),(R u34 Z1723 34),Z2678,Z3913⟩,⟨(R u82 Z1007 82),(R u98 Z1932 98),(R (R Z2959 u123 123) u125 125),Z4054⟩⟩,⟨⟨(R u65 Z232 65),Z1271,(R u98 Z2154 98),Z3452⟩,⟨Z554,(R u95 Z1487 95),Z2364,Z3760⟩,⟨Z787,Z1782,Z2733,(R (R Z3935 u12 12) u76 76)⟩,⟨(R Z1070 u81 81),Z1991,Z3004,Z4076⟩⟩,⟨⟨Z314,(R u82 Z1325 82),(R (R Z2222 u111 111) u123 123),Z3536⟩,⟨Z634,Z1536,(R (R Z2460 u47 47) u64 64),Z3826⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),Z2787,Z3960⟩,⟨Z1129,Z2029,(R (R Z3118 u123 123) u128 128),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4159,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1190,Z2059,Z3220⟩,⟨Z378,Z1398,(R Z2274 u76 76),Z3619⟩,⟨Z694,Z1623,Z2623,Z3881⟩,⟨(R Z967 u81 81),Z1893,(R (R Z2910 u119 119) u128 128),Z4038⟩⟩,⟨⟨Z194,Z1229,(R Z2115 u97 97),Z3328⟩,⟨(R u65 Z449 65),(R u61 Z1457 61),Z2342,Z3688⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1739 98),Z2682,Z3917⟩,⟨(R u82 Z1012 82),(R u98 Z1942 98),(R (R Z2964 u123 123) u125 125),Z4060⟩⟩,⟨⟨(R u65 Z239 65),(R Z1282 u81 81),(R u98 Z2163 98),Z3464⟩,⟨(R Z559 u76 76),Z1502,Z2369,Z3764⟩,⟨Z797,Z1792,(R (R Z2748 u119 119) u125 125),(R (R Z3939 u12 12) u76 76)⟩,⟨(R u18 Z1083 18),(R (R Z2008 u111 111) u119 119),(R Z3016 u114 114),Z4104⟩⟩,⟨⟨Z319,Z1341,Z2228,Z3543⟩,⟨Z650,Z1545,(R Z2483 u111 111),Z3831⟩,⟨Z922,(R u98 Z1837 98),Z2795,Z3966⟩,⟨(R (R Z1154 u31 31) u55 55),Z2040,(R Z3123 u128 128),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4163,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1197,Z2068,(R (R Z3224 u125 125) u128 128)⟩,⟨Z403,Z1407,Z2307,Z3635⟩,⟨Z706,(R u95 Z1634 95),(R Z2644 u123 123),Z3900⟩,⟨(R u18 Z973 18),(R Z1901 u97 97),(R u61 Z2918 61),Z4044⟩⟩,⟨⟨(R u1 Z206 1),Z1235,(R u34 Z2128 34),Z3339⟩,⟨Z512,(R u95 Z1474 95),Z2354,Z3716⟩,⟨(R u95 Z767 95),Z1763,Z2692,(R (R Z3923 u12 12) u76 76)⟩,⟨Z1037,(R u98 Z1949 98),(R Z2990 u50 50),Z4064⟩⟩,⟨⟨Z277,(R u18 Z1297 18),(R (R Z2195 u47 47) u59 59),Z3489⟩,⟨(R Z563 u76 76),Z1512,Z2375,Z3789⟩,⟨Z813,Z1799,Z2753,Z3946⟩,⟨(R u82 Z1107 82),Z2013,Z3091,Z4110⟩⟩,⟨⟨Z331,(R (R Z1367 u31 31) u59 59),Z2240,Z3572⟩,⟨Z654,(R u127 (R u95 Z1583 95) 127),Z2488,Z3848⟩,⟨Z936,Z1850,Z2859,Z3972⟩,⟨Z1158,Z2044,(R u63 (R u61 Z3128 61) 63),Z4135⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
