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
private def s2546962 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 86871082516496) (lf 155655) (lf 155655)) (lf 12416589993) (lf 58829174317131) (lf 1062978719843958954)) (node (node (lf 25840603750407) (lf 117659958689846) (lf 25840603750407) (lf 25840603750407)) (lf 62126769446959) (lf 123709085573321) (lf 68727597867061)) (node (node (lf 118208171532435) (lf 136355146301546) (lf 118208171532435) (lf 118208171532435)) (lf 12416639127) (lf 972895731106496662) (lf 3260675)) (node (lf 10805829783) (lf 1581231) (lf 1843297) (lf 3342663))) (node (node (node (lf 10134610055) (lf 1425454) (lf 10134610055) (lf 10134610055)) (lf 129205167055019) (lf 129207314768011) (lf 132507057873069)) (node (node (lf 6420178585566483398790) (lf 131953878499386) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 7084346957107568115856) (lf 8855446076609772716176) (lf 991319)) (node (lf 32437673615371) (lf 864792845495992488) (lf 1117012018962530504) (lf 3277079)) (node (lf 123705863954577) (lf 1441187618644951072) (lf 133606435250403) (lf 3490139))) (node (node (node (lf 5033287691) (lf 102265050841116) (lf 5033287691) (lf 5033287691)) (lf 11879686315) (lf 15906513101) (lf 1657386792527921200)) (node (node (lf 7674638247921714299016) (lf 126457662455886) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1089973376486105234) (lf 1089990970954113170) (lf 66527500640313)) (node (lf 120409073868947) (lf 1548349) (lf 53332555817045) (lf 3162407)) (node (lf 12081004712) (lf 12027736550504451858438) (lf 1044962122311188646) (lf 3359083))) (node (node (node (lf 95118293049483) (lf 117658348077086) (lf 95118293049483) (lf 95118293049483)) (lf 1360112928808026126) (lf 114363102478478) (lf 7718330419)) (node (node (lf 12013723795) (lf 128657491050586) (lf 12013723795) (lf 12013723795)) (lf 16443187381) (lf 14832803989) (lf 1711436585662906428)) (node (lf 121506840682637) (lf 103916399599773) (lf 139103053766861) (lf 3473723)) (node (lf 1035923583082487942) (lf 5973352521) (lf 136905372803241) (lf 3211639)))) (node (node (node (node (lf 1204363) (lf 105562780467216) (lf 1204363) (lf 1204363)) (lf 15637749897) (lf 12175256455500821782538) (lf 1941613)) (node (node (lf 87420906365067) (lf 128655075131446) (lf 87420906365067) (lf 87420906365067)) (lf 62126769446929) (lf 123709085573265) (lf 136905641320629)) (node (node (lf 118209782145159) (lf 136355683172466) (lf 118209782145159) (lf 118209782145159)) (lf 100617327796375) (lf 53332287348821) (lf 3350935)) (node (lf 18144022470673) (lf 1532063) (lf 1585320401323032608) (lf 3359055))) (node (node (node (lf 13355901063) (lf 1687630) (lf 13355901063) (lf 13355901063)) (lf 1053944579064430763) (lf 1053962173263995018) (lf 139104396091597)) (node (node (lf 1187857) (lf 117660629778496) (lf 1187857) (lf 1187857)) (lf 1466419) (lf 133605092925651) (lf 942135)) (node (lf 50031738707979) (lf 1414163272303001642) (lf 1558296054712647706) (lf 3490077)) (node (lf 123708011454621) (lf 12953460897) (lf 1892455) (lf 3408225))) (node (node (node (lf 13624254603) (lf 119857237147676) (lf 13624254603) (lf 13624254603)) (lf 12685025453) (lf 15906480269) (lf 132507057856689)) (node (node (lf 1204243) (lf 136353267253326) (lf 1204243) (lf 1204243)) (lf 7852171315) (lf 7852466261) (lf 136905641107641)) (node (lf 8043618172539944263826) (lf 68723839311931) (lf 68725718605853) (lf 3195179)) (node (lf 30239724199943) (lf 127008023060679) (lf 66528037642343) (lf 3539307))) (node (node (node (lf 112710479126669) (lf 128653464518686) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 53331750412365) (lf 134706483716275)) (node (node (lf 14161436819) (lf 126458870415456) (lf 14161436819) (lf 14161436819)) (lf 9002857885867424759956) (lf 5973401671) (lf 139104664395965)) (node (lf 8117288054694580748428) (lf 139101174472885) (lf 123709890928797) (lf 3375425)) (node (lf 3825541159) (lf 7047028745) (lf 1117024664621220008) (lf 3449251)))) (node (node (node (node (lf 1543626759) (lf 123154966773776) (lf 1543626759) (lf 1543626759)) (lf 58827831894059) (lf 129206509478091) (lf 68726792478797)) (node (node (lf 113810124972175) (lf 138550679928886) (lf 113810124972175) (lf 113810124972175)) (lf 132503030849681) (lf 132505178579089) (lf 139104933028053)) (node (lf 963870385950048390) (lf 35737953558569) (lf 123709622509781) (lf 3383707)) (node (lf 53328528793617) (lf 864793395251757214) (lf 123709890896033) (lf 3539279))) (node (node (node (lf 92368641532038) (lf 1884262) (lf 92368641532038) (lf 92368641532038)) (lf 4094009387) (lf 7315529805) (lf 1135039063399416012)) (node (node (lf 97317584773263) (lf 128655746220096) (lf 97317584773263) (lf 97317584773263)) (lf 100617462112403) (lf 133605361377491) (lf 13798705061769037660214)) (node (lf 102815008792731) (lf 12685107379) (lf 121510733439131) (lf 3473695)) (node (lf 1008911880453079184) (lf 178126521466952) (lf 56631493189671) (lf 3539297))) (node (node (node (lf 11476885643) (lf 131951865233436) (lf 11476885643) (lf 11476885643)) (lf 15906349229) (lf 1504246261309063238) (lf 132506990739632)) (node (node (lf 5570224147) (lf 126458199326806) (lf 5570224147) (lf 5570224147)) (lf 7852236853) (lf 14564368595) (lf 136905573990584)) (node (lf 33537051025421) (lf 68723839311925) (lf 53332555702301) (lf 3457327)) (node (lf 127005338443943) (lf 127007486173319) (lf 62129453998121) (lf 3375473))) (node (node (node (lf 1171471) (lf 105564793733166) (lf 1171471) (lf 1171471)) (lf 96218744414351) (lf 62127843434513) (lf 134156727894194)) (node (node (lf 116560313417877) (lf 136354475212896) (lf 116560313417877) (lf 116560313417877)) (lf 3825655831) (lf 5839052823) (lf 139104597278908)) (node (lf 8117414157133615890572) (lf 139100905971869) (lf 139103053717661) (lf 3522881)) (node (lf 7046832169) (lf 13490512009) (lf 1630362445917470762) (lf 3391869)))) (node (node (node (node (lf 9597689991) (lf 136349106503696) (lf 9597689991) (lf 9597689991)) (lf 129204361732267) (lf 129206375243915) (lf 13429734148749316948012)) (node (node (lf 113811198697611) (lf 119859250413626) (lf 113811198697611) (lf 113811198697611)) (lf 106114751733905) (lf 132506252353681) (lf 1135041812513849524)) (node (lf 50029859676187) (lf 136902151184567) (lf 136903762043081) (lf 3326221)) (node (lf 53330676293661) (lf 11806208974138999439392) (lf 123709823778976) (lf 3539287))) (node (node (node (lf 1006739467) (lf 2031736) (lf 1006739467) (lf 1006739467)) (lf 7315267629) (lf 14832738507) (lf 1135039063399170220)) (node (node (lf 114910844559497) (lf 138551351017536) (lf 114910844559497) (lf 114910844559497)) (lf 133603213631667) (lf 1089990970954121427) (lf 8121032793)) (node (lf 102814874558603) (lf 12550824107) (lf 120960977617050) (lf 3195173)) (node (lf 160532187676712) (lf 14228750536) (lf 128108608413863) (lf 3178857))) (node (node (node (lf 9887797121271134789642) (lf 100066161770526) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 26941189349391) (lf 114912858300615) (lf 1990771)) (node (node (lf 10403094675) (lf 136353804124246) (lf 10403094675) (lf 10403094675)) (lf 12148170901) (lf 14832836821) (lf 2072701)) (node (lf 103914654638235) (lf 106115557187741) (lf 139103322218715) (lf 3309875)) (node (lf 127005875364007) (lf 1035945575462789254) (lf 132506789404841) (lf 3506545))) (node (node (node (lf 43433863553039) (lf 136351119769646) (lf 43433863553039) (lf 43433863553039)) (lf 35737416622125) (lf 62128917192721) (lf 2007157)) (node (node (lf 30238650327047) (lf 133056342933606) (lf 30238650327047) (lf 30238650327047)) (lf 12416639155) (lf 119311441649815) (lf 3162371)) (node (lf 1288047087694594062) (lf 9298023808194401697948) (lf 9298167940976811344028) (lf 3227973)) (node (lf 11879653543) (lf 15638143177) (lf 130307900334251) (lf 3539325))))) (node (node (node (node (node (lf 141838208024582) (lf 95667175669776) (lf 141838208024582) (lf 141838208024582)) (lf 15637815465) (lf 58829979623499) (lf 129758144315562)) (node (node (lf 43432789794823) (lf 119858981978166) (lf 43432789794823) (lf 43432789794823)) (lf 62125695688721) (lf 132505178595529) (lf 13724918087124272185396)) (node (node (lf 118209782145171) (lf 138554169589866) (lf 118209782145171) (lf 118209782145171)) (lf 101717107859607) (lf 118761685827734) (lf 3285391)) (node (lf 10671579287) (lf 1581215) (lf 53332555800657) (lf 3162443))) (node (node (node (lf 11208351879) (lf 1490998) (lf 11208351879) (lf 11208351879)) (lf 129204361715851) (lf 1053962173398221003) (lf 139104127639757)) (node (node (lf 7600842271574581174410) (lf 136351925076026) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 8855301943827497320616) (lf 1728595) (lf 991287)) (node (lf 50029859659787) (lf 1116998273120764072) (lf 1117015867454554312) (lf 3244315)) (node (lf 123708011454623) (lf 12953559217) (lf 15705358563) (lf 3539291))) (node (node (node (lf 2885902347) (lf 105563585773596) (lf 2885902347) (lf 2885902347)) (lf 12684992683) (lf 14027432077) (lf 1657386792527724592)) (node (node (lf 7674638256168252850316) (lf 128656685744206) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482805) (lf 5973385299) (lf 13872496542763149099064)) (node (lf 120409073868939) (lf 35738222026805) (lf 53332555817037) (lf 3211559)) (node (lf 1368103) (lf 118211393167559) (lf 127558852591782) (lf 3391851))) (node (node (node (lf 112710479093899) (lf 119857371365406) (lf 112710479093899) (lf 112710479093899)) (lf 97318524510375) (lf 114363102445710) (lf 7718199347)) (node (node (lf 14161207443) (lf 131956025983066) (lf 14161207443) (lf 14161207443)) (lf 12685058197) (lf 16443416725) (lf 1711436585126035516)) (node (lf 121508719763613) (lf 139100906021037) (lf 121510733389981) (lf 3506491)) (node (lf 1035927981128999046) (lf 7047094345) (lf 136904835670185) (lf 3252619)))) (node (node (node (node (lf 9799024774) (lf 113259361976336) (lf 9799024774) (lf 9799024774)) (lf 1400875) (lf 12175328513094859710474) (lf 68727060930667)) (node (node (lf 113809185431691) (lf 131953610063926) (lf 113809185431691) (lf 113809185431691)) (lf 132503030849709) (lf 132505178595473) (lf 139104664576213)) (node (node (lf 819742003734659206) (lf 138555109113976) (lf 819742003734659206) (lf 819742003734659206)) (lf 12282290327) (lf 53332287348809) (lf 3482023)) (node (lf 35736342749213) (lf 1499311) (lf 1585320401054597152) (lf 3408207))) (node (node (node (lf 13356032135) (lf 1753174) (lf 13356032135) (lf 13356032135)) (lf 1053937981860438154) (lf 1053962173398212746) (lf 139104396091565)) (node (node (lf 82209907429036952849072140) (lf 119859653066816) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 32439284441139) (lf 118211795902611) (lf 843863)) (node (lf 85231410240267290920763402) (lf 1414163272303001626) (lf 1558296054712582170) (lf 3359007)) (node (lf 123708011454609) (lf 106115557171361) (lf 7047274567) (lf 3473761))) (node (node (node (lf 10403045515) (lf 123155772080156) (lf 10403045515) (lf 10403045515)) (lf 11879686285) (lf 8707854109071898132620) (lf 132507057660081)) (node (node (lf 1543675923) (lf 138552290541646) (lf 1543675923) (lf 1543675923)) (lf 4094107701) (lf 5973385237) (lf 136904835801273)) (node (lf 8043618172539944263818) (lf 68723570860085) (lf 68725987057749) (lf 3326251)) (node (lf 56628540203047) (lf 118210990497927) (lf 62129454243913) (lf 3244397))) (node (node (node (lf 112711552966797) (lf 131951999451166) (lf 112711552966797) (lf 112711552966797)) (lf 97318524477583) (lf 53331750412361) (lf 134706483585203)) (node (node (lf 7748434236364146507923) (lf 128657893703776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1499191) (lf 5973401623) (lf 139104127525053)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 139103322218701) (lf 3408193)) (node (lf 2751782921) (lf 14027399367) (lf 1925227) (lf 3187075)))) (node (node (node (node (lf 2617368583) (lf 126453501706256) (lf 2617368583) (lf 2617368583)) (lf 58827026554891) (lf 113813212455051) (lf 68726792478765)) (node (node (lf 113811198713999) (lf 105565599039546) (lf 113811198713999) (lf 113811198713999)) (lf 106114751766673) (lf 132506252353737) (lf 139104933028021)) (node (lf 963870386419851398) (lf 66524816023607) (lf 136903762043093) (lf 3178761)) (node (lf 53330676293663) (lf 1581121) (lf 123709622460577) (lf 3162451))) (node (node (node (lf 109962438189190) (lf 1917034) (lf 109962438189190) (lf 109962438189190)) (lf 7315234859) (lf 5436448781) (lf 1135039063399415980)) (node (node (lf 114908697043081) (lf 131954281152576) (lf 114908697043081) (lf 114908697043081)) (lf 133602945179827) (lf 120410953375891) (lf 2039929)) (node (lf 120407194837147) (lf 12685107371) (lf 120410684874907) (lf 3490079)) (node (lf 368681) (lf 1679561) (lf 6912794663) (lf 3195235))) (node (node (node (lf 13624369291) (lf 136349911810076) (lf 13624369291) (lf 13624369291)) (lf 15906218125) (lf 1504246261309063182) (lf 132506990543024)) (node (node (lf 3422773267) (lf 128657222615126) (lf 3422773267) (lf 3422773267)) (lf 93091568025198314593337364) (lf 14832804051) (lf 1121530463204868280)) (node (lf 51129237069837) (lf 68723839311917) (lf 68725987057693) (lf 3506479)) (node (lf 100616656707719) (lf 127008023044231) (lf 13282196222757367775272) (lf 3408241))) (node (node (node (lf 43431850270727) (lf 113261375242286) (lf 43431850270727) (lf 43431850270727)) (lf 11745419407) (lf 62128917192781) (lf 134156727763122)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 3691405351) (lf 12617969311018801217558) (lf 139104060407996)) (node (lf 1302559) (lf 139100905906333) (lf 139103053652125) (lf 3547567)) (node (lf 3825541129) (lf 14564335817) (lf 1630362445917274154) (lf 3416479)))) (node (node (node (node (lf 10134560903) (lf 138548129792016) (lf 10134560903) (lf 10134560903)) (lf 102815948431499) (lf 129207314800843) (lf 13429788191944845393964)) (node (node (lf 113810124955783) (lf 123157785346106) (lf 113810124955783) (lf 113810124955783)) (lf 132504104607913) (lf 8855446076609906966728) (lf 1135043461982617780)) (node (lf 50031738724379) (lf 136901614297257) (lf 136904298930389) (lf 3457297)) (node (lf 53330676293649) (lf 1441187618913452080) (lf 123709555343520) (lf 3359067))) (node (node (node (lf 1812045835) (lf 2064508) (lf 1812045835) (lf 1812045835)) (lf 4094009357) (lf 15906480331) (lf 1974385)) (node (node (lf 114910844690577) (lf 117661569302606) (lf 114910844690577) (lf 114910844690577)) (lf 133602945163411) (lf 981902380739747986) (lf 8121032761)) (node (lf 120407060603019) (lf 12550824091) (lf 120960977551514) (lf 3260709)) (node (lf 1417385) (lf 1630279) (lf 127008828350631) (lf 3211625))) (node (node (node (lf 86321394720907) (lf 102265185058846) (lf 86321394720907) (lf 86321394720907)) (lf 1360113478899417126) (lf 114912858267791) (lf 7852679251)) (node (node (lf 12013707411) (lf 138552827412566) (lf 12013707411) (lf 12013707411)) (lf 16443154611) (lf 16443449557) (lf 68726792364093)) (node (lf 121506840682651) (lf 139101174472891) (lf 123709890977949) (lf 3473717)) (node (lf 127005338427527) (lf 1646665) (lf 136904835915977) (lf 3539313))) (node (node (node (lf 25840603750411) (lf 102266795671606) (lf 25840603750411) (lf 25840603750411)) (lf 35737416622121) (lf 123709085573325) (lf 68727597867123)) (node (node (lf 47830836371463) (lf 136354877866086) (lf 47830836371463) (lf 47830836371463)) (lf 101717107957927) (lf 118211661586583) (lf 3187075)) (node (lf 1288047087694561294) (lf 9298023808194401632412) (lf 9298167940976811278492) (lf 3293509)) (node (lf 12416524455) (lf 15638012041) (lf 130307900137643) (lf 3383707))))) (node (node (node (node (node (lf 1138823) (lf 100065222246416) (lf 1138823) (lf 1138823)) (lf 12416524425) (lf 58829979639883) (lf 1062978719843958954)) (node (node (lf 43433863536647) (lf 123157516910646) (lf 43433863536647) (lf 43433863536647)) (lf 62126769446957) (lf 114912858284177) (lf 139104933028083)) (node (node (lf 118208171532423) (lf 136355548954736) (lf 118208171532423) (lf 118208171532423)) (lf 12282388647) (lf 118211594469526) (lf 3293443)) (node (lf 720663361889681550) (lf 1532087) (lf 1585320401323098192) (lf 3195211))) (node (node (node (lf 13355835527) (lf 1523770) (lf 13355835527) (lf 13355835527)) (lf 129205167022219) (lf 981897982156300426) (lf 139104127639725)) (node (node (lf 7600842271574581174406) (lf 138550948364346) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 8855301943827497320592) (lf 12470512451469814947858) (lf 942183)) (node (lf 50031738740763) (lf 1531963) (lf 1794139) (lf 3375389)) (node (lf 106113677893777) (lf 12953559201) (lf 16242229475) (lf 3318163))) (node (node (node (lf 9597722763) (lf 113260167282716) (lf 9597722763) (lf 9597722763)) (lf 11611234445) (lf 15906611405) (lf 1657386792259289136)) (node (node (lf 7674638256168252850312) (lf 131955220676686) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3825639475) (lf 7852433491) (lf 136905641238745)) (node (lf 6862900449933387776138) (lf 35738222026797) (lf 68725987057755) (lf 3309863)) (node (lf 30239724216359) (lf 127007486189767) (lf 127008761233574) (lf 3457387))) (node (node (node (lf 112711552835723) (lf 123155906297886) (lf 112711552835723) (lf 112711552835723)) (lf 11879702699) (lf 113813011087502) (lf 63228563054643)) (node (node (lf 12013756563) (lf 136354072559706) (lf 12013756563) (lf 12013756563)) (lf 16443220149) (lf 1761367) (lf 139104664527069)) (node (lf 121508719730829) (lf 139100906021021) (lf 139103053766813) (lf 3522875)) (node (lf 1384489) (lf 7047159881) (lf 1080992019110232232) (lf 3342711)))) (node (node (node (node (lf 1543577607) (lf 117657408552976) (lf 1543577607) (lf 1543577607)) (lf 32438747504683) (lf 12175328519691929477130) (lf 62129722712141)) (node (node (lf 87420906365063) (lf 133053121708086) (lf 87420906365063) (lf 87420906365063)) (lf 132503030849705) (lf 132506252353741) (lf 139104664576181)) (node (lf 963857191810515078) (lf 828762948696850582) (lf 66526963769431) (lf 3514795)) (node (lf 53328528793629) (lf 1499295) (lf 12986944727638820388896) (lf 3457359))) (node (node (node (lf 7305658333200028598407) (lf 1785946) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1053944579064422538) (lf 1679437) (lf 132507057627309)) (node (node (lf 82209907429036952849072136) (lf 123158187999296) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 63225878437907) (lf 133605361361107) (lf 843831)) (node (lf 87421711769747) (lf 1414163272302936090) (lf 1558295504352788506) (lf 3408159)) (node (lf 864779649745649808) (lf 106115288670369) (lf 7047274535) (lf 3490145))) (node (node (node (lf 11476787339) (lf 126454307012636) (lf 11476787339) (lf 11476787339)) (lf 15906250925) (lf 1695823) (lf 132506789224625)) (node (node (lf 1812127763) (lf 119861129461846) (lf 1812127763) (lf 1812127763)) (lf 3825639445) (lf 7852499029) (lf 136905574121688)) (node (lf 8043618172539877081226) (lf 68723570860077) (lf 53332555767837) (lf 3359023)) (node (lf 56628003266567) (lf 127008023109831) (lf 62129454243881) (lf 3309933))) (node (node (node (lf 918820095555379338) (lf 136350046027806) (lf 918820095555379338) (lf 918820095555379338)) (lf 11879702671) (lf 62128917192783) (lf 133605898215603)) (node (node (lf 99516339626131) (lf 131956428636256) (lf 99516339626131) (lf 99516339626131)) (lf 3825655859) (lf 5839151175) (lf 139104597410012)) (node (lf 8117414157133615939724) (lf 139101174472877) (lf 123709890863261) (lf 3473729)) (node (lf 7046766631) (lf 14564270279) (lf 59930564976683) (lf 3219847)))) (node (node (node (node (lf 4764852231) (lf 128652524994576) (lf 4764852231) (lf 4764852231)) (lf 10994520702001000833034) (lf 129207314784459) (lf 68727060930637)) (node (node (lf 96217938911371) (lf 113262180548666) (lf 96217938911371) (lf 96217938911371)) (lf 132504104607917) (lf 123709085524113) (lf 1135043461982863540)) (node (lf 1269787) (lf 66524816023593) (lf 123709622509769) (lf 3211529)) (node (lf 35736342732817) (lf 35738222010417) (lf 123709823844560) (lf 3277139))) (node (node (node (lf 109962438246537) (lf 1966192) (lf 109962438246537) (lf 109962438246537)) (lf 4094042157) (lf 7315628109) (lf 1080994218401956012)) (node (node (lf 114910844559501) (lf 133053792796736) (lf 114910844559501) (lf 114910844559501)) (lf 133603213615283) (lf 133605092909203) (lf 8121131097)) (node (lf 102814874558611) (lf 103916399648939) (lf 120960977617098) (lf 3522847)) (node (lf 434217) (lf 1745097) (lf 128108608643271) (lf 3309923))) (node (node (node (lf 13624500363) (lf 138548935098396) (lf 13624500363) (lf 13624500363)) (lf 8707709976289488486540) (lf 1504246261309030414) (lf 132506722107568)) (node (node (lf 5570256915) (lf 131955757547606) (lf 5570256915) (lf 5570256915)) (lf 12416622771) (lf 16443416787) (lf 136904768684216)) (node (lf 85837127663781805736280084) (lf 68723839311901) (lf 123709890978005) (lf 3522863)) (node (lf 127005875314855) (lf 963883583378350214) (lf 136905372803303) (lf 3457393))) (node (node (node (lf 25840603766799) (lf 123156980039726) (lf 25840603766799) (lf 25840603766799)) (lf 792729753094504590) (lf 53331750395921) (lf 1099011914909499570)) (node (node (lf 30238650327059) (lf 128658296356966) (lf 30238650327059) (lf 30238650327059)) (lf 3691405335) (lf 119311441748167) (lf 1139544861982818492)) (node (lf 10551681742394114621454) (lf 7084401006900703232156) (lf 9298167940976811344076) (lf 3178821)) (node (lf 7046897705) (lf 15638077641) (lf 1630361895557480490) (lf 3473789)))) (node (node (node (node (lf 11208302727) (lf 1277980) (lf 11208302727) (lf 11208302727)) (lf 129205167038635) (lf 120410416439435) (lf 139104396091627)) (node (node (lf 113811198697607) (lf 126456320278586) (lf 113811198697607) (lf 113811198697607)) (lf 132503030800529) (lf 8265082710607389065360) (lf 991347)) (node (lf 32437673615379) (lf 136902151184565) (lf 136904298930377) (lf 3490065)) (node (lf 88521357631633) (lf 1441187618913452064) (lf 1859683) (lf 3391835))) (node (node (node (lf 1812062219) (lf 86871887822876) (lf 1812062219) (lf 1812062219)) (lf 7315365933) (lf 13758980237) (lf 62129722499121)) (node (node (lf 6493974569610265067656) (lf 119860592590926) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133603213598867) (lf 1089988771796639890) (lf 8120901689)) (node (lf 120407194820755) (lf 12550758555) (lf 120410617757850) (lf 3309861)) (node (lf 1482921) (lf 47834057990151) (lf 127558852821190) (lf 3309929))) (node (node (node (lf 95117487743115) (lf 105563719991326) (lf 95117487743115) (lf 95117487743115)) (lf 1360113478899417102) (lf 114363102478534) (lf 7852679219)) (node (node (lf 14161191059) (lf 123159932829786) (lf 14161191059) (lf 14161191059)) (lf 12685090997) (lf 14564368533) (lf 1711436585663037532)) (node (lf 121506572230797) (lf 103916399665309) (lf 139103053766869) (lf 3359035)) (node (lf 127005875298439) (lf 5973286983) (lf 136904835915945) (lf 3309941))) (node (node (node (lf 43432789794827) (lf 105565330604086) (lf 43432789794827) (lf 43432789794827)) (lf 62125695688745) (lf 132505178595533) (lf 68727329415221)) (node (node (lf 47832447049751) (lf 138553901154406) (lf 47832447049751) (lf 47832447049751)) (lf 101717107957911) (lf 118761685926086) (lf 3195139)) (node (lf 1288046537603203086) (lf 1581243) (lf 9298154428528259072156) (lf 3342661)) (node (lf 11342766217) (lf 8560262142083443769480) (lf 129758144512202) (lf 1179664))))) (node (node (node (node (node (lf 1204359) (lf 102264245534736) (lf 1204359) (lf 1204359)) (lf 15637881001) (lf 58829979607051) (lf 129207784521898)) (node (node (lf 43433863667727) (lf 126456051843126) (lf 43433863667727) (lf 43433863667727)) (lf 62126769446953) (lf 132506252353743) (lf 136905641320661)) (node (node (lf 118209782210711) (lf 138554572243056) (lf 118209782210711) (lf 118209782210711)) (lf 12282388631) (lf 1777753) (lf 3326211)) (node (lf 1318945) (lf 1532079) (lf 1585320401323098144) (lf 3244363))) (node (node (node (lf 11208417415) (lf 1572928) (lf 11208417415) (lf 11208417415)) (lf 837765199746654346) (lf 1053955576194228362) (lf 130307900154029)) (node (node (lf 7600842271574514024582) (lf 113262583201856) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 8855301943827497287824) (lf 120410953392339) (lf 942167)) (node (lf 50031738707987) (lf 33539064422427) (lf 1558296054712647754) (lf 3391773)) (node (lf 123705863938193) (lf 12953526433) (lf 16242262243) (lf 3375457))) (node (node (node (lf 11476770955) (lf 117658213859356) (lf 11476770955) (lf 11476770955)) (lf 15906218155) (lf 14832738445) (lf 132507057856721)) (node (node (lf 7674638256168252833928) (lf 133054732320846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094074931) (lf 6241853525) (lf 136905641238713)) (node (lf 8043492070650799079562) (lf 35738222026781) (lf 53332555816989) (lf 3162411)) (node (lf 56628003282983) (lf 113812943986823) (lf 1908841) (lf 3506539))) (node (node (node (lf 95118293082253) (lf 126454441230366) (lf 95118293082253) (lf 95118293082253)) (lf 97318524510351) (lf 1712209) (lf 134706483716307)) (node (node (lf 14161240211) (lf 138553095848026) (lf 14161240211) (lf 14161240211)) (lf 16443154581) (lf 5973401683) (lf 139104664527037)) (node (lf 6936696433977169445004) (lf 106115557138589) (lf 139103322218709) (lf 3350935)) (node (lf 3288670247) (lf 5973286921) (lf 1117020816129196200) (lf 3424633)))) (node (node (node (node (lf 2617319431) (lf 119856431841296) (lf 2617319431) (lf 2617319431)) (lf 58827831877675) (lf 120410416455883) (lf 62129722712109)) (node (node (lf 113809185431687) (lf 136351656640566) (lf 113809185431687) (lf 113809185431687)) (lf 132504104607919) (lf 123709085556881) (lf 134706483601589)) (node (lf 963870386419851410) (lf 1515577) (lf 66526963769417) (lf 3547567)) (node (lf 35736342749201) (lf 1433759) (lf 123709890961617) (lf 3490127))) (node (node (node (lf 1188989886728839174) (lf 1835104) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 3288703019) (lf 6241755211) (lf 139104127393965)) (node (node (lf 88520417992841) (lf 126456722931776) (lf 88520417992841) (lf 88520417992841)) (lf 11289920813158069854226) (lf 133604958691475) (lf 712759)) (node (lf 87421711769739) (lf 1414162721943142426) (lf 121510733439179) (lf 3440927)) (node (lf 1008911880453079196) (lf 869298094524989600) (lf 6913024071) (lf 3514795))) (node (node (node (lf 13624270987) (lf 128653330300956) (lf 13624270987) (lf 13624270987)) (lf 12684992653) (lf 44535523139599) (lf 132506990739664)) (node (node (lf 3422740499) (lf 123159664394326) (lf 3422740499) (lf 3422740499)) (lf 7852204085) (lf 7852433429) (lf 136905574121656)) (node (lf 1286173) (lf 68723570860061) (lf 68725987057741) (lf 3408175)) (node (lf 10847144912192706764806) (lf 118211393151111) (lf 66528037642281) (lf 3285391))) (node (node (node (lf 918828891648401546) (lf 138549069316126) (lf 918828891648401546) (lf 918828891648401546)) (lf 11745452199) (lf 53331750412305) (lf 134156727894226)) (node (node (lf 116560313360530) (lf 133055940280416) (lf 116560313360530) (lf 116560313360530)) (lf 3825655847) (lf 5839151127) (lf 139104597409980)) (node (lf 8117414155484147122316) (lf 139101174472861) (lf 139103322218653) (lf 3506497)) (node (lf 3825606697) (lf 15638012103) (lf 1630362445917470794) (lf 3375485)))) (node (node (node (node (lf 2617434119) (lf 131951059927056) (lf 2617434119) (lf 2617434119)) (lf 10994736881380184383498) (lf 120410282221707) (lf 68727060930605)) (node (node (lf 113810124955787) (lf 117660227125306) (lf 113810124955787) (lf 113810124955787)) (lf 132503030833297) (lf 132505178546321) (lf 1117027414004367540)) (node (lf 32437673631771) (lf 136901614297269) (lf 136904298930391) (lf 3178765)) (node (lf 53328528777233) (lf 35738221944865) (lf 123709823844512) (lf 3342675))) (node (node (node (lf 1138699) (lf 1982578) (lf 1138699) (lf 1138699)) (lf 3288702989) (lf 14027432139) (lf 1135037413930401964)) (node (node (lf 97317584773257) (lf 136352327729216) (lf 97317584773257) (lf 97317584773257)) (lf 133602810945683) (lf 133605361344659) (lf 8121131065)) (node (lf 120407060603027) (lf 103916399648923) (lf 990912328639266970) (lf 3178789)) (node (lf 434221) (lf 1745101) (lf 128108608643239) (lf 3342691))) (node (node (node (lf 7453250302387237781643) (lf 95668115193886) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1433647) (lf 1504245711217672206) (lf 1085497268139327664)) (node (node (lf 5570453523) (lf 133055269191766) (lf 5570453523) (lf 5570453523)) (lf 12685058227) (lf 14295916693) (lf 1121530463204868280)) (node (lf 85837127663781805736280076) (lf 106115557187757) (lf 123709890977997) (lf 3162419)) (node (lf 127004935774343) (lf 1035941177416278150) (lf 132506789404873) (lf 3482023))) (node (node (node (lf 43432789811215) (lf 131953073193006) (lf 43432789811215) (lf 43432789811215)) (lf 1450033) (lf 62128917192777) (lf 133605831098546)) (node (node (lf 47830836371475) (lf 131956831289446) (lf 47830836371475) (lf 47830836371475)) (lf 3691307031) (lf 119311441748119) (lf 1139544861982818492)) (node (lf 1288047087694594070) (lf 9298023808194401697964) (lf 8265136760400524181660) (lf 3195205)) (node (lf 7046766601) (lf 14027399305) (lf 130307900334283) (lf 3506557)))) (node (node (node (node (lf 13355786375) (lf 1294366) (lf 13355786375) (lf 13355786375)) (lf 129204227498123) (lf 129206509461643) (lf 132507057873101)) (node (node (lf 113811198828687) (lf 128655343566906) (lf 113811198828687) (lf 113811198828687)) (lf 132504104607889) (lf 8855378520966094717072) (lf 991335)) (node (lf 50029859659795) (lf 136902151184553) (lf 1008925627905638600) (lf 3522833)) (node (lf 123705863954589) (lf 1441187618913386528) (lf 194621209362531) (lf 3473755))) (node (node (node (lf 2885804043) (lf 100066027552796) (lf 2885804043) (lf 2885804043)) (lf 7315234829) (lf 14832771277) (lf 1657386792527921232)) (node (node (lf 7674566190327676371080) (lf 123159127523406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 837769598330101906) (lf 1089990970819895442) (lf 66528306077785)) (node (lf 120407194820747) (lf 846779546229620890) (lf 1810525) (lf 3326245)) (node (lf 1482925) (lf 56630151012359) (lf 127558852821158) (lf 3342697))) (node (node (node (lf 112709673787531) (lf 113260301500446) (lf 112709673787531) (lf 112709673787531)) (lf 1360113478899384334) (lf 936862535504150670) (lf 64329148424243)) (node (node (lf 10403111059) (lf 126458467762266) (lf 10403111059) (lf 10403111059)) (lf 12416622741) (lf 16443482325) (lf 1711436585663037500)) (node (lf 103914654638221) (lf 139100906021045) (lf 121510733455517) (lf 3391803)) (node (lf 819750800968704134) (lf 7047028807) (lf 136905372803273) (lf 3342709))) (node (node (node (lf 43433863536651) (lf 113261912113206) (lf 43433863536651) (lf 43433863536651)) (lf 35737416622097) (lf 114912858316945) (lf 68727597867093)) (node (node (lf 10256777044238822162438) (lf 131957099724906) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 12416639143) (lf 118761685926038) (lf 3227907)) (node (lf 88521357582479) (lf 1581239) (lf 9298167940976408625308) (lf 3211591)) (node (lf 15637749927) (lf 1663051) (lf 129758144512170) (lf 85771570872336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21d6408828310e9 0x21c6141828910e1 0x21c440182811011 0x21c623684509007) (w 0x243648288f11192 0x1182487c3f30771 0x2362488c46507d6 0x1d412e49138d56)) (q (w 0x245e3fd872a922b 0x1fec3b449198ed2 0x247648c839e9237 0x64c48fc12502ed) (w 0x2486472886d1146 0x1182491c04d0141 0x249e049892588fe 0x1dba3b8c70f0ee1))) (q (q (w 0x24a639983a10e1a 0x1f9a2e4c5c91071 0x49444d47e78fd2 0x24ae2d085bc8fd3) (w 0x1d32496c4b50015 0x64c2c5492f8ff6 0x237c092889c9263 0x24d6010800a9267)) (q (w 0x1d7249bc9170f4d 0x11e4400475d8ff6 0x246c3a6493990d6 0x24f620d85349277) (w 0x17a249fc3f50bd1 0x84231494183fe 0x2516027800a9287 0x118c4a3c437121d)))) (q (q (q (w 0x252e3fd87d09293 0x253623f84850771 0x1cd24a7c4130771 0x1f8c3e547358e1e) (w 0x186e1d8861b0ef2 0x1f6438ec7af0e39 0x254633385fc8f97 0xe824a9c92f0fa1)) (q (w 0x151c42849558502 0x1f5c398495791c6 0xd1c42849598ea2 0xe741a3884892b7) (w 0x1a7c35088d092bb 0x257c48988fa92bf 0x257e09281789227 0x1abc44749618326))) (q (q (w 0x1a8c44049638d42 0x11924b2c96311b2 0x1a8c44349499292 0x1ab447d49678d3e) (w 0x9724b3c967111e 0x215c42d89698422 0x64c0c7881090af 0x162c360864492d7)) (q (w 0x1da43d387d10742 0x25b615e800a8d83 0xabc39b87eb0ead 0xd241cd47578372) (w 0x25c6170869a92df 0x140a4b9c01d0065 0xee24bac3eb07e6 0x25de1f583d708fa))))) (q (q (q (q (w 0xafa4bcc95902f1 0x91c377497b85aa 0x1d743b4497d8486 0x1c0c39d81b892ff) (w 0x22b42ac88b88e07 0x1874327473b9156 0x260e26889469303 0x14ec29c85970b32)) (q (w 0x261e0ec85be930b 0x5ea4c4c6850ce5 0x22924c5c39f1232 0x224a1acc8b906b2) (w 0xd661ac836f06ca 0x26363f887f30f51 0x1b324c7c4870b35 0x1ebc3d649918bbe))) (q (q (w 0x16244cac76f1327 0x1e363eb878c932f 0x1e3a4ccc4930b35 0x266e3a9878f8f5e) (w 0x16221b4c3690381 0x5d60ba899d926e 0x267e3f887f30ed5 0x268609b813b0015)) (q (w 0x268e09a81390015 0x1e9c4d2c7fb0f35 0x26a63868762934f 0x1cb44d5c7f30ebd) (w 0x26a64d487a0935b 0x26be4d189a11131 0xe7a4d8c9a50fdd 0x1c243be49b3932e)))) (q (q (q (w 0xee24dac73f0762 0x15ac2b389b78902 0x11724dcc5970b36 0x155c4db49bb879a) (w 0x26f6259800a936f 0x26fe2b585670771 0x27062b0840f0a75 0x1d424e1c4b109f9)) (q (w 0x1db412f87518e16 0x1c443a6825e938b 0x52c00481488e9b 0x52e23d83b88293) (w 0x4f44e3c13f0015 0x272e154832a9393 0x15642cc89470a69 0x236c350890a939b))) (q (q (w 0x1cae4a5872a939f 0x2746322870f0fb5 0x274e46486a310fd 0x275645486af10f9) (w 0x275e42c86af10c1 0x22424ecc70f0ea9 0x15841dc49db8d5e 0x1fc63f987f093bb)) (q (w 0x23c2399c70d0e65 0x277e44288ad0626 0x278646786a111e1 0x228a4f1c7750761) (w 0x21b244bc8970d42 0x21b24f2c8610d42 0x1cfa4f3c8590d46 0x1df4384c1b90e12)))))) (q (q (q (q (q (w 0x14ea166c3b1059a 0x38c29c473f883a 0x27ae34286d093d3 0x1e9a39cc7390371) (w 0x27be12f89ed925e 0x13fa4f8c995073d 0x88430149f38966 0x22dc34e88b48443)) (q (w 0x21f435188b693eb 0x221435188f093ef 0x1c343d6858913f3 0x22a435388b48e1b) (w 0x27ee072800a9153 0x17fa4fec6850ce1 0x27141cf49ff8b42 0x280e3fd87889403))) (q (q (w 0x1fcc3ce4a058f4e 0x28261e18462940f 0x1cc2505c6850d99 0x283e22a8a0d8f1a) (w 0x170a508c6290ca5 0x282509c1d10bb2 0x2856231845d009e 0x166422e84390771)) (q (w 0x107429a4a1788f6 0x286e0ec85c29433 0x28761a4834710a9 0x287e44e83471099) (w 0x5ea510c92902f5 0x1952511c25f12b2 0x189c300497792ee 0x13fa10cc4110432)))) (q (q (q (w 0x7fc32a44ab8956 0x1a9446b460183f2 0x45c4264a258d56 0x1952513c89d10ce) (w 0x1282514c3f307f2 0x118c23283f3086e 0x28b638587d49457 0x28be02986030b4d)) (q (w 0x212c479854911b9 0x90c12886029463 0x28d622086389467 0x118a3fdc7fb0f81) (w 0x8441964a3787a2 0x9fc1d04a39869e 0x27164e283a09477 0x10a251ec9530c81))) (q (q (w 0x252c3e04a3f886e 0x29062f886410f83 0x18da521c6090ca1 0x19543288a458882) (w 0x292610082a0948f 0x1fba525c99f0739 0x129c1dc4a4d8ff6 0x414080800a949f)) (q (w 0x37c08289c694a3 0x294e12081c0938f 0x70252ac7690739 0x1fac37c4a578402) (w 0x6e4001873714b3 0x2976047800a94b7 0x98252fc2770ca5 0x24ec1cf4a618422))))) (q (q (q (q (w 0x1be40014a6384ba 0xfac1ec46f98df6 0x29963f887d28df7 0x1182533c02908c5) (w 0x1d3a37dc4650df6 0x1d7e3af8a698fe6 0xcb2535c3131071 0x84443c4a6d92fe)) (q (w 0x84441248799146 0x29c624183b894df 0x1d92539c0df0015 0x1824371470f8e1e) (w 0x29d63ae87ee8ecb 0x29de02880530c0d 0x181a53cc41b08c9 0x17fa53dc04d009e))) (q (q (w 0x252c3c44a7d8c3a 0x1f54385876c8f13 0x1f5630e86ec8e17 0x27724a5c1f903c1) (w 0x29fe29a89dd8aba 0x70251eca3d04b9 0x14e2540c35f06c6 0x1f5c3e241418282)) (q (w 0x2a162fa87611507 0x2a1e37982e50dd9 0x1bcc37682e50d2d 0x2a2e10885f29513) (w 0xafa546c7f30f85 0x120c2314a8f85ae 0x2a4e30486f29523 0x97254ac5d70c9d)))) (q (q (q (w 0x29a43e1495392a6 0x29a626f86f28f87 0x1e4e3ba87eb0f25 0x1e0a54bc62b0381) (w 0x10243ba87838fd6 0x15544db4a998762 0x2a6e2438594936f 0x1bc254ec41b0a79)) (q (w 0x68c40f4a9f8d22 0x21dc13f88169543 0x2a8e12b828110ef 0x1b8a43bc80310ed) (w 0x29343714aa58c16 0x2aa634d8670954f 0xf5a555c3c508c5 0x141427f8aad87da))) (q (q (w 0x2ac6073800a955f 0x2ace28a83c30a05 0x190a55ac4b10a79 0xf342324ab78c16) (w 0x2aee1e183b89573 0x14d255ec5570771 0xd3c4214abf8aaa 0x9c01585049583)) (q (w 0x2b1626c83b89587 0x2b1e21f897509fe 0x117204fc09f08c1 0x260c2814ac98786) (w 0x194c10185e69307 0x136c1dc45e78c9e 0x144428a83b89597 0x2b3e1248374959b))))))) (q (q (q (q (q (q (w 0xee2568c3cf0a09 0x140c21b8ad387d6 0x14741dc4ad58b2a 0x2b661f683b895af) (w 0xc8a52fc60914bd 0x84444943238376 0x2b7626983b895b7 0x1b3436a82e10d31)) (q (w 0x2b862aa8abc95bf 0xa9615381bb0549 0x165a153c1bb0641 0x171c36a4ae38302) (w 0xb541904ae5861e 0x1b4410385e495cf 0x94431a4ae98d9a 0x2bb63768aeb8de2))) (q (q (w 0x190a0a5c4810295 0x121c22e4aef92a6 0x1d564e8875495e3 0x1c4638887ef0dc5) (w 0xec40018a590ee9 0x2746172869a8eeb 0x165a52cc4930771 0x1484579c59b087e)) (q (w 0xee257ac3b3076e 0x26d40dc4af7892a 0x16641f98596936b 0x2bee1a086f295f3) (w 0x44257ec4db0dd9 0xfb41ea4aff81c6 0x2c0e4f885869603 0x15e62bc83b70af5)))) (q (q (q (w 0x1f622bdc4790b15 0x12c427f4b058f5e 0x2c2626f866e960f 0x2a585c4ad0a72) (w 0x106c22e4b0d8046 0x178c28c86cc961f 0x1b3410386d09623 0x14141f684fe9627)) (q (w 0x10fc22380c0962b 0x40c084800a962f 0x2c6e11f89b49633 0x14e258ec9370b0d) (w 0x51258fc53d0872 0x19da19bc0e5066e 0x1fcc3964b218572 0xcac4d681789647))) (q (q (w 0x1662592c349031e 0x170a593c1ab091e 0x13fa594c3f507d6 0x14c2134b2b8a2e) (w 0x702596c5390a6a 0xd541ce4b2f84a2 0x165c0d3849e9663 0x2cce1db83b50b2a)) (q (w 0x1e6a59ac4450c6d 0x1612388c5270e22 0x2cde2368453140a 0xca59cc60b0bdd) (w 0x195259dc01f07e2 0x1a2452b4b3d8baa 0x1e76591879c94af 0x2c8e092852b123e))))) (q (q (q (q (w 0x296256bc51b15ad 0x4642954a59891a 0x93459a4b3f880a 0x1e7a59ac6550c9e) (w 0x149c3e2c7c50fae 0x162a5a0c4050bea 0x2d160bc8b43926e 0x5da5a3c07708de)) (q (w 0x129c2124b49822e 0x62440e4b4b8772 0x640194b4d8ffa 0x14125a7c0c70186) (w 0x15142954b51879a 0x118c0118a1496a7 0x14c025846096ab 0x2d664d3858696af))) (q (q (w 0x188c2fe4b5b8a52 0x1eb25afc41116bb 0xa1c32047ad960a 0x2d8615c8670960b) (w 0x2d8e2e584770c7d 0x11422e7c5cf1609 0x702582c58b140a 0x2d0c0bb4b65863e)) (q (w 0x2d9e236863e9687 0x7545b4c5d90b7d 0x2db6235858a96d7 0x89a5b7c7a90b0d) (w 0xf5c2804b71848e 0x1df63be83b08a03 0x70431c81d716d1 0x2dce4cf86e296d3)))) (q (q (q (w 0x181a5bac6470d99 0x89a5bbc639048e 0x2dee15f8b798012 0x2a49bc93702ed) (w 0xa427f4b7d883e 0x9422e4b7f89fa 0xd3c1954b8188c2 0x18fc3d685849707)) (q (w 0x2dfc1eb84fc970b 0x11745c083d8970f 0x2e2e23686429713 0x16525c6c51715d1) (w 0x269c2c44b8f8a2e 0x111422085949723 0x2e5618d81c09727 0x17742df81fb0da9))) (q (q (w 0x2e6617c8670972f 0x2e6e2ee81d50b7d 0x2e7634482b30ce1 0x2e7e212800507a9) (w 0x1b723bcc7790761 0xf525d0c63f14ca 0x16f45d1c5bf0056 0x2e9e1e885c4974b)) (q (w 0x25062de89410b89 0x1b325d4c335057d 0x8c2314bab8baa 0x2ebe34286ec975b) (w 0x2ec610583ff0c05 0x2e225d9c125065d 0x155c29a4bb58822 0x7fc2f24bb7882a)))))) (q (q (q (q (q (w 0x2eee33c86e09773 0x2ef634482b30ce5 0x10325dfc1250a55 0x148c27e4bc18082) (w 0x1dee3bd83b09787 0x19bc33b82db0d35 0x2f1e0d18af2978b 0x1a0a5e4c6890ce5)) (q (w 0x145c5c347dd8fba 0x2f3612082269797 0x16225e7c5e10381 0x1dc5e8c453140a) (w 0x1e4e3c983b097a7 0x14f23d0c7af0f41 0x246c3cd4bd58286 0x246e2ae86ec8f37))) (q (q (w 0x10925ebc511170d 0x2f662ff85fd00aa 0x1a2c5edc5670dd9 0x2f7e16b81c097bb) (w 0x7025f0c2950381 0x1bb25f1c29d052e 0x90c1134be5937e 0x3840054335866a)) (q (w 0x2fa61e684fc97cf 0x1b825f5cbe709fd 0x17543274bed94ea 0x2fc603b817897df) (w 0x283e03b8a0f02f1 0x25ca5f9c3190da1 0xe4c43b41fd83fa 0x25ce2b48b3290ef)))) (q (q (q (w 0xa50bc3b3142d 0x1c1c00147058e0a 0x1bf637e80028e0f 0xa37fc6ff0005) (w 0x1cdc0dc40038e02 0x6e639e81b88e03 0xec2169c75b05a5 0x1f8435843b18eee)) (q (w 0x1ac63f286b08e6f 0x1c6a393c7f30e4d 0x1ebc394471b8fae 0x1c7e3b9871e8e53) (w 0x1d1a39ec7eb0e81 0x1fb43d947418fd6 0x1d263f687488e8f 0x1bf23adc7ed0f09))) (q (q (w 0x1fb439c46fd8fda 0xec63f683b08e73 0x1de237fc7e30dfd 0x1f3c00147738fc6) (w 0x1c163d287048007 0x1c623bbc7a50ef5 0x1d9c3a547198ece 0x1c1e3b387068e97)) (q (w 0x28ba3b3c4a7157d 0x6445a3477980a2 0x1e1634481c08ef7 0x17140df81dd057d) (w 0xce425d83d3044e 0x12ea3d2c0e90016 0x1ebe074800b07a6 0x25ea3d9c11b1705))))) (q (q (q (q (w 0xd1c1ce47cf85fa 0x1f8622286528faf 0x190a193c3270be5 0xa6c0e047e38e16) (w 0x1fae20b853a8fcb 0x179a3f6c40f1711 0x134c58447f38c52 0x19c426a8676945f)) (q (w 0x2c265068178957f 0x13c2144b3388ae 0x2e0e231845d168f 0x193c32a824d0c6d) (w 0x2bae5758bda97eb 0x14aa5edc3530e11 0x152408d86e31362 0x1a1c5d54bf7869e))) (q (q (w 0x2fee0ee800a97f3 0x2ff61a4870b073d 0x190a5ffc549167d 0x16742f74c01945a) (w 0x30165b9839e9807 0x12ea603c0e30975 0x1a6c3394c0981d2 0x30362ce86769817)) (q (w 0x303e2cf87070f6d 0x123c608c1a70b31 0x1f8c1cf4c138ada 0x305625186728fc7) (w 0x2c242294c178552 0x306603b84711613 0x303615484a31819 0x301260dc5d51669)))) (q (q (q (w 0x193c32a860904ee 0x9241504c058baa 0x193c32986f30bb2 0xf4c0054c1d8c52) (w 0x12c421b8534983f 0x1412610c557171e 0x146c5fc4c2387a6 0x309e2ec81c0984b)) (q (w 0x30a63f786090db9 0x14a2615c7710739 0x10143884c2d9362 0xc745b24c2f8c16) (w 0x30c63ce852896cb 0x9dc37186090ca5 0x30b661686e09867 0x115a61ac34f0236))) (q (q (w 0xf642314c378f1a 0x2e24214804f000a 0x1ecc32f85289873 0x24641ce4c3b8dc2) (w 0x30fe1b286f0987b 0x17f2620c2470c71 0x3cc2814c4396ee 0x311e044800a988b)) (q (w 0x1f32624c61d17b1 0x29ca30cc6190eee 0x2a3e6c4ff16fe 0x14ce2998b571702) (w 0x26d261ac5491869 0x18fa625c6170c2a 0x2fb43d94c4d8c16 0x196e2a486630cb6)))))))) (q (q (q (q (q (q (q (w 0x2bb2331c2dd0381 0x45429c4c4f8d22 0x314e08a853a98a3 0x1a443764c5587fe) (w 0x310e20d8c4298af 0x13fa62cc5d51749 0x46c61d4c5b8946 0x1c2c3224c3b8a92)) (q (w 0x15242944c5d8742 0xb943794c5f8232 0x5b406c80ee98c3 0x942824c6382e2) (w 0x319e21c85fc98cb 0x2c0a601c6091805 0x1e4c2524c698332 0x31ae23584690f27))) (q (q (w 0xf02636c4050a4d 0x264c2c243c1802a 0x54383878098df 0x15c42b983b88f03) (w 0x148a639c6f318e3 0x136457e4c75876e 0x1b7263bca8915fb 0x128c27e4c798fe2)) (q (w 0x21c42938c7b8776 0x13f407184be98fb 0x175c2de4c7f8a06 0x16f2641c3c91903) (w 0x16846414c858792 0xfbc1f5864e990f 0x194c1fa86509913 0x114c1e084509917)))) (q (q (q (w 0x32362d08bc48783 0x19ba647c5a10bf9 0x7542e14c918952 0x32463458c909927) (w 0x2a64ac68d0ce1 0xdc40e04c9781c6 0x187c20a85fc9933 0x11545e084509937)) (q (w 0x327621e80be9783 0xeba611c1091845 0x1c243df4c9f853e 0x3286046800a8f7f) (w 0x13f2651c02703bd 0x26342c34ca58792 0x26542c34ca78dc2 0xc2c2e14ca9873a))) (q (q (w 0x32ae1e485d7162a 0x702656c13b1569 0xfbc2df4caf85b6 0xd1c6344cb18b8a) (w 0x323c21c8bd898d3 0xf4c2814cb38b42 0x31d61d98c74996b 0x5da65bcc8909f9)) (q (w 0xfe44c04cb9933a 0x187465b8cbb87e6 0x14ec07384bc996f 0x32fe52c8598997b) (w 0x3306143831512dd 0x312c18a82870735 0x1b8c37086810cfe 0x32fc2888596862b))))) (q (q (q (q (w 0xed41f58c7e8cff 0xed41e48c7e9897 0xecc2eb8bf49987 0x331e1ff853a998b) (w 0x26045ec85d70b49 0x30c40bb4cc98c3a 0x332e38487de9863 0x290a666c021192d)) (q (w 0x157c1dc4a4384ee 0x11146204ccf8ac6 0x1b3a620c5fd0c0e 0xe74370830f0cf2) (w 0x1ec43d487710fe2 0x301660284670b12 0x3012668c1051969 0x1e0c4f14c058baa))) (q (q (w 0xf2e1e5850299a7 0xd3c2c4898d0dc5 0xac0ef4cd58aa6 0x336631486ec99af) (w 0x335e2df8cd70b79 0x336e1e485190a05 0x2e5c36a82ff19ad 0x187c2fe4cdd8b7e)) (q (w 0x33862ef83b899bf 0x338e28c85130771 0x3212672c5db0b79 0x42465a4c858bb6) (w 0x16f41f68ba499cf 0x33ae26f8ade99d3 0x243a676c5d51756 0x2b7a487c4d9087e)))) (q (q (q (w 0x193a677c3b50bbe 0x32f429a4cf18c3e 0x189451986f2997b 0x33d61a4839c99e7) (w 0xe7a67bc1370a71 0xc0c0ef4cf98692 0x140c2e0802703f6 0x33ee2ea8cdc8b83)) (q (w 0x33f634983170d9d 0x33fe1e485c10da9 0x2b7a5aec41516b9 0x16f2680c3b507ea) (w 0xc5c3684d038b8e 0x341e5cb81c09a0b 0xdcc3794d098c42 0x343618d86d49a17))) (q (q (w 0x1c8407f4d0f8bba 0x3fe04180038006 0x178432882010da9 0x1a4c0e047218c3a) (w 0x344e12082a09a23 0x345621b8439171d 0x1a625fecbfd0c89 0x70268bc5e5037a)) (q (w 0x346e1b88d1986e6 0x33c268ec3491605 0x1a246824cf194b2 0x347e58981c09a0b) (w 0x19da525ca4b0dc1 0x27745d74d21896e 0x11b43058b849a47 0x34961a48c04970b)))))) (q (q (q (q (q (w 0x1bc2693c3f31989 0x290c2f74d2984a2 0x280c4d28c7c9487 0x111421d853498fb) (w 0x34b62b08bae9a57 0x147a697c4d10a3d 0x338a698c3b3076e 0xee2699c4b11a56)) (q (w 0x11b46264d35887e 0x1a2415a86729a6f 0x338c6998d2c9a73 0x18be31781c09a5b) (w 0x2ebc37783650aed 0x18ac3774d338d0a 0xee43148bae9a77 0x34fe25689dd1a7b))) (q (q (w 0x30263378c090ce1 0x33726a0c5a11909 0x140854d438b42 0x30ee1a78c3a9a8b) (w 0xee26a3c2030bc9 0xf342de4d498c3e 0x11741f68b889a97 0x3536268893c9713)) (q (w 0xee26a7c40f1979 0x250c2814d518822 0x1a445744943879e 0x13541dc4d53876a) (w 0x355e045800a9aab 0x1e0c2054d59811e 0x1a441dc440b93c6 0x356e31286ee8f07)))) (q (q (q (w 0x357626f84d51279 0x353a627cc4f0771 0x315c1dc4d5f876e 0x25142314c5793ba) (w 0xba607682e89ac3 0x190a6b1c30f0da5 0x333c29d4d658f5a 0xee43118a889acf)) (q (w 0xed41e18c7e9ad3 0x35b602684609ad7 0x35326b7c41f0c0e 0xf1422e4d4d89b2) (w 0x337e2088cde9ae3 0x24f429d80e70a65 0xdb41b445338836 0x35ce1da857686d3))) (q (q (w 0x35d614282870e11 0x1d5a6bbc0fd02f5 0xffc2304d79858a 0x35f601181de9af7) (w 0x2b123eec7770fb9 0x332c3414d7f8872 0xb4426487dc9997 0x36061f7845c85a3)) (q (w 0x13fa6c1c41f08c1 0x19ba6c2c4b50206 0xb4436e4d878d0e 0x104449242d18dc6) (w 0x362621d864e924b 0x362e23e85d51376 0x29c26c6c41108b9 0x177c5fa4a7188fa))))) (q (q (q (q (w 0x2b226c7c3b90906 0x12d427f4d918906 0x36562ea8d429b27 0xee25dac3b31769) (w 0x365e30e8cbb15fa 0x118a6ccc2010ca9 0x2d1e1e689bb168e 0xecc6cdc3c31705)) (q (w 0x36266c48bf49b3b 0x494295879d02f9 0x368621c8adc9b3f 0x162a6d1c2a90ce1) (w 0x369e31f8da58f5a 0x2e9a204c4090bdd 0x12dc67b4da983ba 0x7741e885c299ef))) (q (q (w 0x36b626884be9b57 0xf3428180e317d1 0x39c06f8b509b5f 0x16f41fc89409b63) (w 0xedc3148a889b67 0x33961e28ce49b6b 0xee26dbc1f903bd 0xc6c3674db98882)) (q (w 0x1eb43224dbb8bba 0x36fe23c857b1b7b 0x13f26e0c3c708c5 0xcb26e1c3c3096a) (w 0xf0c27e4dc59352 0x26fc6b44dc78962 0x37261f68b829ad3 0xecc1f68cbb1705)))) (q (q (q (w 0x373634986d09b97 0xee41b484450ddd 0x13641fc85e10d8a 0x1bc431487829b9f) (w 0x177c2f083690de6 0x374626f83b88f07 0x374e376890f0d99 0x166c2cc851d137d)) (q (w 0x375e1d386d49bab 0x193a3f2c2950fc9 0x2d926ecc3b9088a 0x11ec56b4ddb8c56) (w 0x377e18f86d49bbb 0x18a437686c50c9d 0x1e0e6e787829bc3 0x15ea6e7c4db0d31))) (q (q (w 0x14a26b2c4791aca 0x16844a04de38236 0x379e0138c969bcb 0x34726f4c3cf0a05) (w 0xf344b34d1d8a8a 0x132c1664deb92ca 0x5540f782370866 0x154c581423782ae)) (q (w 0x265c67c42cd86aa 0x168430344cb8a8a 0x37be1aa88909bdb 0x37c6232847f0851) (w 0x25226f9c34f0dc5 0x2b441e7850309a2 0x37de5b98cf89beb 0x9726fcc70b156d))))))) (q (q (q (q (q (q (w 0x4843834dfb9276 0xb3c3704dfd823a 0x33e26ffc351073a 0x1c12700c34914da) (w 0xee2701c11f0246 0x1654702c56d0ad2 0x31a62a38c689c0f 0x6e2508c4911421)) (q (w 0x20fa704c27904f6 0x37be2b6856b1bde 0x382e011826b1b6d 0x340a706c4b516a1) (w 0x13443374d038b3a 0x38462d08e0f89b6 0x12ea709c09908c9 0xb5c3784e1589a2))) (q (q (w 0x2af626c8abc9c2f 0x386629d80e70a69 0x386e28d8cf115ad 0x301a70ec1d10b7d) (w 0x2be42904c0789a2 0x38864d385269c3f 0x12242cc4e238b0e 0x5b406c81709c4b)) (q (w 0x8241fd8b4e81b3 0x7fc0f14e27818e 0x323c2d08b769c53 0x38ae1fc83b896ef) (w 0x38b62d08e1119d2 0x38be15a86890ce1 0x194a35fc6bf0db9 0x93c0374e318492)))) (q (q (q (w 0x28e2037c16902d6 0x4640bc4e338236 0x38de1e283b89c6b 0x81401a4e399382) (w 0x38ee0cb883c806b 0x2a9271ec0a108c1 0x38fe1a78a3914ea 0x39061e7808f08c5)) (q (w 0x14da721c9dd0a71 0x1174232890f0096 0x33ac3664e45883a 0x2b7c68b8ae899d7) (w 0x391e241845c9a2f 0x6ec12481e304e9 0x379c2814e4986ea 0x1d5412f4e4b89fa))) (q (q (w 0x2adc10889528eab 0x393621b849c92a7 0x393e1dc84d90a71 0x140a728ca6d073d) (w 0x134c69a4e539b5a 0xafa69ac53d0a76 0x19dc3378e5585b6 0x28fe51f84629caf)) (q (w 0x118a72cc2470381 0x184c36f49839306 0x39762598aae9cb7 0x19da72fc4b10ced) (w 0x3986258866f05b6 0x19da731c23114b5 0x39862588e61057e 0x33e2727cb1f1c9d))))) (q (q (q (q (w 0x77a6fcc2891bf2 0x39962de85c503fe 0x399e1a38195073d 0xf3c56884d10a05) (w 0x23b424588109cd3 0x3992735c28104fe 0x1d7c1944e6d8792 0x181c5b885fc9cdf)) (q (w 0x1f0e3e185f296e3 0x393a738c3f90b85 0x1712739c4ff162a 0xfac69a4e75879a) (w 0xee273bc46508c2 0xf347324e798792 0x7340e38a5a9cf7 0x2adc3d6858c838f))) (q (q (w 0x1bbc2228576839b 0x154c71f458d8de2 0x39f6141880694b7 0x2d4273fc38d1045) (w 0x260e1e68ab91306 0x3a0626884f51291 0x17d2741c93b04b5 0xf342e14e8587fe)) (q (w 0xfe41f785029d0f 0xb741d583209d13 0x2ab21d5c6d11626 0x2ab628284ff004a) (w 0x1712745c04d0459 0x393a746c023004a 0x3a3e28284ff0792 0xee2748c3c90a05)))) (q (q (q (w 0x27041dc4e9389a2 0xecc4ba8d9a9383 0x3a5613f8cf89b37 0x3a5e00280090221) (w 0x12f26bdc4671af5 0xf1c54844bd89a6 0xee42568e42878f 0x3a662ea85be9523)) (q (w 0xaae155834b0651 0x3a6e2cd85690295 0x39c274ec09b146d 0xf144df4e9f878a) (w 0x35265148d489d43 0xf62751c3ef07b1 0x1a145b04ea587da 0x3a9e2ef864e96c3))) (q (q (w 0xce42ff86250381 0x1b44589897b05aa 0x14bc6718c089d53 0xce419886070de2) (w 0x3aae342866f0ce2 0x38ae4bd8e2b0d9d 0x19bc0748ea91d56 0x1812754c6850ce2)) (q (w 0x1bbc21c82d71752 0x1bba5d4c6230dda 0xb540e0862506c6 0x3aae3688b1312f6) (w 0x2ea47558e0f1d51 0x1a14338866f01d2 0x80432a86389753 0xfe436783210376)))))) (q (q (q (q (q (w 0x17fc30383b9128e 0x38ac19c8e2f06fa 0x19c433780e91752 0x10ec30349479c1e) (w 0x1dc5924e2b8bfe 0x228443588b3120e 0x21ba754c8c5102e 0x11c41448a0f17fa)) (q (w 0xa247004eab8ffa 0x3aae755880b1196 0x201c42d8471141d 0x3aac4ea4ead912a) (w 0x4540c38ea91d5a 0x147c29d80c10b32 0xeec1e987af1676 0x3a340ed838f0b8a))) (q (q (w 0xaa400582271702 0xafc0df81bd0416 0xf523d7c0e90672 0x88c6b78e6509ea) (w 0x9943d74ea9800a 0xce415f81bf044e 0x3aa4113838101d2 0x10ec224861f0bca)) (q (w 0x6f41d984450882 0x38ac19c82bf037e 0x17923d7c5c701d2 0x99413786530b8a) (w 0x10dc604822709ea 0x1ebc2fe84150832 0x25ec0de81bf0d9e 0xecc7158339057e)))) (q (q (q (w 0x19bc0748ba9128e 0x28f23d7ce0f0ce2 0x21c40049478502 0x1d44054a3d80f2) (w 0x1912754ca3d10be 0x145c4174eab88e2 0x369e2368da69d5b 0x22b442e81911011)) (q (w 0x3ac62a2883a9d5f 0x45c4224eb3905a 0x214275ac89510be 0x3ade450886b022e) (w 0x17fa75cc5530b0d 0x1abc4664ebb8c42 0xdf41904ebd9106 0x2c4c36882d512f6))) (q (q (w 0x19c433780e90f5e 0x166c0ad857c8f5f 0x11b42294ebf8b2a 0x11b414088a69d83) (w 0x1b4a761c63f0c82 0x2172762c3f307ea 0x12fa763c8a7010e 0x25c2764c53109a6)) (q (w 0xf52765c671157e 0x16842e24ecd9962 0x3b462d085be9d9f 0x1a5a769c4d30975) (w 0x34a4376469794d2 0x34a631285fe94d3 0x231234ac6970d29 0x215234bc46f08f2))))) (q (q (q (q (w 0x195276ac5450a8e 0x146401a4ed794b2 0x210201ac503005a 0x114a76cc89b0a8e) (w 0x18743284edb9406 0x1c243db859e9dbb 0x114620284509dbf 0x1e7a770c4b5155d)) (q (w 0x30de29383bb186e 0x239a771c31d0381 0x3b5676a88490aa6 0x3b962cb8af30af9) (w 0x1ee2773c6850ddd 0x1fc43b247b98e7a 0x18d622286349dd3 0x15f260ac6791829))) (q (q (w 0x28c2775c3b3076a 0x182c4344a319daa 0x1bbc31a86f09dab 0x13fc5bf810a8c6b) (w 0x123e2478af69ddb 0x11041fa86470935 0x26fc4ee85769ddf 0x3bc626f8c71087e)) (q (w 0x1b3c36883f91771 0x108409d853a9773 0x61c233859a9de7 0xf9c007802e9deb) (w 0xbe1db849c801f 0x162277bc2010ca1 0x28bc2ca4ef988da 0xa740e04efb9c1e)))) (q (q (q (w 0x3bfe0d5859a9dfb 0x33161da8a591989 0x318630e8c610fa9 0x3bc63778ef10de5) (w 0x13f2780c5d50ca1 0x14c0a24f038b6a 0x1a4c1af86ee9e0b 0x3c2610086569e0f)) (q (w 0x1bba785ca590b29 0x1a4c3764f0d8c3a 0x3c4620288629e1f 0xee2789c4050a55) (w 0x17544334f15892e 0x31fc00383d69e2f 0xdc437843d7897e 0x3c6e6718e149e33))) (q (q (w 0x2e662d08b990f5d 0x17a278ec5610dd9 0x3c7e365820707f2 0x1d640e781b5055d) (w 0x4c06987050e8a 0x96c12e8329065a 0xe6c3b4892f0eba 0xf419642af8422)) (q (w 0x1d66497875d04ba 0x8441cd82af0ed2 0x1d661088758855f 0x24aa790c2110be1) (w 0x16fa791c3f907da 0x1c25d4f258bba 0x175c1dc4f2787aa 0xe141134f298c3e))))))))) (q (q (q (q (q (q (q (q (w 0x14fc3794f2b83b2 0x3cbe2ed83b89e5b 0x140a798c0530299 0x24c2304f338616) (w 0x6fc1bd4f358912 0xc6436a437986f2 0x19ac07482c086f7 0xedc24f4f3785b6)) (q (w 0x33ac56f8595076a 0x3ce6251867699d7 0x2e1a79dc4051205 0x165279ec4fd07de) (w 0x1ab478b4f3f88ce 0x3aa278bc85913ce 0x39527a0c4870932 0x13fc33780e1060e))) (q (q (w 0x395655f8e0f0952 0x291c36784db1a91 0x10a448844db8daa 0x17845234d498766) (w 0x13f41f786d49e87 0x20040cd88649e8b 0x11b443f496b92d6 0x156c4c24f479116)) (q (w 0x3d26566859a930b 0x3bc437884411595 0x26ca565c3f3121e 0x2af24d9c3470332) (w 0x13dc6034abd8a2a 0x3b260738ec8980f 0x3aba7a5c37f1045 0x7ac007496b92d6)))) (q (q (q (w 0x246e345891a801f 0x312a757c4831d4d 0xfcc6e54c4b87e6 0x3d1628c8f449b97) (w 0xb3250bc3b7142d 0x6ec7a142cd8332 0x1fb61d987ec9e87 0x292795cf2b0619)) (q (w 0x44a051c0a3000a 0x35aa052c10f000e 0xd3c32d410f8a32 0x196e1d98cc88227) (w 0x3192554cabf1551 0x1c0a24c658042 0xa4476b4cc9800a 0x3d3e355889c9e9b))) (q (q (w 0x2e8e49585a11745 0x38a27a8c41b1ced 0x161a2dcc02b0b72 0x10145fb4e299326) (w 0x2e5618b8b949ea7 0x3d562df8cb10bd1 0x2bd42cc8ac50b35 0x2a444ee87ea9eaf)) (q (w 0x17f402a82268fd7 0x1545e64f598bfe 0x174a5e6c9ff191e 0xb9436747bf8f7e) (w 0x204423888be85cb 0x3d761ba86f09eb7 0x1bea766cecd0b89 0x14b27afc005083e))))) (q (q (q (q (w 0x10142fa4f61880a 0x193c2248bf49ec7 0x3d9e06f810a9ecb 0x317c7b4c9b10dc1) (w 0xfee1fd80329ed7 0x34ea3e2c7c50be9 0x2b327b6c62b0d2a 0xa40864f6f8ada)) (q (w 0x18c403682549ee3 0x1f2e3e580ac80db 0x345a34cc4d50d31 0xfd46c04f7389be) (w 0x12c43374d818bca 0x3dde2588b7e9eeb 0x2ada5ddcbbb0da1 0x1df2532caa514ca))) (q (q (w 0x145c0864f799aea 0x14141f68ac49ef7 0xf4c2e14ac589fe 0xfd41f986d49efb) (w 0x3e0614188009eff 0x1b82766c1d51d99 0x1b5260ac529182a 0x3e0e3678dcf9b9e)) (q (w 0x1b3c771831f0d9d 0x14402a8ab49dc7 0x3e1e1c488249f0b 0x2a7c4c38f1041) (w 0xc843684daf9b5e 0x3e36278817a9f17 0x1b9e36786e70ca1 0x3e3e36a8acb0ca9)))) (q (q (q (w 0x194a7c8c29b0bc2 0x1a441dc86291de2 0x3e4c3c186d09f27 0x1b3a3c1cf8f0bbe) (w 0x2122324c6ef0c92 0x5e44af8f8f822e 0x8443e189689f27 0x192632487828f87)) (q (w 0x19227cac5d519ad 0x1e0c14a8f911a22 0x213a3c1c3690c93 0xca41958211022e) (w 0x3e467c9872d1356 0x23727cbc6850d9d 0x3e3a7ccc8bf080a 0x17843734f8f824a))) (q (q (w 0x192632487830536 0x26fc2cb46e79bb6 0x376e2028b228f07 0x2dfa7cdcb650c91) (w 0x1b1c69d4add95ba 0xa5432486511a77 0x19263738f9b06da 0x20aa373c6ad11f1)) (q (w 0xb840e04f9b81fa 0x65e0cb87fc9f3b 0x3e7e08d81251079 0x208a7d0c1191081) (w 0x25644af4f9b9f36 0x27b412e4fa384ba 0x3e960e58a2293db 0x3e9e12e899b08a5)))))) (q (q (q (q (q (w 0x20727d4c0751f45 0x6447d44fab8236 0x122c32a4fad8422 0x3ec62588e729f5f) (w 0x3ece1f783f91385 0x3ed61f583f31385 0x384005841d1e79 0x3ddc4e186730b6a)) (q (w 0xee46bf84df145e 0x2c7c7d88ab51f66 0x32527d9c4b10a72 0x8746944fb7856a) (w 0x3ee6140839e9a53 0x3eee2d681ed0ba5 0x22fa6efc5dd1bbd 0x21c5114fbd810e))) (q (q (w 0x3f063ce8c5e9f7f 0x5ac0b380690ae9 0x9fc03a8a209f87 0x2a8c40188b29f8b) (w 0x240c4b788b09f8f 0x2dce5b9896e9f93 0x3daa7e5c2010545 0x19ca7b5c3550a92)) (q (w 0x38427f42b98572 0xc8e0df83229f9b 0x30a7e7cdc50a55 0x5e27e8c253049a) (w 0x3ea27e9c12500ea 0x152c3bb4fd58422 0x2f6e1a88bda9faf 0x1df23efcd750fbd)))) (q (q (q (w 0x1a0a7ecc54f0a96 0x368a167c2cf0fbe 0x143c5b646838cf2 0x2db62a78fd68fbf) (w 0x167a6d1ce6f04b5 0x1a0476f4e6f8f6a 0x76c5d3467b8cf6 0x7d60fa87be8d03)) (q (w 0x96c12e8013039d 0x18fc1f2858a974f 0x2db47374edf88ee 0x1afe35f85849cdf) (w 0x153c2a5846d1531 0x2a9455b8edf0a8a 0x1dbc3f88a2d1326 0x182c1cf876b0eda))) (q (q (w 0x3f5e02d81669533 0x1cf6380873d174d 0x28da0a0c4b70281 0x1adc36f4ba7811e) (w 0x186e21a861a9fb7 0x3027eec5450b11 0x7e466b4b3b9676 0x3f8620e8de69fbf)) (q (w 0x38a27f1c41b1701 0x1b8452587f70d7a 0x1adc35a8ca89c53 0x31542fa4ca99c52) (w 0x31563ae87fb065a 0x22c714c41d08c1 0x48609086f89fcb 0x3c927f3c5d50d9d))))) (q (q (q (q (w 0xe7a0e8c5a103a2 0x194a52fc6e314be 0x1fb46c74f258932 0x3fa620886028fdb) (w 0x10543014feb8c3e 0x61c5254fed8c3e 0x165c2b4848e9fdf 0xa247554ff18b36)) (q (w 0x19dc55f84ba9fe7 0x1b8c2f6852a9feb 0x3fe61f087929fef 0x30b625186791859) (w 0x29627fcc4c31ff1 0x281c60a4ffb984a 0x155c6a74c158fe2 0x26b40be4d4f876e))) (q (q (w 0xc743684ffd865a 0x11e47ee4fff8d12 0x400607c86f89fbb 0x32c00883e10ee9) (w 0x1b842198039099e 0x5e40bb85870b12 0x264c3f7815702aa 0x1d8c3ae87290e66)) (q (w 0xd3c08b85530656 0x4942a28cb88073 0x1ca62ec8edc8867 0x2cfa3bac4731ef1) (w 0x322c4ee4f798f3a 0x40160a58594a007 0x401e2cb8acb0b31 0x165a804c5df1dad)))) (q (q (q (w 0x1bc2805ccbf0a36 0xbb4195500d8d0a 0x119c5f7500f873a 0x96c1798328a023) (w 0x40560438a62a027 0x404e497875d2025 0x25bc17682ef1b45 0x368e1a490130ed2)) (q (w 0xee2809c1bf0641 0x405e3298a29088a 0x48280cce270cad 0x182c320411d823a) (w 0x406e08e87008243 0x2662800c0f52001 0x2b5c2cd501d95ae 0x407e2b4856d0296))) (q (q (w 0x16642cd856d15ad 0x408e31483b8a043 0x2ea2812c69114e1 0x2ca454a50278b42) (w 0x20403d8704a053 0x40b607482bea057 0x174a817c68b0de1 0x8f4321864107c6)) (q (w 0x18743295031846a 0x40d624c8598a067 0x405a712c1ab1c49 0x256412e501789b2) (w 0x15140928c14a06f 0x29ec0288e76a073 0x272c81c503b8c0e 0x10145df5039824a))))))) (q (q (q (q (q (q (w 0x9041268602a07b 0x1d6454c85f2a07f 0x1da43fd82110c16 0x1d661a48281073e) (w 0x194c32a862d19c1 0x12462488f149533 0x8441944ce19532 0x6dc16486191e2b)) (q (w 0x1b8421884c90fba 0xf843ae87f10dc6 0x132c68e87690ed6 0x6de2a28349073e) (w 0xcb419480d31af1 0x235e34e88d68863 0x27ac7cb83f91a8d 0x40341fc8c709a8f))) (q (q (w 0x1b42820c9eb1f2e 0x33f434985e507f2 0x41161598c94a087 0x125c54a50478b42) (w 0x175c24b8654a093 0x413635d8640a097 0x17d2639d04918e5 0x5c08e5049951a)) (q (w 0x30462ad8c10a09f 0x2a2a828c08712bd 0x29645f74a8b880a 0x25a43af832ca0a7) (w 0x2c747e9475f8422 0x136c32850558a8a 0x1a84353890889b7 0x3ebe2ec8faea0af)))) (q (q (q (w 0x41660bd895904c1 0x1cb282dc7051c11 0x13bc49b505d982a 0x30c249bcb5b0b0e) (w 0x24de49b84e709d6 0x1b82618c04702dd 0x1d44c5505f8a8a 0x189e3138602a0c3)) (q (w 0x1eba831c6670da1 0x3c02335c66b0cda 0x189a832c2510492 0x9fc830421d843a) (w 0x202c23688168c4f 0x20470146978d2e 0x1abc3558886a0c3 0x13641fc851ea0cf))) (q (q (w 0x1952834c6d10d9e 0x41ae24585e1053a 0x209a836ca6b1045 0x3e6c40f4a6b94d6) (w 0x41be043817a9f37 0x3fa2838c6851811 0x1a1468f4fe98c46 0x41ce6a885fc9a3f)) (q (w 0xe7c83ac6431165 0x1ec43d58771145a 0x9fc03c8a62a0ef 0x20641898804a0f3) (w 0x30066008730a0f7 0x20225c5c2811715 0x3be283ec8a700f2 0x2d9a83fcb8b0f5a))))) (q (q (q (q (w 0x3be25b3cef90f5a 0x2d4a840c46d1b7a 0x15144075083880a 0xd5448350859036) (w 0x26544aa508790a2 0x3de471a49959df2 0x422e39a8e34a113 0x2cc249bc125126d)) (q (w 0x46c422508d9232 0x80c150508f917a 0x96612c832ca123 0x424e3b78763073e) (w 0x425641f86a310a5 0x1c0284bc5d50da9 0x51a0f9c6f903e6 0x2f20a3c005000e))) (q (q (w 0xd5448550998546 0x1c0a6509b90a6 0x3804483509d800a 0x42861a08254a13f) (w 0x3f52851c6910da1 0x21e448050a584fe 0xbbc1788fbe90f3 0x1da417b874c9f7f)) (q (w 0x429e2ec86548e9b 0x403a854c69d118d 0x1cb448b89ab0ed2 0x18941b98ee6a01f) (w 0x3ebe14e8faea157 0x4aa856cf9911d5 0x35606a86ff0e46 0x4ae82b88d711b1)))) (q (q (q (w 0x21aa37fcbfb0b45 0x1c8e2e38f171a6e 0x96c2ce90490e9d 0x1a2436848d78386) (w 0x2fee2a288fc91b3 0x4126461860b1189 0x415e43f83131191 0x22024edc9db11b5)) (q (w 0x220683388d10d5a 0x23e2833cef91209 0x234651288d10d4e 0x2896436869f10cd) (w 0x291a857c1991089 0x2382858c65104a2 0x5a2859c9030a8a 0x25ea127c377049e))) (q (q (w 0x42d6337867101d2 0x2fba85bc7f90dc1 0xd6442150b99c9a 0xee4311907286b3) (w 0x42ee34486cea0e7 0x2eca85ec18d1085 0x151c4214bb38422 0x43063148beea17f)) (q (w 0x1f1610887c5177d 0x101e09184070a59 0x294a861c9b10db9 0x1a9444350c58406) (w 0x1b9c44648878d52 0x422c3d146e7910e 0x101408c8c18a18f 0x21a47e98814a193)))))) (q (q (q (q (q (w 0x3f4c40550cb913e 0x267471a50cd90be 0x1a8c44150cf8a8e 0x17741b450d191ca) (w 0x6340c887fea1a7 0x435e0ef8f54a1ab 0x23927c0cf8110d5 0x240448588531c66)) (q (w 0x45c51c50d99146 0x228c485885310da 0x22544b488c2a1b7 0x228410888fea1bb) (w 0x206c4a98816a1bf 0x242a870c807102a 0x21ba871c8910d46 0x2ffa872c8690e46))) (q (q (w 0x38ec40050c7a18e 0x21c42d4e3ba1aa 0x39f445050d5912a 0x439e35288f49cfb) (w 0x228a774cee90ca5 0x2bba874c87b0d46 0x212a577c20b0c12 0x1a8446450eb8312)) (q (w 0x43be86588e0a1db 0x209a82ac19120a9 0x64c40f50f18326 0x2094828881ea1e7) (w 0x241287ac829105a 0x20c287bc88b0d46 0x43ee41190f98d5a 0x43f641586a11071)))) (q (q (q (w 0x43fe40f818d1039 0x440647281251145 0x1ff287ac73521e9 0x440e2c4882908de) (w 0x20726e6c3171b99 0x91c6474197832e 0x154c46551059bda 0x21c4145107908a)) (q (w 0x3ac67589102a213 0x215446580871c69 0x44362368834a217 0x44462c4910f9052) (w 0x444e3fe8191103d 0x237a45dd0ed1175 0x23f2876c8cd0d56 0x20c246dc8db0d56))) (q (q (w 0x1a8446651158d56 0x1a8442348cd91ca 0x1e4407511790a6 0x41244655119917a) (w 0x44763538836a237 0x447e46a86a11209 0x448646590490dc5 0x59c0b684e101dd)) (q (w 0x383c2f1851ea247 0x3d622f1cf9713d6 0x21c75a51258c3a 0x1812893c17b02ee) (w 0x9140358253084a 0x916758882c80d7 0x239a2ddc5bb0a09 0x140a302c8a5024a))))) (q (q (q (q (w 0x4540b74eb19b66 0x44ae21f8574a253 0x44b644e869f1145 0x1d44078125100d) (w 0x2112897c17b02ee 0x1a7c47c4e3f9c7e 0x436c48048f98d3a 0x44c63528908a1b7)) (q (w 0x2062899c13b0a6d 0x433445e51358d3a 0xe442950cd912a 0x3ac289bc8a31216) (w 0x8444814eb1879a 0x3f844dd5139914a 0x250449f8be91986 0x3d541e68d4b1b66))) (q (q (w 0x23e489888fa9283 0x23ee34e890491f3 0x23da7f0d0a91191 0x1a9446350a98d4a) (w 0x11bc76d48c79182 0xf3428151318f4e 0x44f61128606a277 0x21c86a81251179)) (q (w 0x356a89fc17b02ee 0x1a145dc436d86da 0x356e1e689489773 0x22628a0c3c91889) (w 0xeec5e14ed99db2 0x45162ec8a46a287 0x2e0a8a3c1bb0536 0xf344dd86530876)))) (q (q (q (w 0xa427c8b00a293 0x452e236882889f3 0x453642081191131 0x11528a7c0a70185) (w 0x280c12f91518b66 0x454e3ed87d113b2 0x7828aac2831d56 0xa0c6df51578056)) (q (w 0x2d2448f88489b7f 0x456e26a8be8a2b3 0x45760ea82030b7d 0x21824bcc97904b9) (w 0x1aac469515f8d4e 0x29c4230516191ea 0x1ffc23c8850a2c7 0x459e55288e2a2cb))) (q (q (w 0x235647b86ab11a9 0x211e42686ab108d 0x18cc31884411fa1 0x237c34f88e48c67) (w 0x45ae09f8fb0a2d3 0xca8b6c69f1201 0x30e05e80c307ee 0xfde40c80791191)) (q (w 0x3f1a1fdc20907f5 0x159c5754fc784ae 0x3db60df8f6c95d7 0x189a804c3b52011) (w 0x63c7e24627831e 0x43260c490c89f8b 0x40c201cc18d0071 0x168433741b38366)))))))) (q (q (q (q (q (q (q (w 0x2bae3458aeaa063 0x2dca680c3f31a01 0xa5c6704b738692 0x433e0c690ce99c3) (w 0xba8b7c46f08a5 0x94729402f876a 0x151c3ff4e5398ca 0x1a8440c5171901e)) (q (w 0x269c888480d901a 0x45d608d884ea2e7 0x25e28bbc60b11d5 0xa0c40a51798422) (w 0x21528bdc21121be 0x62471a517d8236 0x206c473885500ea 0x2d3440f517f90de))) (q (q (w 0x166c6e48f56969b 0x11c44a94af595ea 0x37262ac859892a7 0x20828c0c1d91ea9) (w 0xd3c40e51838716 0x20448758864a30b 0xa0c4094e3b9c76 0xeec62250eb91ee)) (q (w 0x461e23c9084988b 0x23c28c4c69f1061 0x99c2305137a26e 0x305c6f142678c06) (w 0x462e3ae89a50656 0x15a8c6c4a9170d 0x7fc4a0518f87fe 0x25066a58e751d62)))) (q (q (q (w 0x14d24a9c28312a5 0x45c1954eb18962 0x1d7a8c9c34f2323 0x32941dc5195810e) (w 0x140c5798e78994b 0x466666283b8a32f 0x210440380751c69 0x28bc5e2519b9132)) (q (w 0x1d0c00081cea33b 0x79c000c7390eae 0xcb41308235058e 0x8d610889691766) (w 0x1cb439889ab0ea2 0x215c43442c7824a 0x1d0e1548bb28e73 0x3c4a032c0650895))) (q (q (w 0x46c2a38ef9134e 0x3e7c7c7886290af 0x468608d8f12a33f 0x468e4338b491099) (w 0x237a8cdd19b10b5 0x41428d2c8f5046a 0x27ca8d3c087058e 0x43cc42e49f38206)) (q (w 0x57c06051a9a1e2 0x137c33940c5818a 0x46ae20d8e1882bf 0x46b620d8c411c31) (w 0x11428d7c13b1acd 0xdfc41351b188da 0x1bd630486f4a367 0xe7a4e0c3c31381))))) (q (q (q (q (w 0x1dc44aa4e839d06 0x36966d28644a36b 0x46d26c1c08b1b05 0x162c6d287b10d76) (w 0x1c2c4aa51b58502 0xa0435c86bd0c8a 0x46e634f88aea36f 0x21728ddc41b16e1)) (q (w 0x13fc41550bda17a 0x102a286c5070a1a 0x102e2958529098a 0x16c613085b108ad) (w 0xa8dec91f1059 0x247c4af801101a2 0x161c5ad87b10e6a 0x1aec32251bf824a))) (q (q (w 0x12a433951c18742 0x42fe85f88aaa387 0x42f40cc81931079 0x229c0c9885ea17b) (w 0x471e2b28538a38b 0x4726457819310cd 0x22c44558f61114d 0x473643c832ca397)) (q (w 0x5ba8e7d1891071 0xaec69042d985b2 0x35b602a8d6c9a43 0xee28e8c27f12d1) (w 0xd2465447f38fe6 0x1fca8eac54523a7 0x2a6ceca711b3a 0x47443fe51d78192)))) (q (q (q (w 0x21c4b451d19066 0x29f41219124a3b3 0x400e3759002a24b 0x23f270bc2db1c2d) (w 0x44b434f88af23a6 0x477613b8cf8a3b7 0x1bea8efca7108b9 0x19da8f0c0530096)) (q (w 0x237a073c0e501ce 0x2fee34f91db17f6 0x217a8edc19b0ff9 0x15d28f1c8691e26) (w 0x122c7f251e5945e 0x3ce61548f389fcb 0x479e4d583492071 0x3d72036c37900d9))) (q (q (w 0x103c56b437994d2 0x106c69a8b0e9ebb 0x47ae5368e66a3d3 0x47aa8f6c3471039) (w 0x12fc56851eb8422 0x394a8f7c0071cd2 0x188c5f24e53800e 0x3c7c18651f18766)) (q (w 0x47ce73a866d0b86 0x118a8e1c68b2385 0x1a1c5c651f5809e 0x47e64df8594a3ef) (w 0x47ee15d84b50ced 0x35aa8fec4170a69 0x267c67c4d6b8a2a 0x39760818e5ca3ff)))))) (q (q (q (q (q (w 0x22528fed1fd1659 0x480642f88452326 0xf24901cf330b85 0x14d2903c5d7240b) (w 0x52a904cb2d0842 0x12a45f4520b894e 0x483e2078acca41b 0x2b324dac3dd1369)) (q (w 0x2bac0a552118822 0x4856243921388f6 0x77a90bc0f316a1 0xff43008269003a) (w 0x48662eb86550b86 0x31e290dc3871041 0x10e45a34c798c16 0x3684620521d9376))) (q (q (w 0x2ba290fca2f178a 0x1e44a94f739ee6 0x4886570859492a7 0x488e1db84ad1659) (w 0x29926c9c1011b25 0xd5455252258512 0x48a673c89c2a44f 0x1b3418786791495)) (q (w 0x2b9c338522b8daa 0x33a2916c6d11626 0x72c741522f8baa 0x228491388a4a463) (w 0x3d0a919c841113e 0x3e542ea85bf03f2 0x48d650e88249e87 0x145c5fc84a91795)))) (q (q (q (w 0x1a141d5900ca46f 0x48ee1c78e7aa473 0x13f291ec42908c9 0x10dc213523f87d6) (w 0x48961aa9224884f 0x21ea920c70b0735 0x488a921c8051bf2 0x168472b524595c2)) (q (w 0x11042fe5247970e 0x492e3518888a493 0x239a535ca6b10f9 0x493648188cb1e26) (w 0x108a8bed17d11cd 0x492c86c44238872 0x1da4497875d12d2 0xe668748a1d0732))) (q (q (w 0x207286cd16711c1 0x41b413f8399032a 0x493429490d88733 0x21f28b3c7f1140e) (w 0x217476388af1f4a 0x1e540f787029f4b 0x129467c8dff045e 0x1c0e1ce86e1098a)) (q (w 0x9601280210a05 0x245c47090511185 0xe7c70087690422 0x3d4e3058f528f2b) (w 0x22ac45888a71172 0x21aa926c8b31086 0x217c434883d1ea6 0x35c381524f90c6))))) (q (q (q (q (w 0x494619691670656 0x1cb43f88a1d14bd 0x1ffa52fc9170ed2 0x20b2929c18f0316) (w 0x20d441988291ea6 0x495609285289ea7 0x495e464869f1181 0x496648f879d24a9)) (q (w 0x3cc2518a2522d2 0x3a242ef85d709fa 0x164459a8e0507de 0x29642cd853f030e) (w 0x9144fc525b8ad2 0x91667c876f1326 0xe7413b8ee90ed5 0x209c1a4906d048a))) (q (q (w 0x21f435688ae848b 0x1e8c3b88cf924bb 0x132a92fc4050a4e 0x23ac458881508de) (w 0x498e017912aa4c3 0x1e41fb86a31009 0x149c3d189d912d2 0x2efc78b43f7880a)) (q (w 0x4945f85265880a 0x26949328869102a 0x440c3d887a70e6a 0x202a881c82d105e) (w 0x217c46188bd1f5a 0x444c4174fad917e 0x222435688f4a227 0x47168e288bea4cb)))) (q (q (q (w 0x499e47581931161 0x20ba934c1931155 0x66c405526ba352 0x2052936c8bf114e) (w 0x33c3ab526f8336 0x7bc14282c505e2 0x33e41ce891f0656 0x1fe43b887350e1e)) (q (w 0x229c09283492242 0x49c642f88c5117a 0xd245df89b11549 0x23744758f9910ca) (w 0x218a939c8ad11da 0x499c4345269a4d2 0x49de4d28f12a4eb 0x2fc441082911011))) (q (q (w 0x33e4421885d1c66 0xe7a719cf9f04ee 0x38cc42a88b9068e 0x1e8c3b887350e1e) (w 0x49e613b8f9f1e26 0x2fc44108291101d 0x3e3c1a48a5f0f2a 0x9dc43188e71156)) (q (w 0x20841488814a4f7 0xd2452f879517e2 0x49e443489031162 0x381413b927b1f3e) (w 0x14fc2c78515202e 0x1fbc55290f6a4f3 0x2a9441a527d934a 0x3e7c7e7527f8fde))))))) (q (q (q (q (q (q (w 0x62c4245281880a 0x2874940928390c6 0x62c42752858422 0x2084413928510d2) (w 0x405c7028b4d0522 0x4a1629f858f0a2a 0x3f3c14882111041 0x10fc1a48125202e)) (q (w 0x22b47cc886512d6 0x15d447988dd11d6 0x20a426c853f250a 0x4a1e7a9881ca50b) (w 0x4a2608d834f1f9d 0x2074416928b880a 0x3d4e7a9884ea51b 0x732947cf131065))) (q (q (w 0x73668e88b308da 0x7bc26286131995 0x37fc67a905f0dc6 0x182c19344c58692) (w 0x73426288b3154a 0x1dc478984050a4e 0x1e9c3fd89a50f62 0x7362c387a90fe2)) (q (w 0x1316455834921b1 0x11b4637cc6f0fed 0x217286cc8e3098a 0x33e445588b1207a) (w 0x1ec43d38771134a 0x471493852918b0e 0x475442e52719196 0x269420281cd177e)))) (q (q (q (w 0x1c0a949c5870f4e 0x49541a4832d01a2 0x21a44588125123e 0x1c3c4d287f12526) (w 0x1e9c3d487710e6a 0x2a92381c5870f62 0x64c435846d18de 0x269c2c24c6f8692)) (q (w 0x22cc42e846d177e 0x1c0c93a840518de 0x2402381c58121b2 0x492e1bf8c6fa496) (w 0x49d6471903d10d5 0x269420283271e25 0x26c45ff43278ff6 0x229444f88412466))) (q (q (w 0x4a4e50285869363 0x4a56702819f1331 0x16842228a2f0af9 0x4a2484a52979966) (w 0x208463784050422 0x1ffa94cc38d071e 0x1014108928920f2 0x14fc94c47ff8692)) (q (w 0x166c24c880ea533 0x4a641c690d0a537 0x378c3cd8e94a533 0x1ffe3ff884f102a) (w 0x210c94ec2112515 0x41e23ffc7ff1162 0x22ac40782110692 0x128c3ff929f91c2))))) (q (q (q (q (w 0x306c0c381a1170e 0x4a6491b8a591dca 0xe3c41088290a7e 0x28747e747ff9dd6) (w 0x22e48be9139080a 0x14fc3ff890311ce 0xc941c788211052 0x344a3ffc383252a)) (q (w 0x179c30186530bc2 0x6845c9843919e2 0x134c772857d0b22 0xe3c7759297170e) (w 0x1ffc94a92998706 0x1da433c918a8fff 0x292e1a78cf51496 0x1824329849920f5))) (q (q (w 0x2fdc7198bf11496 0x1dc439a870f0316 0x3c4c3d189e7212a 0x292a94acf9f080a) (w 0x2404444818b0626 0xe2c94a8869109e 0x84494043139f3e 0x4144154905c9497)) (q (w 0x213c043818b1f22 0xd247cf8a4b10d2 0x497c5f88814a0bb 0x128c13b82911e2e) (w 0x2e4c5c38a5f0ca6 0x15f460d8b35030e 0x48dc1c58a591dca 0x20a482e88210626)))) (q (q (q (w 0x1ffc7cf853f1dd6 0x2e4c71986528627 0x2964772857d030e 0x20841c589f7246e) (w 0x292c3b887350e1e 0x210c789834f0f46 0x20a47cf83131162 0xc4e29f87ff1dd6)) (q (w 0x21c51c89ad1f25 0x2e4c3294a5f9f1e 0x48dc52c857d24f6 0x297c410838b21a2) (w 0x238445588490316 0x3bac414831310c6 0x2189c53f0ffe 0x9842d781e705ee))) (q (q (w 0x21c4b4817d08ae 0x2a0c41e8bb30bea 0x276439a870f0f1a 0x1e7c944834b069a) (w 0x3c4c1088a4b0f46 0x19649258f9f080a 0x414451c883c8003 0x1e8c39a870f21de)) (q (w 0x6ac5c384a30a52 0x29647728c1b030e 0xc947cf8001246e 0x208429f8eeb1052) (w 0x79e3ff83130702 0x297c0c381892535 0x79c43188e11092 0x20a418983811042)))))) (q (q (q (q (q (w 0x16e413a41e78ffe 0x140c24c8291166a 0x1c4079881b0716 0x376c5f8820b1042) (w 0x62c9408a4b12be 0x1cd442a886f143a 0x14fc4818f130f46 0x45fc24c8efe8627)) (q (w 0xc4c45c83811042 0x45f478987a30e6a 0x20a40f3890311ce 0xe420f3c7ff0a7e) (w 0x99436881c1062e 0x178433382410752 0x179c2fe86030ca6 0x16445c9843919e2))) (q (q (w 0x2e1c2698ee50afa 0xc9477581e7252e 0x49440041e78ffe 0x10141a48fcf20f2) (w 0x1e745df43138422 0x1014189885d12be 0xd2413f87948627 0x21a44588815024a)) (q (w 0xc4e94f8ea90626 0x1b5414686890641 0x259c2ef90090d9a 0x16be1c58e05190e) (w 0x28943f887651d4d 0xd244008e950ed6 0x1e564e58c148b73 0x494828872d1356)))) (q (q (q (w 0x15a2dcc3490b72 0x322400586770bf2 0x2c5427e8b7f060e 0x2efc92a83ff0946) (w 0x2174828872d140e 0x16e66c28c870b72 0x140c3f887651911 0x189c74a80f30ed6)) (q (w 0x218c455880f0692 0x20841c880a30b72 0x2964192853f0b5e 0x5840d381870ad2) (w 0x242a2d7ce051332 0x70435180e11792 0xe2c14688911dda 0x6f46868c0a8b73))) (q (q (w 0x16e41c882a1060e 0x3cf464489770c42 0x128c58a84fd16fe 0x2fc43968a0724aa) (w 0x239c437881b024a 0xc9429f88290b5e 0x15a452c8ebf190e 0x38144cc81a7030e)) (q (w 0x79c2b687ff24b6 0x79c70289990352 0x2b746238fd083cf 0x16be32984450c6e) (w 0x15d22dcd1d5036d 0x47fa31bc3b3076a 0x19e432986e104ee 0x168c2ba922d088a))))) (q (q (q (q (w 0x91427f8c1b09a6 0xd2429f838d0302 0x9162bc819d24c6 0x2384407821120f1) (w 0x9160f382448ecb 0x84483c8da31009 0x2a2a3ffc34924c2 0x194c40a8609154e)) (q (w 0xd243ff827704fe 0xd2429f92630eca 0x17d460685268ecb 0x1d7420282111e2a) (w 0x23aa2fac7fb134a 0x33e43b485f50b72 0x3f5a2dcc3490cb2 0x2c0c182bf05ae))) (q (q (w 0x138426f84ff0ce6 0x10fc2ba8add09a6 0x364c31b85790b5e 0x8446d144e1871a) (w 0x16e447088830b5f 0xe343b284e104ee 0x20a40f3863b0a7e 0x914192838f1042)) (q (w 0x41ec0cd89de848b 0x1b8418786790da2 0x66e3b487ef0736 0x66a2dcd26f11d5) (w 0x16e42fa87ef1866 0x66e1a4853f24c6 0xc3c33c86d120d9 0x1da43f7839b0dc2)))) (q (q (q (w 0x16e42fa88328b73 0xe340cd84e104ee 0x208441481e70a7e 0x61c1a48325071e) (w 0x16220cdc82d048a 0x91623780792262 0x209a270c6891755 0x476c417419b8336)) (q (w 0x193c12090908b73 0x15d422286030ca6 0x1d9631b84d31b42 0x43ea3ffcd93248d) (w 0x134c2ba84451966 0x18dc192838d0ffe 0x66e1c1819b03ce 0x20ea3ffc6ad11f9))) (q (q (w 0x9fc7d6419b8336 0x25ac18988a71016 0x14fc88188288627 0x498c59a81e70336) (w 0x20844b5838b03ce 0x14fc0f3819b0626 0x22fc65488c88627 0x479c8568bbe92ef)) (q (w 0x1da43b58f17134a 0x34140e049df99f2 0x2a9e3ce8f1294bf 0x415c8f3876b19e9) (w 0x49dc4804b93917e 0x1b8c4fc8ca90fde 0x9dc32981250c12 0x306c4ef881f1726)))))))))) (q (q (q (q (q (q (q (w 0x2e4e1a4853f166a 0x494195870d0ec5 0x2fe4339881f0552 0x10fc2ba84d309be) (w 0xd2429f8b9308ce 0x194c13b89de8e1b 0x15d421f8445166a 0x14fc38685a3145e)) (q (w 0x21948ea886c8e1b 0x23ac8f3872c93bf 0x277c4bb91a720a2 0x25de8c183490cb2) (w 0x16a4175853f1836 0x15d45fc897693bf 0x14fc2d489df087e 0x25de175819b03ce))) (q (q (w 0x179c14e829714bd 0x15d421f84450ca6 0x1c344bb85a3145e 0xc4c0f3819b0c6e) (w 0x219c35688588e1b 0x2084108901492ef 0x194c4efc2770522 0x28bc2ba843f088a)) (q (w 0x32a44728d250b46 0x237443188e1117a 0x66c29f83490e1a 0xb42386c31303ce) (w 0x194c30486dd0d6a 0x119c234846b0522 0x41442c485871042 0x269439a87a70fde)))) (q (q (q (w 0x22c40928f130f46 0x22ac45388ad10ba 0x66c32c853f0e1a 0x2192386c31303ce) (w 0x134c2ba4a5fa352 0x18243298673087e 0x1b8c14882a90cf2 0x1fbc410832b0dc2)) (q (w 0x1e8c4d282110e1e 0x4942028f131f9e 0xc4c52f853f24ce 0x79c0cd870d238a) (w 0x46a445643138692 0x1c3418981e70336 0xc4c93488dc8627 0xc4e0cd81e70e1a))) (q (q (w 0x32cc2d0844523c9 0x9dc77487a88e1b 0x200423784cb0b12 0x2e4e1a4886510be) (w 0x137c38789cb0ce5 0x1b8c2ba87f909a6 0x272e29f8609088a 0x1da43b5875d0f29)) (q (w 0x194c13b8cf90f2b 0x498c5c981251396 0x41425c9c3490a7e 0x33e44108769122e) (w 0x2e1a5e4c2770522 0x10fc605c57509a6 0x18dc92b8bc90ca6 0x6dc45f4c0d83ce))))) (q (q (q (q (w 0x9dc1488bc91042 0x25fc67a41b78c76 0x1b44154830f0656 0x15d426984df0ce6) (w 0x1acc0db8653087e 0x207c09289cb181a 0x1c340cd86591726 0x6de1a481e70626)) (q (w 0x18ee0f3819b14be 0x6dc31d8193105d 0x26745f841b783ce 0x281c92a463b88de) (w 0x41445c3872d0946 0x1ab443e838b1042 0x22bc45386370a7e 0x21740f383130e1a))) (q (q (w 0x22b48d4819b036e 0x6de0f3819b036e 0x272e356838b1105 0x18dc9318b870eca) (w 0x79c189870d11be 0xc3c5dd4765836e 0x1f8621f87e094bf 0x220c6828be31816)) (q (w 0x32a447287650d5a 0x22ac46f92690692 0x18dc29f81b711ba 0x79c189870d0336) (w 0x4946e29254836f 0x1d962ce919c8627 0x44aa5c9c37f13cd 0x23625ddcc1b17f2)))) (q (q (q (w 0x2f2614a87e516ca 0x168c51785750fc2 0x66c0f38b931776 0xdfc4fc4b93836e) (w 0x3c4c3ce90509817 0x30561c08820981b 0x98411a81c50e11 0x1c3c1a5834d0f6e)) (q (w 0x1e8c7e7859f13b2 0x3c4c04382110f8a 0xe049258821080a 0x14fc2d48829024a) (w 0x11142f34c338cb2 0x168c5178575087e 0x3052619c6371866 0x3c4c3d1873520a2))) (q (q (w 0x49429f88bf11d6 0xa3c7d68820988f 0x38ce3f08277053e 0x2054410808722f1) (w 0x1f8413b829f051e 0x14fc6238e330c76 0xdfc4424c47824a 0xa7c8894e338d5a)) (q (w 0x168c51785750fc2 0x168c5178575188e 0x79c5c98c331776 0x43ea0cdc1b70336) (w 0x1c340db8b9386fe 0x7020cdc1e70336 0xa6c14a83ad11b2 0x38428041b78fc2)))))) (q (q (q (q (q (w 0x69480c41e7800e 0x111c222843f053e 0xa6e3568882834b 0x34320cdc19b1059) (w 0x79c4bd43ad8bc2 0x66e0cd883a83cf 0x19cc5f981e70da1 0x44820f3c4d309be)) (q (w 0x39e2280c8a70692 0x425427e85690ada 0x182c6178bf70946 0x43dc1a48c6f080a) (w 0xe3446cc53f13ee 0x3292619c19b1052 0x15b41a48c2f0946 0x21ac42e88690ad2))) (q (q (w 0x14fc4148c33249e 0xb0c34d4c338336 0x128c339875709be 0x495410782a901ae) (w 0x2694660832d0656 0x1fe43f787710e1e 0x232428083490d46 0x14fc46288c3114e)) (q (w 0x460a161c1250cb2 0x63c3fe4757a0ba 0x1d5e29f8756988f 0x5f4660c0872305) (w 0x38141e4850301e6 0x329425191670e5a 0xd243ab85690ada 0x4940b9819b0a7e)))) (q (q (q (w 0x20840f291808eaf 0x1b741a6859d0cf6 0x1fbc61785ef1516 0x1e7c4d284a31506) (w 0x10143058f13194a 0x22dc45885690ada 0x23643ab924d1166 0x16a461981250586)) (q (w 0x1b820f2c19b0a7e 0x22da161c32b0d06 0xb0c1a48683a372 0x1e8c4d2870f0fde) (w 0xe34512812524aa 0x28bc5e284a312ce 0x20b429f81e50b46 0x1a8c1c6887e83cb))) (q (q (w 0x1d5e32c92711192 0x13f450183bb08a1 0x30bc55284a30fde 0x43dc63788d988da) (w 0x14fc1c68c3393f2 0x49f481e4e798692 0x2e82774c9e718de 0x182c23686b50d72)) (q (w 0x2e86434886b10da 0x64c65487a920cd 0x49cc3818ba123ce 0x13941a487571cf2) (w 0x1d5e413853f0cb2 0x1fd451686b91a6d 0x131447288e121b2 0x1d5c46e88bd11c6))))) (q (q (q (q (w 0x7960cd853f03ca 0x1e7c5418a8b1829 0x15b465284a30a4e 0x10145fb90950ad2) (w 0x259c87b860b13a6 0x66c29f837f2496 0x1afc3df44c583ca 0x18fc55b83e503e2)) (q (w 0x1e9c3e887ef0b0a 0x11b42d4860b064e 0x43dc637834b069a 0xdfc61989f912ce) (w 0x2e865418a8a8eaf 0x14fc26287571051 0x4342262c1e50336 0x7960f284c506fe))) (q (q (w 0x131625183ff0e21 0x33d224ac4950b35 0x1dc40c58f6b0d6e 0x378c1c687a3103e) (w 0x259c42688af0946 0x14fc7759297170e 0x131235bc1e50d3e 0x32cc6528b770c12)) (q (w 0x15a42b688310a7e 0x66c0f2869f0d6e 0x6fc1848aa8898b 0xf2431c8cb10a06) (w 0x22bc7028cb30b42 0x15b4262834913ee 0x66c0f2869f0d6e 0xe348e444c59072)))) (q (q (q (w 0x259c34f88e917f6 0x1ea477c46b7864a 0x1c3435b88388e23 0x328a262c1e5098a) (w 0x32c41c091970376 0x32cc2d08639243e 0x1ade0d4856d0ad2 0x4a5a3abc4b5057d)) (q (w 0x66c1bf89670d6e 0x259a35bc4c503ca 0x1adc3868bfb86fe 0x79641681e5098a) (w 0x15a42b68f2f0d99 0x1ade0c39020898b 0x30ce18783f519ea 0x328e4628e3f1185))) (q (q (w 0x23fc42890df2515 0x4a5c9434e3f864a 0x199c2de4e798336 0x381465285db0792) (w 0x15a42b68eff898a 0x1efa73cc1e51cf2 0x1c3c92847bf87ca 0x263477c87b10f52)) (q (w 0x11ac3c94f179df2 0x26944c985270b12 0x332a7d6c7690ede 0x33d467c8dff03de) (w 0x10140e684c91f5a 0x1b8c37086110c26 0x16242618c6a8c23 0x1fdc4d289930a4e))))))) (q (q (w 0x10140e686110fde 0x41c2ce8e56839b 0x128c3fd84ff1672 0x20d45528c2f0fde) (w 0x20cc6c98325080a 0x7c43df46119052 0x1f4455b85851a6e 0x182c193846d0f4e)) (w 0x229c45988b1115a 0x7c61a4834b069a 0xc9e35985a90c22 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2765623197962278194735414654000535870265319471),(1,3173083187703512645638),(7,145141507874825),(18,118761685377159),(23,1008923428546789520),(26,5050852365374812762992500056113287),(28,4612122900030191558685),(50,71334740861516989502693515),(53,581900130816645208529855160458),(54,2810220604971159580451556195410905767842283658),(55,544755278406032920444406988938),(79,936862535503962271),(81,927837191354318991),(82,117659959279767),(97,53198934889708114599313542),(98,62871116281940435107168392),(106,25087350714439489479065606),(108,8117414157133615882380),(115,133605830647955),(127,212949565034410780403521675274),(135,9187568539678377894089),(137,4612203982417885093917),(142,1751932692720738310),(144,13577366650333239771184),(149,16644980950),(160,1094495670428459155),(163,981871590655615111),(164,981886983952629915),(165,123709286916303),(175,1094496219781808306),(186,240188175866838093827227697166),(203,85771571437601),(205,5111768931825248716213776148971579),(210,8892326051758547902609),(217,111234457600773039487164461),(219,616567590699987023428794720417),(220,222104838832168),(227,31131758528153741401669642),(230,12053212382064879391953836728041264523078175475500211262193682),(232,9187573052624927580329),(242,41875712506512215898716895048228642875),(243,338961617419128120056336216252524655026362),(248,2676407965341675309148843041891268496277872699),(249,17229111589060411413045254),(250,36271648864101102483046444),(254,13423141001),(268,8670987641972487217325),(270,1058458625931436205),(272,1062978718233223343),(282,3501628076212217737214886696519013108675723278),(283,386576056749472643801173466243810168381466),(290,29319845682389375690997777),(295,41875144472763757057525538908229812372),(300,94902890714776554564698127),(307,71335294263840300300902575),(333,119858982084698),(338,1080969475564880016),(339,864792845495992493),(341,11585118260682304167978),(343,18943669410322057190275958781503733807),(348,1099011913835569335),(353,7708093149182888012823166202634266),(355,47688366808428672603897123629693132814),(358,4612122915974116933661),(359,297140974715081595626671513649),(360,7707625170669437038695704552898632),(361,128150416794022560659816468),(364,66497856869826268782346380),(370,1121523863249158325),(372,73751411801025943633633427),(393,27808651527886044909617183),(394,7708107968796173888456230609363004),(401,136352328261805),(403,1526547414815269526152286525018656102751527805561269346363),(410,851278747542053002),(411,6973675491067398676618),(428,7084400972808057208860),(436,139101174472872),(438,1139544861915488429),(444,76473561092630749182853276),(445,1121523865061171383),(460,343045836670798948896526856833969919500302),(469,9187577545776375972001),(470,1121528812863414441),(472,216059672625224),(480,827042477460455760500823244872),(483,1085481323139809415),(485,972895730502123655),(491,4908912642396202648349303235002568),(507,2765572827530997958881061894186854947993550895),(509,15637487750),(515,12765628834200420605963),(516,7343049349592778218679346689310730),(517,57491484122092335728539755907505143818),(529,1053963823470985419),(531,1053957225595887754),(536,6368958884011645846577117779017768),(537,309514329630138465305336471574),(552,12322906976431257542726),(583,123709286916241),(584,132505379938449),(586,1013428676904353937),(597,972895731307430035),(606,1089992620221554834),(610,75264635322573860200186013),(613,309514329630138468605683433504),(621,76171514199765411257778348),(624,9187573055923462799541),(636,119310837670039),(640,63143441561285572802230976051382173755),(646,945838393240854617),(665,1058466873409667279),(700,1135030266232520860),(701,12987016787981636993041),(710,76473561110659443088392348),(727,37782879758955350617096239),(728,6775072554536878957512772387422222),(732,123154966519841),(733,8523418197380820164758),(736,574474002033400409435051335854),(740,136347026006119),(743,13577348635934797078569),(753,626472924476808986263375249577),(755,9150670557827942711496),(762,8377236837509392865375709563412527),(768,132505111175335),(770,9298140900131283918875),(780,33853944816845430664527916),(781,37480722275694266527842348),(787,2398346971400487747601),(791,1139541011611418792),(793,76171182140358783877128334),(794,9335151511563211866284),(795,1135030266232520905),(797,29319845682366284873023505),(804,139104932995265),(813,626470808782878213465190285513),(817,103916265373864),(821,9187573052623585460403),(829,37783396502000237560561704),(831,1085491220020125856),(832,1040455772629491847),(833,136354878455872),(842,9150688575525389566132),(843,1080977169931051089),(844,1135041812513841332),(856,15053083658781287170102),(859,1121520016233308193),(863,7708187196958688130282974519984208),(864,1020099166546597742856454406176),(883,16242229430),(890,1139544860908814445),(892,213856219643910),(893,8486466158039661658246),(894,216055242899462),(895,8634098644228005576842),(896,213308745809960),(897,21925134043909900487850247135544708002255414616123),(898,222652312666118),(899,224851335921670),(900,224853617901608),(901,3023169),(902,623995230714383416589069009102),(903,3547451),(904,15348200029416728420384),(908,3350797),(909,3481873),(910,3514641),(911,3547409),(912,9335174030111171870889),(913,7464503669214076229822394936188958),(915,3416349),(916,9335137998015349260457),(917,3023135),(921,3514655),(922,3547423),(923,14462787848422581518390),(924,747786512751789650465547075598),(925,8154325639884241059904),(926,6125540256393235927987932551790632),(927,990912328437547147),(928,3186987),(929,94907281256061970101428255),(931,3219811),(932,3219755),(933,3350827),(934,11843057419692470886414),(936,3481903),(938,34155991687194967395319822),(939,73450176591902205642440883),(940,309519165923789298674753200160),(941,3219787),(942,3383611),(943,32340979549718945017839630),(946,9298276039462697451619),(947,1013430327111753930),(952,3547457),(953,218258695880776),(954,279803768429039432424491483185),(955,222656742391880),(956,1090000867430719627),(957,3579064710499651502097),(958,224306009833544),(960,1472716112021020682),(961,1139534415280013472),(962,1121531013698519208),(964,3023183),(966,3481935),(967,3514703),(969,34457559077345613054541842),(970,794830952076856124832513220634),(973,2842945),(974,2842911),(976,3514715),(978,4685796233235572398658551666794634),(982,3023201),(983,9187577560622870315190),(985,11585118278274758623261),(988,2957607),(992,3023211),(993,32644945066125572801159182),(994,264948790484262715057731133471),(997,111526358554691710335696904),(998,972895731106144394),(999,837771247530205330),(1002,1139544862318485724),(1003,11806208973589243494429),(1006,36272091640008665385730100),(1007,12987052816778052313120),(1008,132505983885488),(1009,34156139261156903793066016),(1010,132504104632497),(1011,3449209),(1012,8264979067335235330075),(1013,9335146996416430424203),(1014,41875732783973988844894913459260096719),(1016,3416445),(1017,76473708761179823500034248),(1021,3383659),(1023,138553901154359),(1025,864786795631353905),(1030,136353804320784),(1059,126458199769116),(1067,279806791223248854758038175773),(1080,12322934001327489499206),(1082,8264925050529462878257),(1083,1080959577744744497),(1084,9150639005139001606187),(1088,15436791990),(1091,15436529779),(1099,136353804664890),(1108,133055269830720),(1117,136353804828750),(1123,133056343687246),(1126,136354073329754),(1128,16242229462),(1130,131956832125040),(1131,68612701957576669935296554),(1132,35893516913776679601333252806903717948),(1133,138553901891708),(1148,16644980966),(1149,136355548913776),(1158,827018908498896205596313862214),(1159,14832836817),(1160,113813011112078),(1161,16644882646),(1162,11142049619144025038865),(1163,3383583),(1164,2629919),(1165,1139544312226996437),(1166,1292568831210160160),(1167,10551947470165694996502),(1168,5801383230797183359292692140400662),(1169,6420237140058287759494),(1170,1058459725644046478),(1171,932357836364963985),(1172,1292568830941724704),(1173,1094503917638443206),(1174,1094492921112117382),(1175,3383599),(1176,12986944725439260139551),(1177,8486484160886587252763),(1178,83022926962826),(1179,29319845736439718850330655),(1180,8855148803293056737310),(1181,2629935),(1182,1058466873409683663),(1183,1117024664621293736),(1184,74962330121229603585056975),(1185,972895730972352647),(1186,111610229284998),(1187,34156139369243293977493518),(1188,977397681265098894),(1189,1035925232752582790),(1190,116562259992721),(1191,954876934080757899),(1192,9039999100585275711690),(1193,37783101309046414865981457),(1194,11806425149669892284448),(1195,8855419025868775497821),(1196,2482463),(1197,8855139778499468304443),(1198,792347517355601883927392223264),(1199,10551947470165694996494),(1200,86441775180659589822799886),(1201,16644489303),(1202,16644751542),(1203,16644882614),(1204,11142315338119512449038),(1205,1008911880251637793),(1206,1094477525801844870),(1207,11806479192865622130736),(1208,1135043461982617785),(1209,8855450584058294812829),(1210,118211527385238),(1211,126456052301854),(1212,14508844018487257410519054),(1213,837771247731761298),(1214,139104596893867),(1215,2629947),(1216,1139543212648366288),(1217,1040449725315334286),(1218,1013430323420307610),(1219,1044962122311065775),(1220,1139547611231568050),(1221,19647258394216945615552526),(1222,3121505),(1223,1085491219751624864),(1224,1121530463808848073),(1225,3514721),(1226,279803768724178326555694850080),(1227,1445708812874547232),(1228,1085491219751575712),(1229,2744623),(1230,1292586425543950368),(1231,3121473),(1232,120407060603014),(1233,102814874558598),(1234,3383643),(1235,2892123),(1236,2842939),(1237,3416379),(1238,2580767),(1239,707150362641645626),(1240,343044507442723926747875334920051576225823),(1241,29319845686888028321480733),(1242,26901698881742490174849064),(1243,1013431426891784399),(1244,1139534415280070816),(1245,1040449725382910154),(1246,986406530055225478),(1247,139103322218696),(1248,76472638732920062094139546),(1249,1094495120471548102),(1250,19647110820272602746191886),(1251,986406526565703831),(1252,120407194820742),(1253,119858512322650),(1254,76472860111866094232944800),(1255,138555109851260),(1256,1135043461982617789),(1257,136353267761230),(1258,117660630564928),(1259,117659959279646),(1260,3547439),(1261,138552827887740),(1262,139103053766856),(1263,40046583718555390090205528016789176351),(1264,136354475982944),(1265,213310893555784),(1266,136353804435486),(1267,136351656951838),(1268,990912324880752787),(1269,1139547611231617208),(1270,1589797059895312398),(1271,1589797059895279630),(1272,1589806406616612896),(1273,986407080079843475),(1274,136355683762240),(1275,136352328237120),(1276,136354475720800),(1277,98416693690502),(1278,1139547611231699122),(1279,1094504467595583658),(1280,19647258394225192422604814),(1281,3383631),(1282,2892111),(1283,3416411),(1284,968388282987126926),(1285,1139547611231748312),(1286,2744607),(1287,24181431293125797785845777),(1288,1139543210634641553),(1289,1085494517078286505),(1290,62871780463815627174445190),(1291,1013423729370775712),(1292,990912328639307915),(1293,1044962120432017583),(1294,1134992872366907451),(1295,8486340029205837258813),(1296,19647110820264355939139598),(1297,14508844000472858901004302),(1298,136354878177310),(1299,8486340030308973068315),(1300,132505715417264),(1301,72543814295617704243101838),(1302,3481969),(1303,133605831188693),(1304,1135030266030686301),(1305,129206173802669),(1306,1135039063399211180),(1307,1040445877024571527),(1308,94905289007684416478355482),(1309,11806208971939372072977),(1310,711647911263723535),(1311,70730204160228680669446282),(1312,34156139382775536758947882),(1313,109416679050661412314103857),(1314,1135037413930442924),(1315,9298244509318241452204),(1316,7084382987553988771984),(1317,3205006987011381251101328037863471),(1318,3121515),(1319,986406530055766216),(1320,118208171532426),(1321,98967926169768),(1322,1855518784631537696),(1323,9187582064219141841068),(1324,132506252378321),(1325,309519165923789295375412863002),(1326,932325396946477194),(1327,114857140314784724117061689),(1328,11142315338119445266446),(1329,19647258394225192691040270),(1330,37783101309053563100954672),(1331,936862532081139847),(1332,139104597278893),(1333,1116998272918487097),(1334,1445688469694529562),(1335,102261762416683),(1336,132505379938511),(1337,85222285721734),(1338,3121467),(1339,129207784136843),(1340,1058466322848465038),(1341,129207784038539),(1342,1139543212648317098),(1343,1139531116342493384),(1344,139100906021032),(1345,3481963),(1346,1418692713071067178),(1347,139104060407989),(1348,9335169527061367455956),(1349,109411771653779054783848495),(1350,3416427),(1351,851282596369686674),(1352,9335146996416699236506),(1353,139102986403949),(1354,1085497268072218825),(1355,1139543212782157992),(1356,9187564032779745624237),(1357,1085491220020134095),(1358,1058466323049865370),(1359,1139547609688088764),(1360,123708011454494),(1361,1080943079768596527),(1362,14020088508102268911676),(1363,10588913034053053702170),(1364,9298276039463032750258),(1365,1040445877025054862),(1366,8486470663288824971407),(1367,8486470663288824971398),(1368,116008879734918),(1369,1013428127551529110),(1370,1094495120404332698),(1371,13577366650333239574576),(1372,1040449725315760270),(1373,968390482010407111),(1374,1013431426891849943),(1375,133605831123122),(1376,7084252354570109820987),(1377,118211594215559),(1378,995413729243398294),(1379,995413729243439254),(1380,968388282987135177),(1381,139102785249468),(1382,123709622509772),(1383,7084401006900703273116),(1384,968389382498336903),(1385,116562259968199),(1386,68010194893611054520688790),(1387,136904298930380),(1388,119311240364231),(1389,7084387452663326171179),(1390,8154433776310325674119),(1391,9298280542513307254996),(1392,123709890977992),(1393,1013430876934234263),(1394,136903694032953),(1395,864792845495984296),(1396,9187577558973267247304),(1397,76473524289237686672859340),(1398,9335151511563212128460),(1399,71635164107590728847581198),(1400,1085491219147604166),(1401,123709555318944),(1402,614088989948012807706455433376),(1403,1013426478418329745),(1404,123709823721632),(1405,139104060407869),(1406,139104060383445),(1407,963886330949066886),(1408,977398780709625990),(1409,29319845722916825407553568),(1410,29319698112943136233275424),(1411,1094495120471548054),(1412,24181431311140196295327758),(1413,1094498968963555482),(1414,91819019985034),(1415,1058466322915647686),(1416,1121530462063894697),(1417,136905573990569),(1418,118211594494102),(1419,8154384215269987958920),(1420,118209782145162),(1421,32946327979816185804161037),(1422,1292586425544015904),(1423,120410617782426),(1424,1094498968359362743),(1425,27808651491856696322809878),(1426,309504657042854804172140847118),(1427,1013430876196315281),(1428,127007620407462),(1429,1121520016703504534),(1430,8634067138824709456076),(1431,130304812941480),(1432,11806479192865420607517),(1433,23879015370781403396653070),(1434,9298244509318241820880),(1435,34155733486843123370377230),(1436,13356005721448725102666),(1437,62871485216827956612153484),(1438,1121528813870252208),(1439,104576031414278396255133725),(1440,32342381650910976496230442),(1441,29319698112917294823981078),(1442,29319698112917294823981070),(1443,70730683825120790760251596),(1444,10551803340134145040406),(1445,64987548258139110620332170),(1446,86871888756769),(1447,62871522110316105037914252),(1448,1040449725517127830),(1449,12765709902292852490266),(1450,62871780463815627778539664),(1451,114363102093451),(1452,1562802403186245664),(1453,29319845736440270149648410),(1454,1139539913509396685),(1455,1139539913509298381),(1456,9335174031210079281335),(1457,13577312604388663763017),(1458,136902151184556),(1459,34156139369260889183739936),(1460,623993417178057513059625566343),(1461,1085494518957400233),(1462,1824026575072108616),(1463,1873550777474809888),(1464,8670987639222433071242),(1465,37782916774043986778587184),(1466,9187577559523492823249),(1467,76171292834334579537576138),(1468,837765199746654355),(1469,56221766037669437796352171),(1470,1058459725509836934),(1471,118761685926023),(1472,114363102478471),(1473,8634058125577939419334),(1474,309519165923820841466545766479),(1475,8486475169637500305608),(1476,8486479672687237652682),(1477,111225344855148633803726895),(1478,75264635363109005894017224),(1479,1121520017039089872),(1480,1562802403186180128),(1481,1884353),(1482,136901614297260),(1483,1121523315976634537),(1484,9187577560622870356153),(1485,1121523315976364201),(1486,1121529913046130869),(1487,65894353303314524758671559),(1488,128452353312709464285470767),(1489,73450914556265487358607560),(1490,8560329705974331457736),(1491,1040445877024596103),(1492,9335174031210683580598),(1493,1121530463808970968),(1494,936862535235461255),(1495,1139547611231781084),(1496,129758143275051),(1497,94904624852840169098043423),(1498,8671005660219488985293),(1499,1058469622188753101),(1500,76473745663680668939780263),(1501,41875732788927864769848761443279388888),(1502,1121529911972389045),(1503,12765561280205473407007),(1504,827043686533867342118183862342),(1505,74961665925842512922607814),(1506,9298276039463033012434),(1507,1013428677173059743),(1508,9187573055922455978161),(1509,75264118786712700272099528),(1510,73450951463264431780536494),(1511,1121528814004240556),(1512,29319845686895725909377038),(1513,240188175867049786649616834577),(1514,986403780672577675),(1515,69521536631065378811396296),(1516,8707921672962785788108),(1517,1842040971433844776),(1518,1139544312227045589),(1519,103915862720680),(1520,1085473625149415592),(1521,132503232192657),(1522,1139544861982859464),(1523,98416425255046),(1524,1040450275608510671),(1525,7969961829223145488518),(1526,1418702609883824188),(1527,1121528814205984976),(1528,10551893412126692425745),(1529,1121530462130938039),(1530,9298244509318241714380),(1531,4612172457219889520669),(1532,9187573055923462799573),(1533,16644882625),(1534,309519165813032273038830600224),(1535,104576695564619044209549341),(1536,1292595222710714416),(1537,1630433372470599754),(1538,5050916748228279694518374927663136),(1539,119861331779735),(1540,9003105606939157643476),(1541,136354475810912),(1542,2170445636063934492867615846031386),(1543,4206317070394803175430),(1544,1013430326641533073),(1545,123708816728209),(1546,1581102),(1547,134156726722611),(1548,34155069322960886986653713),(1549,76171514199766513923891408),(1550,5132046386646391757549858316468368),(1551,1040449724778430602),(1552,9187573047126564462797),(1553,1040449725516931207),(1554,9187573055923462873301),(1555,1085495618804547756),(1556,1855613346994094172),(1557,1950094376806318112),(1558,74054491540395679445123098),(1559,309519165923766794971811274812),(1560,66497856824778177679360139),(1561,53174170728336011982852746153208324155),(1562,4612208486017445355549),(1563,60147454136610015368790030),(1564,579425459663930110651060027592),(1565,940939013525403965817992208413),(1566,1292568831210225696),(1567,1139544860908806301),(1568,9298240006267967611082),(1569,76171182131347190535807180),(1570,118761684787223),(1571,79169199546399),(1572,76473450479738995181469900),(1573,1089990971021205705),(1574,13577366650333239771216),(1575,76473745650166570851860680),(1576,120960977616923),(1577,120960977551387),(1578,1022604971449958754996294475818),(1579,9335174027361318961352),(1580,75264524642109967228846280),(1581,118761685434451),(1582,34155991687204313848217632),(1583,12765709898993713274909),(1584,1139543212648267957),(1585,66498742345067554189582476),(1586,118211594018951),(1587,1062978719844114637),(1588,29319808829428677921341469),(1590,12765628834750780817487),(1591,136355146809450),(1592,139103053611165),(1593,76473450484245341574242449),(1594,136354476007629),(1595,9335169527061367455961),(1596,15385147571206445949020),(1597,118761684885575),(1598,8377170021389043374715695199281226),(1599,8929206035155875692742),(1600,1085494518957547718),(1601,1085494518957662409),(1602,1121523315976626377),(1603,8966203116541158547657),(1604,132506990485703),(1605,132506990485680),(1606,76171477315286115515269330),(1607,1094504467595583690),(1608,1139544311555875029),(1609,1044962120432017577),(1610,1139544311555596466),(1611,116008611299462),(1612,1139514621117661341),(1613,1085496717980950733),(1614,62871706699349633019265160),(1615,8892199941622528737425),(1616,716152614832693386),(1617,39881586467473179582635451739483267098),(1618,8523368657785053659340),(1619,37783211944482009621430304),(1620,37783396411922745173442592),(1621,8892371093253520957623),(1622,8966104026352293486731),(1623,134702188298408),(1624,127008761258150),(1625,73450951463264434129682638),(1626,1040450275608019079),(1627,9335137998014275797193),(1628,29319845686869884500394006),(1629,1139543212648243401),(1630,8929215044004330766538),(1631,1085491220020101280),(1632,100610615795727),(1633,8929264583050610270409),(1634,9298244509318174744777),(1635,120960977158219),(1636,837756402579759239),(1637,36272091640008663774887976),(1638,116008611340426),(1639,121510733349021),(1640,1040450275608092807),(1641,181974812164168),(1642,37782916796570231252451357),(1643,8560329705972183711912),(1644,1139544862318362829),(1645,1121523315238314134),(1646,9187523510829668040878),(1647,1085496717980852429),(1648,1121528812594897041),(1649,136903762043084),(1650,1121523315976560841),(1651,1040450275608289415),(1652,8560329705974532849870),(1653,5111783787408652635010875847721104),(1654,76171514204273961841959128),(1655,9298280542513911234761),(1656,8892389116998885998797),(1657,1139539913106604205),(1658,11806479192865622130720),(1659,1094495670428213395),(1660,11806479192865622065184),(1661,9187564043226314375342),(1662,1139547610493149365),(1663,616564265785070719723181252782),(1664,1135044011537080521),(1665,127006881423459),(1666,1121529912375042229),(1667,9187519004480590217388),(1668,616566986089566322167060824244),(1669,1139540462862180509),(1670,1121523865061089449),(1671,1121523315305275561),(1672,1139547611365474472),(1673,7084346957107501006992),(1674,1121520016703463627),(1675,623997044361407791259610415304),(1676,1139514621654532253),(1677,139100905865373),(1678,309514329630174497402702397472),(1679,9335174031209408135340),(1680,1094498968963309715),(1681,9335174031210750632136),(1682,5050916748228279694518374927654944),(1683,9298244509318174679241),(1684,1139539913509134509),(1685,130306826453197),(1686,9335174031209609765079),(1687,1008925627905630408),(1688,123159866687693),(1689,5132066197314388150353245138157755),(1690,986403230916870298),(1691,111225787599529900205940815),(1692,1121529911972421813),(1693,76473745654669618575777965),(1694,76473745663681218024734920),(1695,76473745663681217957617864),(1696,9187573052624927908041),(1697,75264598447103960252350638),(1698,819742003734659211),(1699,76473745663680668939780273),(1700,8634058125027780444298),(1701,1044962122311327951),(1702,1058466323519676623),(1703,8929237562002467578061),(1704,1058462474557808840),(1705,9335174029561080512725),(1706,134704336044232),(1707,932325396946477190),(1708,113809252556943),(1709,8523373161384681005198),(1710,1103511116020621519),(1711,8929215044004330725581),(1712,7674777891399758135430),(1713,1121530463204868153),(1714,34156139337730741036646417),(1715,986399382491603098),(1716,76473708765686172778922184),(1717,8929237561452778873033),(1718,114363102224523),(1719,1058470171206344843),(1720,1040445877025063113),(1721,8265136760399987286172),(1722,1842034374364004401),(1723,10551929453568162258958),(1724,34456489031063754745643026),(1725,113808983597131),(1726,819750800968704143),(1727,121510599155912),(1728,8855486620551492485288),(1729,1058460275534078091),(1730,1094493471136735379),(1731,1121529913046376658),(1732,9298244509318241714379),(1733,9187564043225576104141),(1734,1058460275534569670),(1735,76171514199766512648708300),(1736,1085485721589465289),(1737,1094493471136538771),(1738,75264598474127207284015278),(1739,1139543212648243404),(1740,1085495067505270953),(1741,8634058129426230091926),(1742,5132063720829772909830683879964879),(1743,27808651491856696255627278),(1744,121510196502728),(1745,37781330205429361757511722),(1746,34155991763778153507848224),(1747,34156139369260888915304480),(1748,1040455772629557383),(1749,1044962121035997319),(1750,1089990971155439762),(1751,8523368657784717525126),(1752,1040449725315375251),(1753,9150666051479267909830),(1754,9335169527061703000269),(1755,819752450638798982),(1756,130306356682952),(1757,1121530463137489065),(1758,1589832797848731696),(1759,34155991763778151293124625),(1760,936862535436583047),(1761,8966090515553747280019),(1762,1562782060006162458),(1763,8966104026902922125513),(1764,1139534415481405600),(1765,9335137988668561154249),(1766,1139547609419407541),(1767,76171514217785310546690228),(1768,134705007132872),(1769,9335174031760506552529),(1770,1139547610023592096),(1771,1121523865061171361),(1772,8892375600151817486536),(1773,264946977058585753522872246294),(1774,1121520016837714127),(1775,1121523315305357481),(1776,76473745654662473696542925),(1777,12765561280206010277917),(1778,74962367014719950362837190),(1779,116009685147786),(1780,972895730904776839),(1781,136353335009462),(1782,1094503917571096746),(1783,68010231737541454230691894),(1784,579421832554398342737652990090),(1785,14020088505352482938909),(1786,968387729405624455),(1787,309517654212968340240143351840),(1788,309519165923712737481087778833),(1789,1445681871819456526),(1790,1842004685268148230),(1791,114859759342597481028821024),(1792,37781330205425513064038426),(1793,1824007878944710662),(1794,123709890822301),(1795,1013428677374443677),(1796,1819489987075645487),(1797,100067437764751),(1798,8966158069548157419667),(1799,133605831155925),(1800,1094503917571219669),(1801,932356186829086859),(1802,981904030141407378),(1803,139102986346675),(1804,120960977551507),(1805,9187564045425740357849),(1806,1044962122311000233),(1807,74961702841851407526166688),(1808,1589821252104241226),(1809,29319845736440270149992480),(1810,1013430876330533009),(1811,8597119583838905966732),(1812,986402681496125579),(1813,129207784546474),(1814,73450914551754191149842636),(1815,1121529913046163637),(1816,1085497266528559277),(1817,123158255165536),(1818,10551947455322220896270),(1819,1040448076048335047),(1820,76473081472792229632860314),(1821,1008893188419747873),(1822,515045625707151570402731442310),(1823,39881586343669805999380072105186385967),(1824,968388282986668167),(1825,1139531116342476954),(1826,8080651300866537078923),(1827,1085481323207401670),(1828,313091682872998208164800610350533086134406),(1829,972895730300936330),(1830,8265082710607321956496),(1831,986407629500252314),(1832,19647258443765338347929626),(1833,8929206034601757237383),(1834,1094498968695120058),(1835,8966135548799832473746),(1836,130304208887976),(1837,14020088509751536091181),(1838,69521315270132644193656966),(1839,1094498968963571890),(1840,73450582456316567458594962),(1841,18438037404183536125165574),(1842,8523413684433464967302),(1843,11806208973588706598929),(1844,968391031765778567),(1845,67707557569739948162424879),(1846,69823804979450584575099014),(1847,37783138180027561815023688),(1848,1040450824424702118),(1849,986406529988247702),(1850,1040455773166624934),(1851,986402131404865678),(1852,343045005842471696253130633506328130068539),(1853,69823804979453883109982342),(1854,8855274904080005603375),(1855,1302582),(1856,977399330801049742),(1857,19647258394225192691089440),(1858,1630414672719790122),(1859,1044962121573064870),(1860,128107534688406),(1861,1053944579064422543),(1862,127008760782983),(1863,8523382168583801094294),(1864,1040450275608436886),(1865,119311173255368),(1866,96718677547955175890878481),(1867,117659959222411),(1868,1121528813870399654),(1869,8302030247448095752349),(1870,1040445877024710791),(1871,1040450824827379878),(1872,9335092956520846581959),(1873,1049465171377447046),(1874,1035947225669755014),(1875,1121528814205796553),(1876,927828394320977935),(1877,13577312602188029493265),(1878,136903762042976),(1879,1121528814205788361),(1880,1094495670428688586),(1881,138553095626845),(1882,7600896314770914394139),(1883,8855274911783164182555),(1884,12987070831177165439005),(1885,1085496717980573866),(1886,119861130215514),(1887,623989789920938291659305222299),(1888,12322934001327489499150),(1889,911186135677808726171221499951),(1890,1121530461661241528),(1891,7600923336362504347663),(1892,133055739748507),(1893,9298276039463032791218),(1894,69823804974949733793865862),(1895,1094503917571063974),(1896,1094503917638443174),(1897,995415378779332754),(1898,8633787863964255625246),(1899,1085495068646342832),(1900,8265123232005697019962),(1901,1860030631871332366),(1902,1139543212648366256),(1903,111234162421339913628229664),(1904,73450730012249808406995078),(1905,1121530463204679852),(1906,76170628652458287555674268),(1907,1139547611231781052),(1908,337599989571979008417827457585321146286139),(1909,1135028616763613340),(1910,7969961829223346978962),(1911,1067481219825541326),(1912,1139540462124204220),(1913,1058466873409249419),(1914,123709554303009),(1915,1085497268139139241),(1916,12987016787981905813536),(1917,1094498969366208720),(1918,1085466478122467473),(1919,41377150566335502281676800138623418525),(1920,1121528814205984944),(1921,8597223194671640666322),(1922,7490215850328657715346),(1923,1139547610761617589),(1924,8892393620597372297385),(1925,1085491220020134100),(1926,1139544862318485692),(1927,1139547610761887925),(1928,8043492043707663343646),(1929,12765628834750780792858),(1930,11585037196439035723823),(1931,1078501545526606738681798884933883383490746914030071242684292491640858),(1932,1139544860908757149),(1933,9187460452737296728210),(1934,1139544861982810317),(1935,131957033476281),(1936,13355929156955920621615),(1937,1094503917571219657),(1938,1085497267669303441),(1939,65894353330339971014918343),(1940,8892398125847945208020),(1941,571983915489858026226276548746),(1942,139104060145757),(1943,1121524415823773900),(1944,8043694749126906568850),(1945,972895730301067431),(1946,1013423729169260689),(1947,134704335896755),(1948,133605830058035),(1949,9298212923638247186507),(1950,8597218685024632193230),(1951,123709823844433),(1952,8892344068353730928655),(1953,623997044324487282064853745838),(1954,1121514518809747640),(1955,8855364996965891448886),(1956,1013428127618662560),(1957,1581110),(1958,8892375602350840471697),(1959,126456320155706),(1960,1058466322848104590),(1961,594281949061138231189199208507),(1962,9150666051479267508390),(1963,9150598488137800417440),(1964,8707921672960638042284),(1965,8265069165717538734161),(1966,9187491979034602627275),(1967,8671005660219421343883),(1968,12765628834200420999194),(1969,13355924648408021327914),(1970,9298244509318241714317),(1971,819742004003135622),(1972,1562817797959680060),(1973,37783211917454912755327005),(1974,9335169527061702738093),(1975,1013431426757615773),(1976,963879732268687506),(1977,623997044361407791259945992392),(1978,1099011914909573335),(1979,1094495120471548039),(1980,86744375574962615928217629),(1981,75263934283211826116313222),(1982,1044962121572728967),(1983,136903225057464),(1984,8855148803289835233310),(1985,9298280542513306992820),(1986,1094495120404078731),(1987,1302586),(1988,1302574),(1989,75264635255001721230229672),(1990,10551929462364255281166),(1991,981870484633411611),(1992,38884340828257813667862648739894386702),(1993,86446239585456102966550542),(1994,75264524642109965081100456),(1995,1139547611231748280),(1996,8265123242997524987979),(1997,117659959279639),(1998,134702590951592),(1999,711654509138894875),(2000,6862891406993494630427),(2001,225322920576877649162462814222),(2002,38219483530618670629929661365341126678),(2003,24181431311148993462222862),(2004,225322920576877649162462814225),(2005,85768014356507),(2007,1085494517682217105),(2008,1094495120403939478),(2009,1094502817254269082),(2010,1094495120404390089),(2011,1139544311555645621),(2012,11806425149670160719904),(2013,1621361843598065703),(2014,8265069139324829949967),(2015,23878388113937700028153887),(2016,10588994098295986184221),(2017,41875225666782005104206695762565955729),(2018,2398328957001978265617),(2019,1080969473349263407),(2020,792357796103220073476047437872),(2021,8855301948225745174700),(2022,972895731106341011),(2023,27808651491857247890653210),(2025,86441553675605619815735313),(2026,264946673646399610962649014289),(2028,1837537373954220104),(2029,14020088512500382269497),(2030,106390084321065885076029457),(2031,70126220951324129169359015),(2032,136355683876942),(2033,1058466322915647623),(2034,1085487920612253835),(2035,1121530463808970936),(2036,1139539912234213546),(2037,1085496716705767594),(2038,1085496717511073962),(2039,48663876447975390342250552),(2040,1013428674152865937),(2041,13577312602188029632529),(2042,8966135553199758000274),(2043,7708172341677700124820318760296474),(2044,34457669766817254902169618),(2045,9187573055923462873297),(2046,18136064199188363872485390),(2047,1121529912375124149),(2048,1751930493697449994),(2049,9335137990317962666160),(2050,1013430876934668495),(2051,1139534415548350624),(2052,1121528813467541680),(2053,1121528813467697312),(2054,1139547611231649980),(2055,86742825904327642453377050),(2056,1121528814205984849),(2057,864792845495935144),(2059,1085489020795486384),(2061,17833574498879822037737478),(2062,9187564039926302974112),(2063,9187491980133442781341),(2064,1121520016233332893),(2065,1139543212782420168),(2066,9335174032310597722319),(2067,9335174031210683621558),(2068,1085497268072161446),(2069,1823983689688825871),(2070,950361788171845811),(2071,1139544311153205436),(2072,1099011915513651410),(2073,1139543212648169648),(2074,1085491220019675281),(2075,1292559484488859662),(2076,8458542304514273450104985848602655),(2077,8670987648569691422859),(2079,129206173704365),(2080,9335174031207529119901),(2081,626472924366146514227314466984),(2082,1139544311555612853),(2083,9335147005214604058805),(2084,8855491110951476633678),(2085,1085494517279621265),(2086,13577348635934797013040),(2087,14351832623166603354135),(2088,86441553765684210439553055),(2089,9187564045975429062868),(2090,309514329630174494103362068497),(2092,14206428078128464511811598),(2093,19646963250823611354791942),(2094,2709859082141576602229800572827441610321518639),(2095,14020088509750865256508),(2096,14942272553111431372815),(2097,9187573048225874731192),(2098,1121528813870096557),(2100,9187577550176570228920),(2101,1121528812259319953),(2102,136351656190009),(2103,10551893420373096783894),(2104,76473745663672971553325268),(2105,9335110971468507898056),(2106,111230030706451772110012464),(2107,874058210368691508877979942944),(2108,23878683284360327426474001),(2110,7600923328665922953231),(2111,279807093454708262015361998880),(2112,34155991763780352463994912),(2113,104576695564622343550132250),(2114,9298140877039728304144),(2115,9298239962829606625341),(2116,264946977058585738679398146062),(2117,15975290212992829071374),(2118,10588994084000590200861),(2119,8043708243427744768027),(2121,1059696320886729280101571313679),(2122,136351656935452),(2123,1121528813870317752),(2124,39880734527046500988218038830977089672),(2125,9298275991627162460221),(2126,981886983952621703),(2127,5111761465191399221044627149946906),(2128,8707655931444491026493),(2129,1139547609419653304),(2130,264946673867810079443064709137),(2131,1085494517749383337),(2132,131956831314032),(2133,9335174031210683146397),(2135,7600761173241754034209),(2136,9298244509318241558704),(2137,9298212975316300472413),(2138,9003105606937009922230),(2139,1945623766286172220),(2140,5050916749743348250800121921994896),(2141,1121529913448792245),(2142,864778000343506977),(2143,8043645193034236928064),(2144,9335174030110903369933),(2145,1562817797959811164),(2146,128105185681579),(2147,309517351944682983435171766286),(2148,34156102417216046910119953),(2149,5801348558803643731001742065000480),(2150,5801308950768048777645503533146144),(2151,3579078221848289452046),(2152,136354073067610),(2153,9335174025712856735933),(2154,7600896314764337471503),(2155,614090803558139169737283010694),(2156,326709956585018334067782743625183737274427),(2157,6369300612288459074867893543829551),(2158,747786513489713412628992614414),(2159,8855491099955487432747),(2160,41875550224941885146564326238527291406),(2161,138555109589116),(2162,7464550726654371997607293113458718),(2163,128658296430698),(2164,136351925583930),(2165,8855473062466562695215),(2166,126458468679770),(2167,5801348568476083368658189708288032),(2168,105559626096671),(2169,86867928686625),(2170,130874263681543533949739040),(2171,136355549462640),(2172,1884215),(2173,1884342),(2174,2031830),(2175,86871888371745),(2176,9150566947541339070491),(2178,1094503917571096749),(2179,9298086840441269624910),(2180,113252852031503),(2181,5801393130689613225708247631265823),(2182,131947905556559),(2183,131955220553809),(2184,12987588805058301231136),(2185,123155906691105),(2186,1884247),(2187,136353804419100),(2188,8043708236831480209423),(2189,9298240005716868702286),(2190,1982551),(2191,136355549724784),(2192,940910601039015841510602686524),(2193,56826155070416369027793036),(2194,76473450479738993235148974),(2195,5801279234161443803717103689916438),(2196,8117414155483744403483),(2198,136354878406714),(2199,708167595791243854139286085654),(2201,8117553796212875042955),(2202,136349106462736),(2203,5111781306086415285293226949607455),(2204,9298212957725321977899),(2205,1040450275608486038),(2206,1058470170803527819),(2207,5801308950768048777592174132060182),(2208,1040450275608436759),(2209,74961665925842512922607687),(2210,76171219020334484220641449),(2211,9298244509318174482601),(2212,596757829619378413292138127536),(2213,113257281757265),(2214,8043618171433854951451),(2215,34564106502593652944883161886815764614),(2216,12322888955985366671374),(2217,111527207249060129654824974),(2218,279805884750195533073965260814),(2219,1035937327380496551),(2220,86446239585456102966550550),(2221,9039945046393288827087),(2222,1040455771018895529),(2223,117658348314654),(2224,128658297241706),(2225,1085484072322023566),(2226,8855139796093801996316),(2228,136354878668890),(2229,8966104026349407748235),(2230,136355146186855),(2231,12322861933837510909966),(2232,8043483056850581823504),(2233,12803121364321205714976),(2234,8633778846318163615771),(2235,8634085101539662078048),(2237,594281947880267333963476230187),(2241,1499182),(2242,85770296074299),(2243,76170370064718250629636177),(2244,1884281),(2245,8377239354492949303023205873852442),(2246,73450730016758360065032392),(2247,6272586617478584557643),(2248,11584825526706189361181),(2249,11585118260681968443421),(2250,264943046905883795369207521306),(2252,76171219020334487509303500),(2253,5801308944722386652897029327806496),(2255,981871590654828571),(2256,104576031414278396255363101),(2257,708171221535739103332985470998),(2258,28685337363686463058566479623387419489593129648142),(2259,18943669410329915909079727572120764447),(2260,105563720261665),(2261,1058466873409659027),(2262,76171182131347190535807123),(2263,986399382491603083),(2264,100949475383920686996774982),(2265,1499200),(2266,299615645240530850851462701088),(2267,36574175408367542557073440),(2269,71032730817082911062605962),(2270,10552519427318371049494),(2271,16118755655907327603714118371521060874),(2272,911220587444230069240163860512),(2273,1139544310817661106),(2274,8265069192108837552161),(2275,1139531116342124698),(2276,8486367051903113371681),(2277,856725237389638869256136818714),(2278,6369290704535133481679323430084634),(2279,2031846),(2280,91282533105685083189534734),(2281,37783396411922745173434400),(2283,9262120979),(2284,91277847339953085911261215),(2286,11806713413031996907552),(2287,1085484072322023622),(2288,8486466158036507517062),(2289,856725236946700783730016108570),(2291,1032515439619671655611617468447),(2292,8670956116774760267930),(2293,2170378777931900061016850704842769),(2294,85766269542459),(2295,8929206034605582499975),(2296,1139544861915750605),(2297,330794342172799683370721218246018749218966),(2298,936862535571259531),(2299,616567590663134072626495529160),(2300,1139534415280079048),(2301,1094498968694874259),(2302,8634067138824709456011),(2304,777488611213829415970521333810),(2305,8560329700476840362167),(2306,8560329700476840386743),(2307,8892371093803612315831),(2308,8117553796213143863435),(2309,8302021239699354034383),(2310,8966158070098450620623),(2311,8302021240799134081227),(2312,8670983143871089336523),(2313,76473524289237686672826575),(2314,9335147004664445804751),(2315,1040449725517127703),(2316,72846304000435343800713398),(2317,1531950),(2318,70730683838633239379574991),(2320,1013430327178821832),(2321,8966171583096624423118),(2322,309519165923766788923356061713),(2323,114852565058373786924490781),(2324,73450766923757856256327884),(2325,616564265231213465769741877280),(2326,75264635376617605148704950),(2327,75264524642109967430238414),(2328,255035295351214087569393664032),(2329,7707939643711617683618049972248634),(2330,1135009371148263485),(2331,616567590700005037278085365960),(2332,76473745663669672883962017),(2333,69823804979453883109859462),(2334,70730204160229230425260170),(2335,972895731106586825),(2336,1661864000654606384),(2337,30908242657111673064529238687224348704),(2338,73450877631245545411035336),(2340,1058470171273437386),(2341,136355146899562),(2342,5111761502069282085085689812615227),(2343,4868357726708844398926162876129310),(2345,702640711069343775),(2346,12765561280206010277919),(2347,136354878570574),(2348,27808651527885493341773846),(2350,126456723587136),(2354,128658296979562),(2355,8634085138372831223839),(2356,8043645194133748531233),(2357,123158188507169),(2358,8265069192107898028065),(2360,2810220604971565293022556490985457727170003003),(2361,326709956706777189055988631770224998973499),(2362,7018307999974621793804271076630587),(2363,15237492540627860709402),(2364,188590803732888193926174913218836031090370024395202592),(2367,15201198049373897588796),(2369,8043492070646436339745),(2370,23021338346299163685281175832518646995807491285025),(2373,309517351981630540618521722909),(2374,539789009847558724564185210922),(2375,12766200791903456845850),(2376,2609483946356714794969506681243885157214453792),(2377,1508759207657799712),(2379,623995230714383414939600142492),(2380,2810224689523265964437254589957076358163325084),(2382,309517351981630540618521763869)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73438780cf0655 0x64c3d1872d123e 0x21ac93a812523ce 0x139446c88b30cb2) (w 0x64c3ca8f16839b 0x23fc4588869024a 0xeec68146118cb2 0x28b422885ef1a6e)) (q (w 0x1fbc3fa8a030ff6 0x1014552860b08da 0x7360e686108f7f 0x7c4193927324e2) (w 0x13942d48e790e1a 0x1acc0cd86590a7e 0x1ab443f432783ca 0xe3487d46119182))) (q (q (w 0x495246cc3270fef 0x2ba425186791ed2 0x14fc775924f1796 0xcac79c925498d7) (w 0x1fbc092870f134a 0x1406280885f0ff2 0x269438787ef0585 0x49d409282c38f46)) (q (w 0x3843e74d0390d6 0x13fc7a286771cf3 0x340e6178d029e2f 0x21a409282c324a9) (w 0x140478b84a31a06 0x14fc2d18c6b1c0a 0x794193819b064a 0x19e47b542c391b2)))) (q (q (q (w 0x21145e58ae90946 0x30cc36645019dd6 0x1adc48f4c338da2 0x13fc27e80f307d6) (w 0x1cd44d292550946 0x19e437087f90fde 0x14047028c330d6f 0x229c42f81250f2a)) (q (w 0x794193819b0a7e 0x30b4574450191b2 0x14fc7758f9f1796 0x21ac7f98800985b) (w 0x40845168125034e 0x171c1fa876d0f2a 0x4082619c6cd1866 0x3d141f5830f1fde))) (q (q (w 0xffc6204c6b89fa 0x31ac25186670a4e 0x19e437087ef134a 0x30ce702853f1866) (w 0x31ae810818724b1 0x3cf41fa80f30946 0x1adc3664d039d12 0x3814619885d1a06)) (q (w 0x14fc1618501185a 0x23640f283270336 0x182c8618f128587 0x3cc1f58c6a8a03) (w 0x2f6235bc4ff09fa 0x1ade42e86b70cce 0x13fa619c0a300ad 0x26946144c6b8602))))) (q (q (q (q (w 0x31ac25185290d6e 0x1b5433c85011162 0x381443e8d030d9a 0x210c09286ad0ada) (w 0x229c459885d115e 0x23641618349069e 0xc9c0f2819b0a7e 0x13940e692728587)) (q (w 0x199c62041cd8d66 0x137c2ba8439170e 0x236441481cd0c6e 0x66c0f283270586) (w 0xc9c0f28ae90a7e 0x7360cd82c30c6e 0x26943d390f11df1 0x2e1c29f84a324aa))) (q (q (w 0x22b40cd88b30c6e 0x20a40e6834910ba 0x73619382c311b2 0xf247bf86670b81) (w 0xe0c0e642c38bb6 0x328c5258f52864f 0x3e7c29f83811042 0x182c5d0879e8b83)) (q (w 0xd3c71f884f1e26 0x4a5c7cf85c11946 0x2084193819b0a7e 0x166a2e0c1cd0702) (w 0x38142628ca50586 0x17042b4856d0352 0xb0e0f281cd0702 0x1cb4262c9ab2071)))) (q (q (q (w 0x10fc2238e268b83 0x1b342da866e8d6f 0x2a2c3e0872291b3 0x21ac43288690c16) (w 0x1c3c3a186708e47 0x3c4c3e287a30b3a 0x20cc3a1c125080a 0x1c8e36688290e46)) (q (w 0x1e8c38782f51765 0x14047898d9f1116 0x20cc0438125080a 0x1c8c33c8829103e) (w 0x14fc1c0882106fe 0x1f0676a886a8e47 0x66c161870d0e45 0xb0e19381e5039a))) (q (q (w 0x19bc338831d0ead 0x213a391cbf30da2 0xd3c42288510a02 0x1d5e29f8f9f185a) (w 0xe043e2c0871041 0x1e8c39a817d0c22 0x3cc4bb9255024a 0x3c5c4ba83190946)) (q (w 0x6a4702859b1efe 0x168c39186790eae 0x7940e683250a7e 0x5f60cd82c3064e) (w 0xfd43abc1a92041 0x2e865c686cd1dd6 0xb0c19391851859 0x448a5f9c19b03ca)))))) (q (q (q (q (q (w 0x42745b2806b06d6 0x12d4333810b000a 0xfac4ba831909fa 0x6a4702859b1efe) (w 0x5f45d0868917e6 0x7940e6819b064a 0x4952035c2c3064e 0x5f642f90492186)) (q (w 0x222a18cc37f12ed 0x14045b2c8f70d5a 0xc64092837f24ca 0x128c33385fd02fa) (w 0x5f65748679170e 0x5f218cc6ad1009 0x79c1dc84450872 0xc9c161806b0c6e))) (q (q (w 0x7340cd83250a7e 0x236427e406b83ca 0x66e26984df02fb 0x180a035c06b1059) (w 0x1ac41d41cd8416 0x64c5c88bbe80d7 0x25bc08d879483cb 0x41b413b8349103a)) (q (w 0x14fc1c6901713ee 0x1e54305917483cf 0xa04836839b16e6 0x49341c68e3f0692) (w 0x14fc1c7882103ce 0x4a5c41485170b1e 0x4a1493c41e780d6 0x3ba2161c5811052)))) (q (q (q (w 0x49341a4905d2306 0x145c29f81e70586 0x20b403592971052 0x179a0f3c06b1ede) (w 0x259a161c5150a2e 0x140628b8327871a 0x460a5b9c18b1039 0x2dcc67c8b918502)) (q (w 0x3e7c3ca8967144a 0x20d434183490a02 0x111441685170586 0x163c26c853f0afa) (w 0x1ac7b781e700d6 0xb0e1bf89d283cf 0xe0441083830001 0x2384108928c8003))) (q (q (w 0x14fc94b82c30002 0x1ac1c088210a2e 0x79c7b78bfb03ce 0x49ca000c06b0a2e) (w 0x18dc29141e78e06 0xb0e000806b09b2 0x49fa280d17711d9 0x7c60f888330bea)) (q (w 0x3e222c7d0d911b9 0x20a40f3858f03e2 0x1c3416186b31836 0x196429f84e50b52) (w 0x13642ba843f0a0e 0x2dba0f8c00100d6 0x163e42f91c523ce 0x1fda381c2270c05))))) (q (q (q (q (w 0x163c453479583e2 0x21a22c7c8bf117a 0x9dc80b47f798da 0x163c41791a92522) (w 0x163c0f3853f0a0e 0x196429f84e50f2a 0x13642ba843f0a0e 0x10c20f3c06b0002)) (q (w 0x8e40e6832905da 0x1fc467a86e303de 0x1ec43d487710e1e 0x11141a485871606) (w 0x73629f85070872 0x1ab4410838b10f9 0x22ac42e88af20a2 0x161c3d88735039a))) (q (q (w 0x1e542c7882f2352 0x196429f81f103ce 0x136400085750a0e 0x140454541cd80d6) (w 0x23ac1c08c1b1042 0x79c71988e883cf 0x2efc3cf8a831816 0x101429f838310ca)) (q (w 0x10fc46e88bf11d6 0x2a2a0f3c4d90aea 0x1e9c3fd88330c16 0x20020f8c46d0b0a) (w 0x280c202895f22de 0x1ec43d392650e6a 0x20842c3837f1d52 0x306c0d283812226)))) (q (q (q (w 0x20d20d2c43f0a7e 0x6941c0882103e2 0x141c29f83831052 0x79c26c85750af2) (w 0x1ac00082c3105a 0x11b4471406b839a 0x82c7d441a5917a 0x43868b9283cf)) (q (w 0x23fa000c1cd00d6 0x101459c406ba4ea 0x23748288864839b 0xa6e14d88de83e3) (w 0x2efa000c0011075 0x26fa161c19316b2 0x166c0c085030792 0x20641a390788b1f))) (q (q (w 0x20c434f885310f2 0x163c34183251042 0x20a42cd81870342 0x2964000856f071e) (w 0x31ba2c7c0010ace 0x41c1fbd0d107ee 0x128c41085031f8e 0xc9c652838f0792)) (q (w 0xfda341c1a11052 0x128c4148f891f8e 0xfac4ba84fd020e 0x163c341859b091e) (w 0x26fc2b3856b0a7e 0x2dc1fe43f78002 0x2de82585d70792 0x1a7c4728f131201))))))) (q (q (q (q (q (q (w 0x26ac5038751234a 0x21c7c9872d0e62 0xbac1c58f8f1042 0x20a405b8967144a) (w 0x26640c38a59035a 0x170c7999218816f 0x1a0e2eb83c90b1f 0x159c32c853f016d)) (q (w 0xfdc000856f137e 0x22f492c885e816f 0x31bc6ed89e68f2b 0xd1c7dc487da1a2) (w 0x20f442e886b0ee2 0x3e7c29492590f46 0x21f41c58821105a 0x128c28180f30f2a))) (q (q (w 0x23d243ecca50792 0x41448c14b59a2da 0x3c4c3d1873516df 0x3e3c5ac916912ce) (w 0x21f643e8829144a 0x21f40c384951699 0x15ac29f83f7016e 0x42b789bf0ace)) (q (w 0x42548d08c6e816f 0x27e21fbc9a521a2 0x43dc84a8c6f10ae 0x46c1a38fce892b) (w 0x23ac4258f990422 0x3be463e87a690af 0x43dc63789f9080a 0x2e86351883890fb)))) (q (q (q (w 0x30a61c68bf39046 0x215e45688572305 0xd1c52a4c2d93f2 0x42544fb83f720da) (w 0x14a487a87a287ef 0x193a52acf9f064a 0x15dc2da86e5087e 0xc1c8e186770ce6)) (q (w 0x2952635c4ff09fa 0xe2c4108c6b0946 0x42f429f882907ee 0x43421fbc53f185a) (w 0x28442bb84d318d6 0x3e3c31d880f13be 0x23844318199068e 0x22f4455884911ba))) (q (q (w 0x1fca1fbc53f07ee 0x32442bb83b3087e 0x2dc00083f70b46 0x269494743f79852) (w 0x215c88889df8f4e 0x219224acf9f092a 0x42f4456884b0316 0x215c24a882890af)) (q (w 0xa048c190d0892b 0x2374471846d1366 0x125445e88ab1092 0x30a405b853f07ee) (w 0x495c90389d287ef 0x1a0c638449598e2 0x395c07086769367 0x469c4104a5589fe))))) (q (q (q (q (w 0x1a7c3518c2d8716 0x23c44fc88eb10ca 0x101423381e498d7 0x259c4fb8c6f1366) (w 0x1fda636c53f13ce 0x1e9c39a89a520a2 0x128c23385890f62 0x15cc29f8ca51366)) (q (w 0x4946064c7d8ae2 0x208463e8a2516b2 0x14fc6358c6d0716 0x30a41fb84950cb2) (w 0x23a224ac001016e 0x31c434f84971366 0x12544b591a911e2 0xfdc61480b70002))) (q (q (w 0x45046ed4495905a 0x22fc475886518e2 0x450463844978a7e 0x1fda3cac53f0f2a) (w 0x1e548b987f7a4aa 0x15c465284a3092e 0x125e29f80010ae6 0x1a7c474887111ed)) (q (w 0x140c3c683bb121a 0x376c78980f30f3e 0x28945ac8125080a 0x49ac29f849724ae) (w 0x12541fb8c29016e 0x28b45c891c087ef 0x1ec43d590d10ee2 0x238c934846d1df2)))) (q (q (q (w 0x22f447288ab11ba 0x2dc614849507ee 0x300c54a40b78a7e 0x119c5418c711906) (w 0x101478981e50f3e 0x49429f89f718de 0x20848d3883287ef 0xee41c68e6c892b)) (q (w 0x33442228c91071e 0x496224bccb30b42 0xf24251850301e6 0xc9a3cac81f194a) (w 0xc9e05b8001092e 0x111464887950771 0x429f8cb30b42 0x125e05b8327239e))) (q (q (w 0x20ba3cac61d1915 0x32442bb490d8ade 0x26ce65985a1088a 0x35ca24bc4971059) (w 0x4241e54b918766 0xfd41f5892a8797 0x300e4d9859b137e 0x26fc478869f11d1)) (q (w 0x25d40838966981b 0x123c5a681870b36 0x30341da8b910b36 0x61c05b80011806) (w 0x2de000890d092e 0x46a2601c5b9104d 0x2de24b80b7064e 0x168c33882fd2459)))))) (q (q (q (q (q (w 0x27ac4df85db1d12 0xc82193c6850d9a 0x25ec8e1858d05ba 0x1a1458989eb071a) (w 0x30cc00544979b26 0xc84673838b0d6e 0x9244be8447035e 0x15dc2c682dd06ea)) (q (w 0x2c4c0be84b509a6 0x1a1436689eb0846 0x2dc19384970292 0x21a20a4c3250002) (w 0x3e44431885f1496 0x20841248b4f1d52 0xd041c58375035e 0x25ec16a843f088e))) (q (q (w 0x12d42bb858d0552 0x168c5c38c910ce2 0x2c4c4f5853f0292 0xc9c5c884970d0a) (w 0x215c1928001016e 0x2dc1938325092e 0x12d43e741498002 0x3a242d18f3d0ce2)) (q (w 0xc940a48c710bb6 0x2dc34286cd13d6 0x1a145cc41498002 0x1e8c1a38c2a892f) (w 0x4964294883d10ba 0x30f45a446b79f3e 0x22ac4248863068e 0x3cc0c381810d6e)))) (q (q (q (w 0x26fc1fa8e891baa 0xc3c34286cd0a7e 0x28cc1ba46b793d6 0x2e442c68da105ba) (w 0x27ac34283250d6e 0x317235bc4d30946 0x1f3e45688ed1eb6 0x1f3c5b290810c21)) (q (w 0x59c02d8fc71806 0x2c1b882df025e 0x41441081810642 0x125c187838f020e) (w 0x49644324167896a 0x496440f497b91ba 0x272c4104a4b81e6 0x22ac47188df132a))) (q (q (w 0xc3c4bd8a4b117a 0x1ab4442497b81e6 0x59c935897a932b 0x15bc63885df1d12) (w 0x125c79e84a30d6e 0x2c4c4f5853f0292 0x2dc34286cd0b8e 0x1c2c76140b78002)) (q (w 0x1d0c4f3414992aa 0x14fc868924b13a6 0xe0c1bf83811042 0x8445a04167816e) (w 0x1ade65285a2892f 0x2da3a1cc8312cd 0x1f943f0497b8706 0x59c346868b0772))))) (q (q (q (q (w 0x219a3f2c0b70002 0x84420284970b62 0x1e3486590cd02f2 0x1e8c3cf89d90e6a) (w 0x3aa41928f9f0a52 0x168c52a84a3105a 0x266434181870356 0x25ec3f28b9114b2)) (q (w 0x20840b3868b0a7e 0xc9405b80010702 0x125c1bf80b6892f 0x42540c689e6892f) (w 0x43444fc89d310fa 0x429f89bf06fe 0x6364bd8497016e 0x114a2d8c6b714a9))) (q (q (w 0x2a2c043825d0c7a 0x10141c088210422 0x492c4e989e721ee 0x1e7c4ec878d1506) (w 0x20b47cf85290f46 0xecc19285b10946 0x125c4bd818d06fe 0x59c34580b70a7e)) (q (w 0x1f14760418d8002 0x279c87b84050702 0x1e7c3c68c0b2496 0x1d0c4e9882d0fee) (w 0x16c425186670706 0x1a2c19280b70a7e 0x63463885730ade 0x2dc1bf81670002)))) (q (q (q (w 0x140c0138e6482cf 0x16840c6c3c91962 0x26fc2d8c967092f 0x405b81670702) (w 0x18f44d989668c7b 0xee231ec00102ce 0x18f42b985710b62 0x59c00080b70702)) (q (w 0xcaa0b3c0b706fe 0x1e041e0463d9f3e 0x114409481271d82 0x21a48f1869f080a) (w 0x13f2341c46d10da 0x176c2da83b909a6 0xdb477385a3088a 0x1c8c18e81c106d2))) (q (q (w 0x1a144f586cd1626 0x419280b702ce 0x59e28a89be816f 0x229a1b4cc691089) (w 0x2e4429146b7a15e 0x405b816709b2 0x1d0e000890d0e47 0x259c4e983f713cd)) (q (w 0x170a1fbc38f0716 0xfb4641827711ae 0x243c638901707f2 0x31bc4e98211080a) (w 0xb0a3c0c82112ce 0x217c8df895f0082 0x1ec439a84e5114e 0x128c65540418b0e)))))))) (q (q (q (q (q (q (q (w 0x10482887f7144a 0x1ec43d38735134a 0x14fc63891a90b0e 0xe3417588210a0e) (w 0x43a183f70f02 0x365c4168723016e 0x2dc00087230ae6 0x23fc1408c688083)) (q (w 0x22ca1fbc8b1109e 0x49c37e47e592b6 0x3c4c00a877f0252 0x280c4d288710782) (w 0x11b459b85850f4e 0x274c87b85a9080a 0x473a00ac96718de 0x1a0c03541279436))) (q (q (w 0x1cd450189a520a2 0x43cc2c387b10f4e 0x1ae29f84e5071a 0x101459b838d1d8d) (w 0x208403588b11166 0xfb400a8829024e 0x139429183db07f2 0x2dc26c85070a7e)) (q (w 0x4391856f0082 0x3c8c8e740418e86 0x2dc02084d90a46 0x20b400087230ade) (w 0x2dc0b3882e8083 0xdfc3c0406b8002 0x439180b70702 0xdfc00a41278082)))) (q (q (q (w 0x1c8c63883db024e 0x2dc283853f09ca 0x5603580010082 0x1c8c6388f2317f5) (w 0x10405b8001002a 0x92480b4015905a 0x168c4fe82d706ea 0x1a142c6832517de)) (q (w 0x15dc222843f0002 0x2dc00a851709b2 0x17d4847832c8083 0x8443d887a70e1e) (w 0x161488686b680d7 0x1ac1fb41278b0e 0x18f460b85288253 0x26943d8870f1f3e))) (q (q (w 0x4a4410838f0f4e 0x3ab42838041024e 0x1a1426c858d0682 0x405b80150a2e) (w 0x46c8c540418a7e 0x1e9c035884f0253 0x20a4886858480d7 0x1043248c1500d6)) (q (w 0xd04283853f1d5a 0x434284d90b1a 0x20b405b80150a2e 0x5428c800118e2) (w 0x37146f14041816e 0x61c58188430236 0x89c0448051030a 0xc4c40f82650542))))) (q (q (q (q (w 0xb5c33984a3180e 0x28cc13b81c10416 0x260481985e10c06 0xd043428507064a) (w 0x1e9c094881c80d7 0x141c756806b024e 0x20fa035c3410d0a 0x2134189c37f0d5a)) (q (w 0x43fc2c343c18252 0x20bc1e087a70706 0x1a1428b850700d6 0x111421c882d0682) (w 0x26cc2bb858d087e 0x1a1428b84d90a7e 0x10405b80150002 0x2dc00a851918e2))) (q (q (w 0x49dc63740018002 0x207c1cf81190ed2 0x209c00ac9d3212a 0xe241c287e104ee) (w 0x3b940c388250a7e 0x10600085790afa 0x214c4808b3f10d9 0x1da435189a51192)) (q (w 0x14fc83683a11bde 0x1f8413b882700d7 0x20940208389070a 0x3b940c3857d0002) (w 0x1a8c84d40418af2 0x9dc4fb80151bde 0x2de29f83850fc2 0x224c40380790731)))) (q (q (q (w 0xe3c1c48821112a 0x2fd418384990216 0x13f45c380e10b6a 0x28bc56e8673158a) (w 0x1041db84d309be 0x1062bc8eeb0002 0xe664138b73103d 0x15f44128389016e)) (q (w 0x15e4000804109b2 0x2f142ce81cc8083 0x30bc3f784a30ff6 0x224c45083552466) (w 0x225444f88a51082 0x5414090f6816f 0x421c140806a802b 0xe141c489f7002a))) (q (q (w 0x3de488540158a7e 0x232c42a890310de 0x208400a857c80d7 0x14fc00080b7070e) (w 0x207a00ac5790082 0xe144fb8b730712 0x402080b7002a 0x293491340158a7e)) (q (w 0x210444988a1039a 0x2de44a889f114a 0x2dc15c83891dd9 0x2b14339859d01c2) (w 0x134c26f8a2f0a22 0x14fc0208015076e 0x209200ac5790002 0x134c5eb40418002)))))) (q (q (q (q (q (w 0xae61c28966816f 0x20b400a92970082 0xf060008f86802b 0x20921fbce351039) (w 0x5400083f986fa 0x1b441878b30802b 0x1dc43f786e10cf2 0xd5429387a3134a)) (q (w 0x22944208893080a 0x17d644c8895113e 0x115a31ec7ff1121 0x1e348378683988a) (w 0x149c3d1879f0e6a 0x18449328087080a 0x3b940c3838912ee 0x2f2c2518517246e))) (q (q (w 0xe1441683871042 0x306c5e584a30bea 0x48dc772818714b2 0x5429f80010a2e) (w 0x466a2faceeb0af2 0x2294420885b1f82 0x317c42f46b79132 0x317c4344723908a)) (q (w 0x149c3918405109e 0x82c1ab82548e47 0x72c2f082610382 0x2f2443388590cae) (w 0x1e8c4ec873507ee 0x168c717806b0e46 0x3aa435b837f105a 0xe041c181ab1042)))) (q (q (q (w 0x61c5e584a30bea 0x3b9460d8445088e 0x14fc91b8a590afa 0x15e428b8eeb0002) (w 0x26c442d4357802a 0xe3c1fbc8951126 0x11c491245f5870e 0x210444988a1100e)) (q (w 0xe2444a889f114a 0x3ee441a41a18342 0x19e40be465786aa 0x1fc439186e10946) (w 0x195c3b4876b134a 0x431a32bc81d06aa 0x210c458885d1d8e 0x68403588290cae))) (q (q (w 0x429f85f51042 0x5428b818706ae 0x267c7dc46578af2 0xd5491388210e87) (w 0x22ac47088e3070e 0x195c47388991092 0x61c1ab80010a7e 0x2d9430592648caf)) (q (w 0x26943f7863d0dba 0xfdc03583850e46 0x61c2fa88210342 0x128c28b8ae90cf2) (w 0x14fc32b882d1796 0x15e400a8eeb0002 0x66c8fb406b86ae 0x4324403419b8a2e))))) (q (q (q (q (w 0x227c42088a110b6 0x2aa0d0c37d112a 0x1cd438f817902a2 0xa0c3218a650fb6) (w 0x218c407860b08e2 0x239c42488e111c6 0x208475481a1117a 0x2f1c0d581870702)) (q (w 0x66c2be8ee500d6 0x3bac000853f06ae 0x1ae2bc80150a2e 0x219c42c83552461) (w 0x4644bc415190ba 0x5460a8819b810e 0x68641f86ad1099 0x21ba0a8c82902a2))) (q (q (w 0x54446588550336 0x21c0e58a0082a3 0x237c431888306aa 0x22f447388491156) (w 0x1b444108b9502a2 0x199c13b903f04ca 0x180c2fe87e10416 0x2f2c6d09299036e)) (q (w 0x3b940c3857d088a 0x3bac0359297016e 0x5462bc80150a2e 0x11140a8895115d1) (w 0x2f2c05b8da10afa 0x5428b806b252e 0x466200aceeb0af2 0x912035c5690ada)))) (q (q (q (w 0x11bc5e940b7880a 0x66e7e68eec82a3 0x20920dbc1bb2289 0x57a122c001070e) (w 0x1cc06a415f89a6 0x114c2938f13007a 0x16243d38a03134a 0x21a4400840508de)) (q (w 0x5e45538814807b 0x2dc40440738c76 0x5e205bc8a71162 0x243c5dd40d5954e) (w 0x37fc82d43579836 0x17d6351882287ef 0x13fc28184a3186d 0x195e1c28bf28c77))) (q (q (w 0x5403583570082 0xae615c912c80d7 0x448a1abc99511d1 0x1ac87d47238362) (w 0x19ea035c041070a 0x1fbc0e686dd0b9e 0x1e7c4d28a2d1506 0x1014617852706a6)) (q (w 0x3dbc65245cf8c16 0x34da33dc5690ada 0x264c3e887ef0d7e 0x11b430587c70ff6) (w 0x1afc3b281cc8d7f 0x173c251867b1136 0x229444988a11146 0x16a429f8895113e))))))) (q (q (q (q (q (q (w 0x1e7c54181cc8b9f 0x31bc202852721ee 0x167429f89d321c6 0x19ee33d83850946) (w 0xe1c7b7818d1c09 0x21f20c6c3850cf6 0xe2441489f92352 0x1ac2e7818d0a7e)) (q (w 0x148a33dc001002a 0x63431b867b09b2 0x400a806b0b9e 0x5403585cf070a) (w 0x11b447f418d8002 0x15b428b8efe8b9f 0xe5c55b467b8ad2 0x1fec4c987d11df2))) (q (q (w 0x1f421cbc46d0f8e 0x85455b804324ee 0x167c3db874b1aea 0xd441cb8b390be6) (w 0x1efc305846d06a6 0x224c450889b080a 0x16a444a889f114a 0x2934552421584ae)) (q (w 0x23cc47588ed039a 0x8561c382148d7f 0x232c46190490be1 0x1d965a088328e97) (w 0x1ce41780730079 0x1dfe33b8b7f12d9 0x1e061e981db0b89 0x432c853f0429)))) (q (q (q (w 0x540c6867b00d6 0x11b41cb8a64842b 0x226c41081cd0502 0x227c45288931142) (w 0x8ac19f4397912a 0xa9c7768009026a 0xe240be86d50cd2 0x34e427e83850b6a)) (q (w 0x19ec10a859d072e 0x14fc000806b002a 0x10142e74135831a 0x41fa0bec45708aa) (w 0x3b1c437886b0f82 0x1e9c501817d010e 0x61c1dd882f0b0e 0x20a408591230a0a))) (q (q (w 0x266c12e42a78a0e 0x3f1c754882f02fa 0xcc2e18b170776 0x8ac12081bb03be) (w 0x19cc19f86c50416 0xa9c00482bd014e 0x208441483891346 0x34e433d853f070a)) (q (w 0x1ca019cce3088e 0x56c05f896b1d52 0x1ce0a7853f022a 0x21bc43481cd10d5) (w 0x1e9c39a87fb20de 0x61c41785870f62 0x208441480732246 0x141407981050036))))) (q (q (q (q (w 0xcc00383d318ca 0x141c671890f088e 0xe5c31b8d39026a 0x63433d82150b3a) (w 0x14fc000806b002a 0x82c3b288288067 0x1ce2ce89a3067e 0x1cd40bc803d10c9)) (q (w 0x2fc3d1896b1d52 0x14fc08a815b0a52 0x404c36840bf829e 0x2fc19f822b1626) (w 0x32d4012801b1052 0x2fe410800519a2 0x161a09ac50111e5 0x10142f781352352))) (q (q (w 0x269454187a71066 0x45409885290f3e 0xcfc1058764854f 0x2fc2838829054e) (w 0x10fc2238073070a 0x134c33686670aea 0x16741cb80330946 0x540c6867b042a)) (q (w 0xce29f800100d6 0x1dc47dc83892389 0x231443991210ff2 0x288405b4073914e) (w 0x31c7e38ea9007a 0x15d427f843f01e6 0x199c1878fcb040a 0x46a458986d509be)))) (q (q (q (w 0x14fc2ce86bf0002 0x17740a783891042 0x1674000839700e6 0x3ee4483403d8a7e) (w 0x7ec2e140739172 0x19cc36784f5017f 0x1dc40398ca70cf2 0xcc48d485870f62)) (q (w 0x141c2ee83410712 0xd0401e88290d7e 0x704410816302ca 0xe5c019836106ba) (w 0x1ac00a867b0b3a 0x8540c6853f0002 0xf63a18aa48067 0xeec320878908ad))) (q (q (w 0x21c66e8e650b8e 0x219409a84050502 0x208447588ad11da 0x596496877e829f) (w 0x22cc44582ef0741 0x34dc45942a7a102 0x43940c992671172 0x27643e8825f054e)) (q (w 0x5f43c88a030ee2 0x95402b827700e2 0x268c0b281c10436 0x39945cb85c70776) (w 0x11141c4814f19ba 0x20944148e2f088e 0x53e410853f0cf6 0x141e98e4b0b89)))))) (q (q (q (q (q (w 0x53e4128385029e 0x2de2c489f1016d 0x53c1b08e2f1a0d 0x4a4c0be414f904a) (w 0x15c0c38071105e 0xcec19c896d2246 0xeec27a8677057a 0x38bc1c288291cca)) (q (w 0x277c2c341658a0e 0x454098882f2352 0x2c5a098c5071052 0x171c00e8da504ee) (w 0x11b42de85c51d1a 0xe2441781b1106a 0x20a40989123030e 0x14fc0b2800707a6))) (q (q (w 0x141c71784470cf6 0x3ee455288b08263 0x1dc43f88073106a 0x46a42c387b10f52) (w 0x141c4108389105e 0x20940a781310682 0x8540198a2f0aea 0x429f818d0cf6)) (q (w 0x20b40358423002a 0x1ce0c881508067 0xce00083f90065 0x1842098c0010572) (w 0x3bd4837414f870a 0x1cd43c680f308a6 0x21c3d1879f0c76 0x19da0a8c9770a4e)))) (q (q (q (w 0x10140a884a30336 0xe1c410838924ca 0x209428b814f0b46 0x14fc01981310002) (w 0x4c60008825070a 0x18fc2c485ab2391 0x28b43c687a708a2 0x1e7c4d2860b08da)) (q (w 0x53e202852716ca 0x161c5b28c790f51 0x19bc5c386790a0e 0x18f4932814f0946) (w 0x168c417838924d6 0x4412853f1052 0x1ac01981310c6e 0xdf40008825070a))) (q (q (w 0xce4168001104a 0x1ae22284390441 0xe147b785b11c09 0x5412280410066) (w 0x134c26c8b868263 0xcc3868966829f 0x4c602083850262 0x29220a8c18f1441)) (q (w 0x402436a81a70c42 0x29642ef89991d4e 0xc3c8318f4482cb 0x24bc62087690742) (w 0x89492e825d084a 0xcfc7e38ea90416 0x61c0b1815b034e 0xcfa0b1c5170ada))))) (q (q (q (q (w 0x18e4123813906c2 0x199c6208bd9084a 0xfd41f586cd09fa 0x19ec2b681632042) (w 0x38140b283891042 0x1041c385690a2e 0x66a09cc0150066 0x145c1c481390cd6)) (q (w 0xdf401981310082 0xe2c0b241398082 0xc3c079815082c7 0x123c7bf8975100e) (w 0x18ec10f918e82a3 0x1b5468683010382 0x28c23891550b8e 0x3afc0b081a7100e))) (q (q (w 0x228414081512042 0x15a429f889302c6 0x227444a8d050ada 0x216c70283cb0016) (w 0xcc1c5882121aa 0x361400a867b071a 0x409885170272 0xdec1fa90208147)) (q (w 0xe1405141518352 0x145c702813902a2 0x207a051c131002a 0x1da4497825d010e) (w 0x20a47e181870742 0x4e692e830f05be 0x207c4ec808704b9 0xd5c87985870f62)))) (q (q (q (w 0x4e436885071052 0x344c0e0868924ba 0x17841058333067a 0x87430182770712) (w 0x10fc29f87e10c9e 0x1ac4108439088a 0x199c57441398aea 0x21c4f64151970e)) (q (w 0x2d9440f85870502 0x544283882f2352 0x180c105925d0c22 0x208429f83890bfa) (w 0x111409880150272 0x15d4020806b0872 0x28c31b870d029e 0x1ab443d40158066))) (q (q (w 0x1c34000806b913a 0x541be80330146 0x34e45898f8a8003 0x97200ac4d309be) (w 0x102019c28121aa 0x64168001070a 0xe1c1dc8f23092d 0x16844d98c910ad6)) (q (w 0x2002051c0410002 0x21b2098c83d032a 0x21a209cc8f10326 0x3bc42f341519e22) (w 0x145c19341618c3a 0x5961008d4682c7 0x23b440890c910c9 0x63646e884b11d6))))))))) (q (q (q (q (q (q (q (q (w 0x22aa00ac4d90029 0x65c34b8b03016e 0x3c247cb40b79f8e 0x6320cac1c10bc2) (w 0x81441480c7016e 0x2c4c7cb85071f96 0x6bc41086850bba 0x168c19889fc816f)) (q (w 0xf040ca8a81016e 0xd7c1b1843f088e 0x16342bb83410dd6 0x1a14020853f002a) (w 0x9140008bf302c6 0x17e40a3833e802b 0xeac0c08ee70216 0x3a2425a866b1baa))) (q (q (w 0x26fc3668f3d07ea 0x28c34280410a2e 0x45f980151752 0x2c0c84088b2816f) (w 0x20a47e3882f032e 0x16e450041478a0e 0x221445688e90396 0x178432741639f8e)) (q (w 0x171c7138146831b 0x210c845885c828f 0x49c58187b11156 0x31c7e38ea902c6) (w 0x5940a38f97040a 0xf0442b81af031a 0x111c0e08b130a0e 0x1bac1af8363087e)))) (q (q (q (w 0x53c2c685770682 0xe1c41080b71722 0x28c34280410a7e 0xdf40008bf3002a) (w 0x168c91640158082 0x1a1467186cd0bb6 0x5240ba886a8147 0x3aa47d287cf0d2e)) (q (w 0x389c079896b1f8e 0x4540ad815d1d12 0x3f2c410833f0712 0x17e40e08387056a) (w 0x14fc0518ba90c4a 0x41041878b110c12 0x176c2b78eef0b8e 0x15cc67186cd0bbe))) (q (q (w 0xdf41b28c710d0a 0x15cc2b8856f1a66 0x40208bf3002a 0x4c2000c041070a) (w 0x53c1eb4015a4a6 0x2422020c001170e 0x223a051c6a30d52 0x28e051888d0d3a)) (q (w 0x2de7028f6f1985 0x373a063d13710d9 0x3c047f385d50c56 0x1065708040824f) (w 0x145c2438f5d1711 0x51e3c28c088263 0x1b520a4c4e10381 0x177c12686cd14ae))))) (q (q (q (q (w 0x194a0add0091d4e 0x19ca0aec621207e 0x1a1c26986d115ce 0x26fc56b815a82c7) (w 0x56e2b3856b14b2 0x225444f90891081 0x2b8454d41659132 0x12343238bd882eb)) (q (w 0x6564d48de2831b 0x6be0bb891f1f41 0x72e78587e10af9 0x5ea10ac07702f5) (w 0x103c4dd421b80ea 0x22c6718dae843b 0x88655c89bb08fe 0x36ba122c0211ca5))) (q (q (w 0x1d3451042a7804a 0xa047df828112aa 0xd5437042b9810e 0xcf66228454864f) (w 0x2eac84b82e10d31 0x2de2ad80b686bb 0x3e9a1b0c2e10641 0x186a1bdc4050422)) (q (w 0x123486043978a82 0x29643158bee8757 0x2eac1d686910382 0xeae67e83ab15ae) (w 0xf064af891919e9 0x245c1e5c76919f1 0x111e7dc91828847 0x115224bcf8d08a9)))) (q (q (q (w 0x24640bc45279406 0x15d608b8e670adb 0x118a2d8c99b08a9 0x40c25545cf8116) (w 0x130c27387928957 0x162421a86428987 0x10d623987a70fa2 0x3552273c1091bd1)) (q (w 0x17be36a86d10bbe 0x1922fcc08708a9 0x11e405640658c5a 0x18fe74485e48c6f) (w 0x5ea33dc11702f1 0x1c3603a86bfa06e 0x1d0e00280090219 0x7ca3a6c1e904b5))) (q (q (w 0x7a4731400d801a 0x9740668043002e 0x27640bd817904be 0x2d420f9c2cb0e6a) (w 0x10c38347658966 0x97c12e80cd002e 0x245c497906f02f2 0x18ac718477f810e)) (q (w 0x1e263488baa8f0b 0x1ede5f7824d1679 0x46d23e3c6211e01 0x1d3439e47cfa36e) (w 0xe840f9839e8e7b 0x2d40b841f38ee2 0x1d362b79006816b 0x5a23fbc4410c05)))))) (q (q (q (q (q (w 0x17a23ffc05b025e 0x281422a4859837a 0x2236236887d8b16 0xe7c5c583410de9) (w 0x1ec43d58771145a 0x1bd623682810b16 0x22461f983ed161d 0x119246bc2831229)) (q (w 0x121c3db4909947e 0x49408c8358921b 0x2a1c3c281c086b3 0x24b63ce852c922b) (w 0x25462ea8e1b1755 0x20444758fd510c9 0x27e04f81ac92b7 0x2e0a4bbc6630da1))) (q (q (w 0x2fbc5da497b9d42 0x26567578a710772 0x30e24cdc5e11b31 0x2cf432a86290bbe) (w 0x1bca4d1d0330ca6 0x1c43af4915922a 0x26c64cd86d48ebf 0x2d5c6b6809900ad)) (q (w 0x41945ef49b3883a 0x169c0fd900d0ce6 0x3f9c2ea85bd0b86 0x277e18683909397) (w 0x169430182651e01 0x8cc19649e78b4e 0x41b4535423d847a 0x27c62b58db493db)))) (q (q (q (w 0x28162b781a70b2d 0x1b3250dc53f1e25 0x29365d58a4b9e7a 0x1bb23c1c9990f05) (w 0xf5c25c4a5796ea 0x26fc2c8865a87af 0x28345f844b98ab2 0x177c32a465b88a6)) (q (w 0xffc08a8b3294cb 0x342a535c5351c86 0x1c842d34a8b8c56 0x1c862f08a0b172e) (w 0x191c0e086930d99 0x494496895e8c8f 0x2b763c49052954f 0x1e342ca846708a5))) (q (q (w 0x5e406a87310a7e 0x3cb42c44ae7880a 0x21cc51d876f1326 0x202c45f926d0516) (w 0x419456e8f0108ce 0x70431587b719c2 0x1a4c3908789114e 0x21ce84b830f1756)) (q (w 0x21cc53887b70381 0x2eac3c487210d26 0x18ac4cd8d108e43 0x21ce32786d50d9a) (w 0x266e43985e1152d 0x3e2a54bcbcf10e5 0x104c1c683b90d22 0x1b9a56ec09708c2))))) (q (q (q (q (w 0x266c54b87851dce 0x219c50f898a9623 0xc3407988370d4a 0x15c03883850582) (w 0x31c44df896b16ae 0x1b1c1dc84130896 0x1b42363cee70d22 0x9dc58886c71a76)) (q (w 0xa2c4a5824b052e 0x2c56e86530482 0x17844cd8a970f0a 0x22d2125c8730bbe) (w 0x92c45786c78d4a 0x266c54b87851dce 0xe3421c8e3c8497 0x1bbc37986910772))) (q (q (w 0x92c37380090bbe 0x3b9c1458873052e 0x266c3298a970f0a 0x22d621c8b808497) (w 0x1bbc37986910772 0x1e1412588730bbe 0x1b9a125c99b152e 0x92c34986d1062e)) (q (w 0x252e4ee86f08ddf 0x58c63889bf0b19 0xc5c4a586ef201a 0x92c34986d105ba) (w 0x58e43985df0bc2 0x38a2125c9ad0659 0x1c840b146ef812e 0x1e9c8c586c682c7)))) (q (q (q (w 0xd8c1ac85891126 0x22bc4558843115a 0x25ac36c885d0382 0x1a9447743598682) (w 0x23a4425889b0252 0x264c2c48a8111ba 0xd641ce87690ede 0x315c348834112d6)) (q (w 0x11f4241846714e2 0x1c840b1848b090e 0xd6631586468253 0x58c1ac8d190251) (w 0xc3c8518a708253 0x3bc2094c1630252 0xd660e084830c56 0x120c5388c71153d))) (q (q (w 0x58c09483588c8f 0x29c43488b128253 0x2262094c1630252 0xb7436841af835e) (w 0x45640d743598d26 0x6bc5ba8f06835f 0x16243d887350d26 0x2b1c7cd46c788ce)) (q (w 0x1b1c417487381e6 0x1b44269831710e6 0xd64323894b0de2 0x4a4349881f14e2) (w 0x122c243896b0906 0x409452b412982c6 0x58c094853f06b3 0x178477b86d68253))))))) (q (q (q (q (q (q (w 0x1bac37489770c8f 0x191c19089ea8d8f 0x1ba436381bf0dd6 0x191e1c686e7071a) (w 0x120c8128b751de1 0x187477846478c8e 0xd6632383588d8f 0x65e0cb85b91159)) (q (w 0x1c840b183590251 0x17f421b8bd882c7 0x191e0b1882886b3 0x16f236bc53f0b11) (w 0x190a374cba507d6 0x13bc0bb46eb8512 0x1c86353882a89df 0x5da439c5450b0d))) (q (q (w 0x101403948ef9232 0x252e3b4895480e7 0x22220b2ced902c9 0xb924bbc8d30d5e) (w 0x2ac469c42dd85ba 0x6f40df82a285cb 0x266e18e90ba8547 0xd8636683610da9)) (q (w 0xa044aa80871bf5 0xfa42638b1a94af 0x190c2c480ab03ee 0x10d431b857b0eaa) (w 0x1d4c4c9871d08f2 0xa0c12f892f0fa2 0x118c2078e3683ef 0x1b421f4c94d08c2)))) (q (q (q (w 0xed43488c4f1a9a 0x16223aac55d076e 0x11b42c54a9788f2 0x488c57c83b8953f) (w 0x2ac671281ab164e 0x18d60df86930c69 0x1172349c4d90a3d 0x12dc5864ac78872)) (q (w 0x2b7669a853d1652 0x28433984df1299 0x14c4005813d01ca 0x2c3622e846515ba) (w 0x332426f833b0ce5 0x8c5948ccf0772 0x2b742988b0d0136 0xcee22e843f08ca))) (q (q (w 0x97c130917b1cf9 0x2c36357882a95bb 0xcec0258823156a 0x2574455433b88ca) (w 0x1424285877c92bb 0x196e03b865a9623 0x2ac2c5871b0f55 0x14d47828538962f)) (q (w 0x280c34182149637 0x640184683922e 0x170c23181fb015e 0xf142cd86d507fa) (w 0x1f5a00cc51d0bb6 0x4a0c45540318316 0x21245df8840815f 0x2bc4ae43fd907a))))) (q (q (q (q (w 0x49445040af9132 0x43c445647d791c6 0x1b9e25886e692bb 0x191a59bc9ad2325) (w 0xfcc2504b3f9b2e 0x2d3e35288369683 0x26525b9c3431ae9 0x1c2c5c549958c3e)) (q (w 0x1bcc12185fe8e17 0x107c11186068bff 0x27746ae87d496eb 0xe7a5c8c48314e2) (w 0x30040bc456d8ada 0x7025d4c07508f2 0x106c81d4bbb98c2 0x2f1e21b8c9c977f))) (q (q (w 0x3ee24f4c0df13d1 0x25cc24d470b8e16 0x2f2620d89108937 0x2d2394c2770e51) (w 0x2b6436a40b58176 0x2aaa05dc6cf0d22 0x21c22b4aab929a 0x2b6603a8a2288af)) (q (w 0x232a10dc18f0435 0x2fc25e5c8f31d82 0x417a48ec289123a 0x2ada5e7c39f133e) (w 0x37746a94bd38502 0x10dc3fb4bd78296 0x2fee671810c97bf 0x36b436884d5097d)))) (q (q (q (w 0x300e7bd86d09803 0x301e8378a0d08ad 0x229c45e8281179d 0x302e46288cb117e) (w 0x1a5e34b8f5b11d9 0x169a1b2c3650731 0x303673a8ab9083e 0x22bc43386271025)) (q (w 0x20ec1408120982f 0x30a090c8351066 0x115202ec00500ba 0x101458440c389d2) (w 0x151403944e991d6 0x30a64ad88dc80e7 0x23cc45f929d1095 0x28c444d88dd11d6))) (q (q (w 0x69c24790209857 0x146c57b4c2f8ad2 0x304c61785970b32 0x317a617c1a715ef) (w 0x269448b811909de 0x30ce3b4881f09df 0x1b8c11f84cf1995 0x55c0aa83271bfe)) (q (w 0x46427787250fde 0x152435086a7103e 0x2cc41aa839f03de 0x24da0abcc33104e) (w 0xb1c0bc423f8a8a 0xc847f342c7824a 0x6ec0df8ce10d0e 0x1abc1c2882289df)))))) (q (q (q (q (q (w 0x30de7fd87b69867 0x7d261cc47108a9 0x30cc4124c4587c6 0xc5c3448fe698af) (w 0x31ae00291e098d3 0x31b6232843708c5 0x23b443a8a2310c9 0x2cde59b8b4890eb)) (q (w 0x44e440d870d10dd 0x31f633d881c98f3 0x2eb60f091571759 0x14ac1fe834f11cd) (w 0x1cb44d58a070656 0x26fa1fecf8f1f26 0x26e46e485991b96 0x197c82f4c8b890e))) (q (q (w 0x1fc4195865fa4aa 0x49439689ab140e 0x136a64ec54512be 0x40c2824ca38bc2) (w 0x357a652c3cd096a 0x28a47854ca78ac2 0x129c7214ccb8772 0x178432a4d03876a)) (q (w 0x113467181629a0f 0x12dc258810c82c7 0x12c42dd85a29a17 0x176c4ee45bb9cbe) (w 0x1a2c25686729a1b 0x34662e78a149a23 0x437a699cf2111fd 0x6244044d378502)))) (q (q (q (w 0x5600a884310ba 0x33c269cc6a9106d 0x1a143374cf1876e 0x351e32486469a77) (w 0x2baa00cc4810031 0x15846da4aeb876e 0x357e0038e5c9aab 0x47f23ffc19d0ffd)) (q (w 0x28649044d739432 0x36662a4928a9433 0x449a02ec1bb00b9 0x5cc89f4d9f82e6) (w 0x37161da91f69b6b 0x15d20a7c3b5029d 0x192459f45758316 0x2aae1da8aaa967f))) (q (q (w 0x126a68cc0051a31 0x11c48aa449b876a 0x37568f98b509b9f 0x1a0a5d4c2831751) (w 0x6fc093468380ee 0x376e18b9042824f 0x126a0c6c4870319 0x1e46e7449b876e)) (q (w 0x37561e68dd49b9f 0x272a3dfc5450f7d 0x49411a49cb8faa 0x1d413f856c846b) (w 0x378e21b85948adb 0x2912386c27f0e19 0x13be7808b3d09de 0x3b9a522c5dd0b45))))) (q (q (q (q (w 0x16526f4c6f1088a 0x307a6f7ca9b2426 0x45ac7d88505027a 0x243c4dd4c1f8962) (w 0x38966b9800a9bf7 0x392a713c94d1c81 0x3a341e680051ab6 0x1182714ce7b1cea)) (q (w 0x13f26dcc9111b72 0x18042e14e2f8cce 0xd3472d4e318bb2 0x38d60d485969c67) (w 0x12342688d971659 0x3d8a71bcdc9197e 0x216a296c52d0cca 0x18b432946658f86))) (q (q (w 0x1f0e079817a8c5b 0x1d3c2cc8a071435 0x286e1bd896908ce 0x196a66ac60b19a9) (w 0x113446e8f99024a 0x219c35588608cb7 0x196e32d881090c3 0x38f6025804f1a69)) (q (w 0x20aa4f4c9e90015 0x39e43394e3fa22a 0x394e75985889c87 0x20ba46cc68711b1) (w 0x1e740bc4e5ba1fe 0x17044b0479d8a52 0x18e45ec45c18692 0x194c862864e9cbb)))) (q (q (q (w 0x398e715861f06b2 0x22920b5c24f02d5 0x21bc48188e7234e 0x7e40db424f9196) (w 0x132c40741b783be 0x399e40388091036 0x216c43784cb10b9 0x49444a4e6d90c6)) (q (w 0x3d8273ec85f117a 0x17044594ea1824a 0x3ab648388e31142 0x5e218cc3191025) (w 0x532759cf93229a 0xaf433b4ebf94ee 0x3ab447642bd896a 0x240c2028aa69d5b))) (q (q (w 0x232c43788e7114a 0x23ac32d889a9d87 0x239a32dc865117e 0x241c5e58ed59e76) (w 0x2cbc5d74bcb9196 0x5b442b4b2fa01a 0x4e445b4ed9830e 0x3b967318c488273)) (q (w 0x1cae828872b1715 0x219446e84e9117d 0x12441f5849c89d3 0x194632886550c52) (w 0x2e2e7548fc712f1 0x3ba68068251175d 0x33d2542ca850659 0xa244004eeb85e2)))))))) (q (q (q (q (q (q (w 0x39b6736885d10d6 0x232a777cfbd10c9 0x21c4624ef58a8a 0x128c62f4ef790d6) (w 0x3c163468f189dff 0x1bc277acef51179 0xfac1dc868b0662 0x446a783c59509fa)) (q (w 0x3c26322864108da 0x12f629d84bd0a79 0x181a6fbc3491bed 0x46ba72cc5fd1cb2) (w 0x37442ca4f11883a 0x33c44a88e1b0032 0x37624a8c5d5090e 0x2082678c4d9121e))) (q (q (w 0x11b44534dd18502 0x10846564dd99166 0x386e56b86d4995b 0x3c5e3128a331dcd) (w 0x396278cc46d1141 0x341a796c5a1172e 0x2e743d74d07851a 0xb143844f398d12)) (q (w 0x3d1620a8ce29e77 0x108427f8a730a71 0x29ce75884b116fe 0x19ca7a9cf391cb1) (w 0x7043468e171d26 0x162c2358fd89d27 0x8e43804f5b8b0e 0xe740f786e31bfe)))) (q (q (q (w 0xd249154f61873e 0x3de6083881e9ed3 0x364211bc3e1046d 0x3dee1e18a7123ea) (w 0xe6a1adc35b06c9 0x1fd43b88a2d209a 0x29d419643658ff2 0x126424d439b8dc6)) (q (w 0x3d245668489091e 0x4c4910449b9826 0x32942d186768feb 0x26ea53ac2bb096a) (w 0x2fa4269814b23ea 0x33c46764f7f879a 0x159c7974f878baa 0x3b9c41b4f2f8ad6))) (q (q (w 0x3e2e1c288929dcf 0x21027c8c40508a5 0x3e3c44c81191f3e 0x3e4e3158a949f1f) (w 0x229a589c6851625 0x230a7cfc845068e 0x63c48e4fa18422 0x3e9606d8168923b)) (q (w 0x7ca7d6c2c101ca 0x22cc7e38817031e 0x21ac0c588509f7b 0x3f0692086428317) (w 0x190a7e1c4710dd5 0x2b346614fcb8502 0x3f3e28388729f9b 0x26ec231804f1b5d))))) (q (q (q (q (w 0x8dc2c34fd19286 0x1e9c1cf839d0b12 0x1cb448b87270ed2 0x2ad40004237868e) (w 0x3b860038ee08e4f 0x29327eac65919dd 0x17fa7ebcb1f19c6 0x110459e45ff8c4a)) (q (w 0x32fc4b54fd99e02 0xedc4ca4fef830e 0xee45388a64932b 0x97c179888494cb) (w 0x26ac3a8837f2326 0x15d43968731115a 0x219414180750cf6 0x38ec47988ed1096))) (q (q (w 0x3ae44834ffb8152 0x2d1448b84790f4e 0x207c03a81170cf6 0x5ec82787169d73) (w 0x1cd401d805904be 0x185458b8b4513b2 0x359403a87b10c2e 0x20f442a857b0506)) (q (w 0x3fec75c885122ca 0x186230ac0a91c76 0x834264847507c2 0x2a5c6f986e10b12) (w 0xd3c2a98a39065a 0x1cb43f889ab022e 0x1d433d89170f4e 0x15341f2861a87c3)))) (q (q (q (w 0x2a5c3228969047a 0x241c23c82831752 0x28b43a887a707c2 0x1cb439889171356) (w 0x207c03a81170cf6 0x5c08e8712847b 0x5ec0bc8637001e 0x276439a871f04be)) (q (w 0x174a1f0c0750506 0x28040da88430626 0x2db43de8fbb03ee 0x190c35c83e50db6) (w 0x1ec43ed8a970c8a 0x2154141807507c2 0x8f44289165107a 0x2a471d8ffb0c2a))) (q (q (w 0x7de35c8fba836b 0xf941f387cb0c89 0xc4e2d681f4847b 0x40344f58b130cc5) (w 0xf9e2d080e687c3 0x11d61a38a6d0061 0x32c2264c18f0ad9 0x16841e48f231c96)) (q (w 0x2afc7078bea8ba7 0x15c481746158952 0x10e44dd80008ae3 0x185e31486f30ac2) (w 0x77a30ccb470001 0x18642588ac31956 0x9a40e0868d0de2 0x28a47c985c30c02)))))) (q (q (q (q (q (w 0xee46cb83c90bae 0x398a30bcacb0c2e 0x451c5f046199936 0x18de4b788248c37) (w 0x209a331d0b50da1 0x66640e882f0332 0x3ba48068b6106e9 0x22441dc46dba08a)) (q (w 0x2fb419647139a9a 0x1f2e2588c648e2f 0x2156935855b0731 0x31221f0cee907c1) (w 0x41a24b7c61d18ce 0x28a634289eb15ae 0x181e2fe8aef0c0d 0x384a536cc47104d))) (q (q (w 0x3c8c1dc4aef883e 0xb8c0b64b179c22 0xb8e004805b01de 0x2d864598fc7156d) (w 0x2ea613f807503e5 0x2fae80f8ddd0b2d 0x1d44354beda042 0x29b440f4c49902e)) (q (w 0x35363428de898cf 0x2dc26b2c95b1135 0x10fc45a4de98822 0x22743ac88fc916b) (w 0x23548b086ab11d2 0xe144124df39056 0x398e2ea8daa9c97 0x171c6d28467146d)))) (q (q (q (w 0x20848d982811b56 0x398c41a4eb98716 0x12b434386729f27 0x841838c6d0772) (w 0x3fee6d585db07a2 0xa0475c81350fc5 0x2cc12a8341106a 0x2b5c515926b0172)) (q (w 0x1d5436886310a0e 0x2ef433981c105f2 0x119c1dc84ad0d0e 0x28dc636802d2366) (w 0xe342ee85db06fe 0x3b3c11688211b56 0xe1400283d103ba 0x2ce7fd8e630716))) (q (q (w 0x21944798b251021 0x1d6440d40b99136 0x9566df8807102a 0x95445090df213d) (w 0x49ac29c81150172 0x1b442838ad709b2 0x19cc15482f90eaa 0xe141dc84ad0d0e)) (q (w 0x20d205cc37f1f8e 0x49ac186830f18ba 0x14d4233847b0cda 0x2e445a840f1702) (w 0x1c40478fc72366 0xe2c4108ffb0166 0x398c2ed8da906fe 0xf440ee8ecf0b8e))))) (q (q (q (w 0x20aa059cdab071a 0x3eb205cc0b3223a 0x110c1868227037e 0xee478f81b117be) (w 0x2e42538cb50a2e 0x846648ccf127a 0x2c3c047809b013a 0x169c53c91e9070a)) (q (w 0x7741bf80050166 0x398c2ed8da907a2 0x37548f740b39b56 0x7740028b19196a) (w 0x128404784648173 0x147c1db84291706 0x36ac2ed83d1000a 0x18c673180b30172))) (q (q (w 0x245c3fd8b3921dd 0x298c7c987692272 0x3ba40b78341073e 0xacc0e080ef10ee) (w 0x17741c5830d1042 0x42748d98da90b3a 0x22d428d80b3070a 0xdfc50b81ad030e)) (q (w 0x1c7318f1f071a 0xffc51b8071174e 0x2b5c6ee8b81087a 0xf440ee8ecf0c62) (w 0x377451b80211b56 0xf440ee8ecf0c62 0xa37 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1094496220117393614),(1,3173083187703512645638),(6,17229111589063160728993801),(7,145141507874825),(10,864778000343892001),(12,1121523315909451977),(18,118761685377159),(23,1008923428546789520),(24,11806208973589243486237),(25,6125797787819870336855373083172906),(26,5050852365374812762992500056113287),(28,4612122900030191558685),(30,309519165923766780676683456544),(32,69521536658088626178605256),(46,6494033124651959435403),(50,72845898136035275971076235),(53,126456320933946),(54,2810220604971159580451556195410905767842283658),(55,544755278406032920444406988938),(57,37782879903088132489469969),(79,515045625707232644543013945488),(81,16644980918),(82,117659959279767),(87,792347518684199853932508037176),(89,9187519000631695564935),(90,66498631664601462463430801),(91,8929264586899236511901),(92,72544072554542734455005319),(93,9335174025161289031864),(95,1044962120432033961),(97,12322825909438941618190),(98,62871116281940435107168392),(99,5111781306086415294320222111416352),(106,264946977058585738679398121486),(108,8117414157133615882380),(115,133605830647955),(127,212949565034410780403521675274),(135,9187568539678377894089),(137,4612203982417885093917),(142,1751932692720738310),(144,111230473644551594096205871),(147,75264561580636857687212205),(148,626472924402976964624937893966),(149,16644980950),(152,75264524637605818181296335),(154,9298240005718076661856),(156,9150593972440189042721),(160,1094495670428459155),(163,616567590146571189319584022696),(164,75264598474125007253766312),(165,123709286916303),(167,1035949424760234190),(168,8634058098081557733406),(171,58034269075629479643316253),(173,9335174031211086225629),(174,1085496716772851885),(175,133605495578802),(176,76473708761182573486997692),(177,76473745654659724246352064),(178,38884462676264130927638662805811617806),(179,1139534415615697111),(181,5111711971772808855189187672096916),(186,8892344073855182692552),(190,827016490425324027076103684110),(197,8855148809891133005857),(198,72846451650959024357851345),(202,11621863147636018077725),(203,1008911880117420065),(204,123158188490785),(205,7969961829223347151006),(208,126456052285468),(210,8855419053355559501905),(215,86446239720617418101612566),(217,111234457600773039487164461),(218,623994323613861535828511416337),(219,623994626214580098034163835014),(220,222104838832168),(227,31131758528153741401669642),(229,623994625882480176606483972252),(230,109412398870107956041179215),(232,9187573052624927580329),(242,240188176272882659873069162527),(243,423402998674928286149736914961),(248,5801323809674264364125649811922976),(249,130868618266211813188427790),(250,36271648864101102483046444),(251,1621353596187115559),(254,13423141001),(266,10551893412126692392977),(268,8670987641972487217325),(269,10551830369978246414353),(270,8523382168583667310797),(272,75264155635160452833616006),(282,427444833521999235499864098696168592367630),(283,710606902395427608525661249562),(286,279801350429790208583092281358),(287,37782510941182860168790047),(290,1089990971020664967),(293,1292566082363932698),(295,2810212435535938036314063761064562042285187104),(298,343043509548067427126880692799247745409056),(300,94902890714776554564698127),(307,71335294263840300300902575),(333,126458468417626),(337,1080969475833340078),(338,1080969475564880016),(339,8523368657784717566090),(341,11585118260682304167978),(343,18943669410322057190275958781503733807),(348,34155069282441135797829663),(350,1094498968694907027),(353,240188176272918688670088126495),(355,18943669410329915171187442776304508942),(358,4612122915974116933661),(359,297140974715081595626671513649),(360,7707625170669437038695704552898632),(361,128150416794022560659816468),(364,66497856869826268782346380),(366,136904768463029),(369,544757696257672149702823518347),(370,75264598230903135491145862),(372,73751411801025943633633427),(393,36271648728984866989113383),(394,7708107968796173888456230609363004),(396,126456052187152),(401,136352328261805),(403,14020088509750529499165),(410,851278747542053002),(411,6973675491067398676618),(413,4929197528786737898674918973161646),(414,100953275899579284265820174),(427,126458871070816),(428,8707921672962785812686),(429,1139514622124212257),(430,76171514204273961841918163),(432,9187523502581048852648),(434,115154648939325402485588016),(436,4178562644964309975414727441342512),(438,1139544861915488429),(444,76473561092630749182853276),(445,264946674421302480245042307086),(459,307042076882505450743671619628),(460,105563720744993),(461,37782916774041237999403034),(469,76473745654669071705972919),(470,1121528812863414441),(472,216059672625224),(480,309512515282083774287235506190),(483,1085481323139809415),(485,15200680102428179562528),(491,599232500292505204447992463560),(496,1139547611231650008),(499,1094503917570711699),(500,8523382166934332252302),(507,517282369375186862169785429886410250338310),(508,1581114),(509,15637487750),(510,2810190652146569483155411855225516885367054350),(515,12765628834200420605963),(516,7343049349592778218679346689310730),(517,57491484122092335728539755907505143818),(529,10588994084000791658528),(531,1053957225595887754),(536,6368958884011645846577117779017768),(537,309514329630138465305336471574),(538,15200626076826045120544),(547,11806740428032691372064),(552,12322906976431257542726),(555,12322780866295170981919),(570,19647221536763092773609498),(583,123709286916241),(584,132505379938449),(586,38883448298260984596220237280796999711),(587,827030387648830269847115128846),(589,1013428124397052049),(597,972895731307700371),(604,626470808782878217314353397921),(606,8929210537655118545042),(609,4206258514807447158802),(610,1032515439619671655611281924127),(612,2398346971400487780369),(613,309514329630138468605683433504),(621,76171514199765411257778348),(624,9187573055923462799541),(627,972895730905047175),(628,38884462676264129894350790795062362126),(631,41875732788927864769848743848475754641),(636,119310837670039),(640,8855491120847081283680),(646,945838393240854617),(653,75264598429081313794777223),(659,1860030631871299598),(662,60154584807748857885839356254906302490),(665,1058466873409667279),(694,19647258389713345988214801),(696,1139544310683238557),(698,19647221500728248306376718),(700,1135030266232520860),(701,12987016787981636993041),(710,76473561110659443088392348),(711,596757225156459598778295984326),(727,37782879758955350617096239),(728,1364634672860545038),(732,123154966519841),(733,73450877604221746274427030),(736,601676641603635984366515249166),(740,136347026006119),(743,936862535235281035),(745,8966176092743297212554),(753,626472924476808986263375249577),(755,9150670557827942711496),(759,9187564034978970435768),(762,1491065),(764,12322785372643577421855),(767,1139539913509404845),(768,132505111175335),(770,9298140900131283918875),(771,581900130225930512271197724686),(776,126457663111246),(778,8966135551550423122054),(779,626471111014315102174688477372),(780,8892389113699075989684),(781,76171219020334485361557681),(787,2398346971400487747601),(790,1085481873164337325),(791,1139541011611418792),(793,76171182140358783877128334),(794,9335174029561348718773),(795,11806753945428643217456),(797,534855082268526168386226962446),(798,138553901629564),(799,8855486620552029077654),(803,9335174030109896605774),(804,139104932995265),(808,626470506219332373586554446000),(811,2031803),(813,38884462676264130927647717288361721888),(815,517286689366230118061172669833153459150879),(817,75264635376617605148655798),(818,3772919407976569945140582282412046),(821,9187573052623585460403),(829,10551803340134145040398),(831,1085491220020125856),(832,1040455772629491847),(833,1022603762376439073791858171921),(841,1008927827130237128),(842,9150688575525389566132),(843,1080987069696835665),(844,1135041812513841332),(856,15053083658781287170102),(859,41875103893079899000691297442077204512),(863,14508844018487257410486286),(864,1020099166546597742856454406176),(867,9335137998013873062076),(875,1585388571379499040),(877,626472924476808984062875590812),(883,1035948325248590006),(884,8560329705974331482318),(885,13577312604387119996945),(887,986402681496264843),(890,42041784819369028507202486142413168672),(892,213856219643910),(893,8486466158039661658246),(894,216055242899462),(895,8634098644228005576842),(896,213308745809960),(897,71335294236807155785498762),(898,222652312666118),(899,224851335921670),(900,224853617901608),(901,279807093454649707523289243680),(902,19646778751849431402987537),(903,3547451),(904,15348200029416728420384),(905,1058466323519627468),(907,37783211921946417352228890),(908,3350797),(909,3481873),(910,3514641),(911,3547409),(912,1753203),(913,37222278570141407825091914340938940556),(915,8966113033551817031834),(916,9335137998015349202993),(917,18777536180887004683810397234389057567),(921,3514655),(922,3547423),(923,14462787848422581518390),(924,747786512751789650465547075598),(925,8154325639884241059904),(926,6125540257300004097690147737665578),(927,990912328437547147),(928,3186987),(929,117658348609675),(931,3219811),(932,3219755),(933,896344759624742151614636867626),(934,1139534413400637597),(936,3481903),(939,1121520016233603229),(940,309519165923789298674753200160),(941,3219787),(942,3383611),(943,43223045924703183296651290),(946,8523382168583599734931),(947,1013430327111753930),(952,3547457),(953,218258695880776),(954,279803768429039432424491483185),(955,222656742391880),(956,1090000867430719627),(957,3579064710499651502097),(958,224306009833544),(959,124836680667673518697349151),(960,1040455773166362759),(961,1139543211977146528),(962,1139543210836074669),(964,9335174030110903435477),(966,3481935),(967,3514703),(969,34457559077345613054541842),(970,1139543212648112304),(973,2842945),(974,27808651527870649867649038),(976,3514715),(978,4685796233235572398658551666794634),(982,3023201),(983,9187577560622870315190),(985,11585118278274758623261),(987,1121528813870252205),(988,2957607),(991,571966081251154743316013768764),(992,8855491084563197567006),(993,1288112508703596558),(994,95662813470735),(995,9187564045425672847533),(997,1094495120403849351),(998,972895731106144394),(999,36574175444396339576037408),(1002,1139544862318485724),(1003,8855419042361449373723),(1006,36272091640008665385730100),(1007,12987052816778052313120),(1008,132505983885488),(1009,34156139261156903793066016),(1010,8855301932278463569979),(1011,3449209),(1012,8264979067335235330075),(1013,9335146996416430424203),(1014,41875732783973988844894913459260096719),(1016,3416445),(1017,76473708761179823500034248),(1018,616566985831266862540575596744),(1019,1058460825156141226),(1021,3383659),(1023,8117283551094550700171),(1025,864786795631353905),(1030,136353804320784),(1059,126458199769116),(1066,995415927058317345),(1067,1008911880251736097),(1068,1117024664621220021),(1072,126458199785502),(1080,12322934001327489499206),(1081,12987070831177367224352),(1082,326708294157513406181957256344753058005006),(1083,1080959577744744497),(1084,9150639005139001606187),(1086,29319698112943135964528654),(1088,15436791990),(1091,15436529779),(1094,34155733468823776454246414),(1096,1058466323519627465),(1099,136353804664890),(1108,133055269830720),(1114,121509928083591),(1117,136353804828750),(1123,133056343687246),(1126,136354073329754),(1128,16242229462),(1130,131956832125040),(1131,11142342353119804121105),(1132,75264598429080764441837767),(1133,138553901891708),(1143,1445673074652561430),(1148,16644980966),(1149,136355548913776),(1156,8634058125027579117706),(1158,9187564043226247192749),(1159,14832836817),(1160,113813011112078),(1161,16644882646),(1162,9335137998564367138984),(1163,3383583),(1164,2629919),(1165,1139544312226996437),(1166,34155069282443883503108113),(1167,10551947470165694996502),(1168,5801383230797183359292692140400662),(1169,6420237140058287759494),(1170,1058459725644046478),(1171,932357836364963985),(1172,1292568830941724704),(1173,1094503917638443206),(1174,1292583126337929242),(1175,3383599),(1176,12986944725439260139551),(1177,8486484160886587252763),(1178,83022926962826),(1179,29319845736439718850330655),(1180,8855148803293056737310),(1181,2629935),(1182,1058466873409683663),(1183,1117024664621293736),(1184,74962330121229603585056975),(1185,972895730972352647),(1186,111610229284998),(1187,34156139369243293977493518),(1188,977397681265098894),(1189,15200626059232449781792),(1190,116562259992721),(1191,954876934080757899),(1192,9187564045425673248975),(1193,37783101309046414865981457),(1194,11806425149669892284448),(1195,8855419025868775497821),(1196,2482463),(1197,38884462527692584542482336373040078880),(1198,1008911873942495263),(1199,10551947470165694996494),(1200,86441775180659589822799886),(1201,16644489303),(1202,16644751542),(1203,16644882614),(1204,11142315338119512449038),(1205,1008911880251637793),(1206,1094477525801844870),(1207,76473450479738995382894798),(1208,1135043461982617785),(1209,8855450584058294812829),(1210,118211527385238),(1211,128657223237738),(1212,14508844018487257410519054),(1213,5132029055486026288220689879654604),(1214,139104596893867),(1215,2629947),(1216,1139543212648366288),(1217,1040449725315334286),(1218,1013430323420307610),(1219,1044962122311065775),(1220,1139547611231568050),(1221,19647258394216945615552526),(1222,3121505),(1223,1085491219751624864),(1224,1121530463808848073),(1225,3514721),(1226,9187564045424532250829),(1227,1445708812874547232),(1228,1085491219751575712),(1229,1121529913448865973),(1230,1292586425543950368),(1231,3121473),(1232,120407060603014),(1233,626472924402985975673557475504),(1234,3383643),(1235,2892123),(1236,2842939),(1237,3416379),(1238,2580767),(1239,707150362641645626),(1240,9187564043775399035049),(1241,8080610766818475344011),(1242,26901698881742490174849064),(1243,1013431426891784399),(1244,1139534415280070816),(1245,1040449725382910154),(1246,986406530055225478),(1247,139103322218696),(1248,76472638732920062094139546),(1249,1094495120471548102),(1250,19647110820272602746191886),(1251,986406526565703831),(1252,120407194820742),(1253,626472924513770032253898473670),(1254,76472860111866094232944800),(1255,138555109851260),(1256,1135043461982617789),(1257,136353267761230),(1258,117660630564928),(1259,117659959279646),(1260,3547439),(1261,138552827887740),(1262,139103053766856),(1263,475425196925401661345327464598),(1264,136354475982944),(1265,213310893555784),(1266,136353804435486),(1267,75264561580639609352175791),(1268,990912324679319686),(1269,1139547611231617208),(1270,136352328237113),(1271,1589797059895279630),(1272,9335169527061703041229),(1273,986407080079843475),(1274,136355683762240),(1275,136352328237120),(1276,136354475720800),(1277,98416693690502),(1278,1139547611231699122),(1279,1094504467595583658),(1280,19647258394225192422604814),(1281,3383631),(1282,1139534415279661201),(1283,3416411),(1284,968388282987126926),(1285,1139547611231748312),(1286,2744607),(1287,24181431293125797785845777),(1288,1139543210634641553),(1289,1085494517078286505),(1290,62871780463815627174445190),(1292,990912328639283339),(1293,37387782831934017577006319188285014030),(1294,1134992872366907451),(1295,8486340029205837258813),(1296,19647110820264355939139598),(1297,14508844000472858901004302),(1298,136354878177310),(1299,8486340030308973068315),(1300,76473745663670222505738424),(1301,72543814295617704243101838),(1302,3481969),(1303,133605831188693),(1304,1135030266030686301),(1305,129206173802669),(1306,1135039063399211180),(1307,1040445877024571527),(1308,94905289007684416478355482),(1309,11806208971939372072977),(1310,711647911263723535),(1311,70730204160228680669446282),(1312,34156139382775536758947882),(1313,109416679050661412314103857),(1314,1121524965713928361),(1315,9298244509318241452204),(1316,7084382987553988771984),(1317,75264635318065312367788238),(1318,75264635367604908268863694),(1319,986406530055766216),(1320,118208171532426),(1321,98967926169768),(1322,73450582442805770187129014),(1323,279798327561762288056119066655),(1324,132506252378321),(1325,309519165923789295375412863002),(1326,932325396946477194),(1327,114857140314784724117061689),(1328,11142315338119445266446),(1329,19647258394225192691040270),(1330,9187564032779678744752),(1331,936862532081139847),(1332,139104597278893),(1333,42041298039091981039655947453574930446),(1334,105562780213279),(1335,102261762416683),(1336,132505379938511),(1337,8966176086696251818199),(1338,8966171580347039801491),(1339,129207784136843),(1340,1058466322848465038),(1341,129207784038539),(1342,1139543212648317098),(1343,1139531116342493384),(1344,139100906021032),(1345,3481963),(1346,32342381569829139229523994),(1347,139104060407989),(1348,9335169527061367455956),(1349,1139543211641249949),(1350,3416427),(1351,851282596369686674),(1352,9335146996416699236506),(1353,139102986403949),(1354,1085497268072218825),(1355,12987016787981905428497),(1356,9187564032779745624237),(1357,1085491220020134095),(1358,1058466323049865370),(1359,12987016787981637378080),(1360,123708011454494),(1361,1080943079768596527),(1362,14020088508102268911676),(1363,27506087995559712257204238),(1364,9298276039463032750258),(1365,1040445326866129038),(1366,8486470663288824971407),(1367,8486470663288824971398),(1368,73450877631246095569395857),(1369,1013428127551529110),(1370,1094495120404332698),(1371,13577366650333239574576),(1372,1040449725315760270),(1373,968390482010407111),(1374,1013431426891849943),(1375,133605831123122),(1376,7084252354570109820987),(1377,118211594215559),(1378,995413729243398294),(1379,995409880751382726),(1380,968388282987135177),(1381,139102785249468),(1382,123709622509772),(1383,7084401006900703273116),(1384,968389382498336903),(1385,116562259968199),(1386,68010194893611054520688790),(1387,136904298930380),(1388,14508844000472858901004305),(1389,7084387452663326171179),(1390,747788327911460538984306098190),(1391,9298280542513307254996),(1392,123709890977992),(1393,1013430876934234263),(1394,136903694032953),(1395,4564076983260720467581598351704078),(1396,9187577558973267247304),(1397,9335147007963584798933),(1398,9335151511563212128460),(1399,1058459725174530187),(1400,1085491219147604166),(1401,123709555318944),(1402,614088989948012807706455433376),(1403,1121520013012082833),(1404,123709823721632),(1405,139104060407869),(1406,139104060383445),(1407,963886330949066886),(1408,977398780709625990),(1409,29319845722916825407553568),(1410,29319698112943136233275424),(1411,1094495120471548054),(1412,24181431311140196295327758),(1413,1094498968963555482),(1414,1753143),(1415,1058466322915647686),(1416,1837521980254511180),(1417,1139547611231617193),(1418,118211594494102),(1419,1094503917571219660),(1420,118209782145162),(1421,66499000698567076326113426),(1422,1292586425544015904),(1423,120410617782426),(1424,1094498968359362743),(1425,27808651491856696322809878),(1427,1013430876196315281),(1428,127007620407462),(1429,1121520016703504534),(1430,8634067138824709456076),(1431,9335174031209676570792),(1432,11806479192865420607517),(1433,23879015370781403396653070),(1434,9298244509318241820880),(1435,37781108803955435071840278),(1436,13356005721448725102666),(1437,62871485216827956612153484),(1438,1121528813870252208),(1439,9335174030111171772494),(1440,8855446081008154804368),(1441,29319698112917294823981078),(1442,29319698112917294823981070),(1443,70730683825120790760251596),(1444,10551803340134145040406),(1445,64987548258139110620332170),(1446,86871888756769),(1447,1982567),(1448,1040449725517127830),(1449,12765709902292852490266),(1450,62871780463815627778539664),(1451,114363102093451),(1452,136355147202666),(1453,29319845736440270149648410),(1454,1139539913509396685),(1455,1139539913509298381),(1456,7464521003396424265348751452274735),(1457,13577312604388663763017),(1458,131956831862896),(1459,34156139369260889183739936),(1460,623993417178057513059625566343),(1461,1085494518957400233),(1462,1824026575072108616),(1463,86444948020647964447080479),(1464,8670987639222433071242),(1465,15089945594790528114737),(1466,1058470171138973835),(1467,76171292834334579537576138),(1468,837765199746654355),(1469,56221766037669437796352171),(1470,1058459725509836934),(1471,118761685926023),(1472,114363102478471),(1473,8634058125577939419334),(1474,309519165923820841466545766479),(1475,8486475169637500305608),(1476,8486479672687237652682),(1477,39881018525342561399556333858569052186),(1478,75264635363109005894017224),(1479,1121520017039089872),(1480,9335137998014544224463),(1481,1884353),(1482,136901614297260),(1483,1121523315976634537),(1484,9187577560622870356153),(1485,1121523315976364201),(1486,1121529913046130869),(1487,65894353303314524758671559),(1488,2031671),(1489,73450914556265487358607560),(1490,8560329705974331457736),(1491,1040445877024596103),(1492,15975173127648921772049),(1493,1121530463808970968),(1494,8486439136440018600103),(1495,1139547611231781084),(1496,129758143275051),(1497,94904624852840169098043423),(1498,8671005660219488985293),(1499,1058469622188753101),(1500,76473745663680668939780263),(1501,9335137998014611030184),(1502,1121529911972389045),(1503,1058470171944542347),(1504,827043686533867342118183862342),(1505,74961665925842512922607814),(1506,9298276039463033012434),(1507,7564079388915934544008),(1508,1058466322848489614),(1509,6774948801943641015287354764525582),(1510,73450951463264431780536494),(1511,309520072249192106574746091552),(1512,29319845686895725909377038),(1513,111225787599529898595065903),(1514,986403780672577675),(1515,76473745650164372164190415),(1516,8707921672962785788108),(1517,1842040971433844776),(1518,1139544312227045589),(1519,129206643695786),(1520,1085473625149415592),(1521,132503232192657),(1522,1139544861982859464),(1523,98416425255046),(1524,1040450275608510671),(1525,9187491973536373014685),(1526,1121520016166224029),(1527,1121528814205984976),(1528,10551893412126692425745),(1529,2031798),(1530,9298244509318241714380),(1531,4612172457219889520669),(1532,9187573055923462799573),(1533,75263639076759851607670918),(1534,309519165813032273038830600224),(1535,104576695564619044209549341),(1536,9187568539678109270162),(1537,616567892340979451651708567686),(1538,5050916748228279694518374927663136),(1539,23879015370789649801011222),(1540,9003105606939157643476),(1541,343044507239979073989135101605219794280480),(1542,73148535450834849361936523),(1543,4206317070394803175430),(1544,1013430326641533073),(1545,123708816728209),(1546,1581102),(1547,569510452340436130371662635030),(1548,34155069322960886986653713),(1549,76171514199766513923891408),(1550,5132046386646391757549858316468368),(1551,8966158071747717619862),(1552,9187573047126564462797),(1553,1040449725516931207),(1554,9187573055923462873301),(1555,1085495618804547756),(1556,38884462676249622268006569637300264992),(1557,5111746643766496111482519551737903),(1558,30408402863224766256237706587844902943),(1559,136904298438801),(1560,66497856824778177679360139),(1561,1531991),(1562,4612208486017445355549),(1563,9187573055923462873261),(1564,12322933991431280402446),(1565,940939013525403965817992208413),(1566,1292568831210225696),(1567,1139544860908806301),(1568,9298240006267967611082),(1569,76171182131347190535807180),(1570,36271648864106050285371436),(1571,79169199546399),(1572,8855148803294063091727),(1573,1089990971021205705),(1574,13577366650333239771216),(1575,76473745650166570851860680),(1576,120960977616923),(1577,120960977551387),(1578,1022604971449958754996294475818),(1579,712762),(1580,75264524642109967228846280),(1581,118761685434451),(1582,34155991687204313848217632),(1583,12765709898993713274909),(1584,1139543212648267957),(1585,66498742345067554189582476),(1586,118211594018951),(1587,105563720646689),(1588,9187573055923462529205),(1589,1035945575932190859),(1590,113813212414094),(1591,136355146809450),(1592,139103053611165),(1593,76473450484245341574242449),(1594,136354476007629),(1595,9335169527061367455961),(1596,41875428411633556984606132144085139478),(1597,118761684885575),(1598,10552240204141474078734),(1599,8929206035155875692742),(1600,1085494518957547718),(1601,1085494518957662409),(1602,1121523315976626377),(1603,8966203116541158547657),(1604,132506990485703),(1605,1139543211977072800),(1606,76171477315286115515269330),(1607,1094504467595583690),(1608,1139544311555875029),(1609,1044962120432017577),(1610,1139544311555596466),(1611,116008611299462),(1612,1139514621117661341),(1613,1085496717980950733),(1614,2535585955985303143781221217329166),(1615,8892199941622528737425),(1616,716152614832693386),(1617,76171514199739022441808041),(1618,8966158069548157690003),(1619,9335142492817743012045),(1620,37783396411922745173442592),(1621,8892371093253520957623),(1622,8966176086146227085451),(1623,134702188298408),(1624,127008761258150),(1625,73450951463264434129682638),(1626,1040450275608019079),(1627,9335137998014275797193),(1628,29319845686869884500394006),(1629,1139543212648243401),(1630,8929215044004330766538),(1631,1085491220020101280),(1632,100610615795727),(1633,8929264583050610270409),(1634,9298244509318174744777),(1635,120960977158219),(1636,837756402579759239),(1637,8892344074404670046384),(1638,116008611340426),(1639,121510733349021),(1640,1040450275608092807),(1641,181974812164168),(1642,309519165923789306921090285597),(1643,8560329705972183711912),(1644,1139544862318362829),(1645,1121523315238314134),(1646,9187523510829668040878),(1647,1085496717980852429),(1648,1121528812594897041),(1649,136903762043084),(1650,1121523315976560841),(1651,1040450275608289415),(1652,8560329705974532849870),(1653,5111783787408652635010875847721104),(1654,76171514204273961841959128),(1655,9298280542513911234761),(1656,1085495068377948360),(1657,1139539913106604205),(1658,11806479192865622130720),(1659,1094495670428213395),(1660,11806479192865622065184),(1661,9187564043226314375342),(1662,1139547610493149365),(1663,616564265785070719723181252782),(1664,1135044011537080521),(1665,1139531116678127770),(1666,1121529912375042229),(1667,1121528812326477993),(1668,616566986089566322167060824244),(1669,8966104024150317392006),(1670,9335174025712856965339),(1671,1121523315305275561),(1672,1139544311086096562),(1673,7084346957107501006992),(1674,1121520016703463627),(1675,623997044361407791259610415304),(1676,7674777888649368551563),(1677,139100905865373),(1678,309514329630174497402702397472),(1679,9335174031209408135340),(1680,1094498968963309715),(1681,9335174031210750632136),(1682,5050916748228279694518374927654944),(1683,9298244509318174679241),(1684,1139539913509134509),(1685,130306826453197),(1686,9335174031209609765079),(1687,1008925627905630408),(1688,123159866687693),(1689,896341132625372885811989012527),(1690,986403230916870298),(1691,72544183090809514660061227),(1692,1982519),(1693,1139547611231699154),(1694,76473745663681218024734920),(1695,76473745663681217957617864),(1696,9187573052624927908041),(1697,75264598447103960252350638),(1698,819742003734659211),(1699,1139547611097399374),(1700,8634058125027780444298),(1701,1044962122311327951),(1702,1139547611231527100),(1703,8929237562002467578061),(1704,1058462474557808840),(1705,9335174029561080512725),(1706,9335169527061702992077),(1707,932325396946477190),(1708,113809252556943),(1709,8523373161384681005198),(1710,1103511116020621519),(1711,8486488680436113793171),(1712,7674777891399758135430),(1713,1121530463204868153),(1714,38884462597021459753742249635942359072),(1715,986399382491603098),(1716,76473708765686172778922184),(1717,8929237561452778873033),(1718,114363102224523),(1719,1058470171206344843),(1720,1040445877025063113),(1721,1053963273782313099),(1722,1842034374364004401),(1723,10551929453568162258958),(1724,34456489031063754745643026),(1725,113808983597131),(1726,819750800968704143),(1727,121510599155912),(1728,8855486620551492485288),(1729,1058460275534078091),(1730,1094493471136735379),(1731,1121529913046376658),(1732,9298244509318241714379),(1733,9187564043225576104141),(1734,1058460275534569670),(1735,76171514199766512648708300),(1736,1085485721589465289),(1737,1094493471136538771),(1738,75264598474127207284015278),(1739,1139543212648243404),(1740,37782879876059936313393181),(1741,8634058129426230091926),(1742,5132063720829772909830683879964879),(1743,708163969013839053447290413078),(1744,121510196502728),(1745,37781330205429361757511722),(1746,34155991763778153507848224),(1747,34156139369260888915304480),(1748,1040455772629557383),(1749,1044962121035997319),(1750,1089990971155439762),(1751,8523368657784717525126),(1752,1040449725315375251),(1753,9150666051479267909830),(1754,708167596529302768272017711126),(1755,819752450638798982),(1756,1067469673812541582),(1757,1121530463137489065),(1758,1589832797848731696),(1760,936862535436583047),(1761,8966090515553747280019),(1762,75264598469620858474914005),(1763,8966104026902922125513),(1764,1139534415481405600),(1765,9335137988668561154249),(1766,1139547609419407541),(1767,4169432591649756012561),(1768,95665095450673),(1769,9335174031760506552529),(1771,1121523865061171361),(1772,8855365002463449587776),(1773,76473745650164369345388712),(1775,1121523315305357481),(1776,76473745654662473696542925),(1777,1013430876934611147),(1778,74962367014719950362837190),(1779,116009685147786),(1780,71032730763038616022532234),(1781,136353335009462),(1782,1094503917571096746),(1783,76473524262211140770791631),(1784,579421832554398342737652990090),(1785,41875550224955186282662697170555494432),(1786,968387729405624455),(1787,37782916774043986778521632),(1788,309519165923712737481087778833),(1789,8523391176882903441610),(1790,1842004685268148230),(1791,114859759342597481028821024),(1792,37781330205425513064038426),(1793,1824007878944710662),(1794,123709890822301),(1795,1013428677374443677),(1796,1819489987075645487),(1797,100067437764751),(1798,8966158069548157419667),(1799,133605831155925),(1800,1094503917571219669),(1801,932356186829086859),(1802,981904030141407378),(1803,139102986346675),(1804,120960977551507),(1805,1121523865665241272),(1806,1044962122311000233),(1807,74961702841851407526166688),(1808,1589821252104241226),(1809,29319845736440270149992480),(1810,8634067138824708964486),(1811,968390482009923719),(1812,69823804979456633566838958),(1813,129207784546474),(1814,73450914551754191149842636),(1815,9039999095636198351046),(1816,1085494517749563561),(1817,14020088509751536082989),(1818,1013430876934512797),(1819,626470505961059946005140193440),(1820,76473081472792229632860314),(1821,1008893188419747873),(1822,986403230782185611),(1823,1884374),(1824,968388282986668167),(1825,9003105598140916899991),(1826,8080651300866537078923),(1827,1085481323207401670),(1828,313091682872998208164800610350533086134406),(1829,1499194),(1830,8265082710607321956496),(1831,986407629500252314),(1832,19647258443765338347929626),(1833,12987642854850899345440),(1834,1094498968695120058),(1835,8966135548799832473746),(1836,1058470170803470504),(1837,123155906789409),(1838,623994324019996184319509495980),(1839,1094498968963571890),(1840,73450582456316567458594962),(1841,9187564043225039036551),(1842,8523413684433464967302),(1843,41875103907943641509919635093391147024),(1844,968391031765778567),(1845,67707557569739948162424879),(1846,343044507118220237439298888728319677956126),(1847,37783138180027561815023688),(1848,1040450824424702118),(1849,986406529988247702),(1850,1040455773166624934),(1851,986402131404865678),(1852,102266997989527),(1853,69823804979453883109982342),(1854,8043708259925788049435),(1855,1302582),(1856,977399330801049742),(1857,19647258394225192691089440),(1858,1630414672719790122),(1859,1044962121573064870),(1860,128107534688406),(1861,1053944579064422543),(1862,127008760782983),(1863,8523382168583801094294),(1864,1040450275608436886),(1865,626471110239488793536271581352),(1866,96718677547955175890878481),(1867,117659959222411),(1868,1121528813870399654),(1869,8302030247448095752349),(1870,1040445877024710791),(1871,1040450824827379878),(1872,104576031409769848825667615),(1873,1049465171377447046),(1874,1035947225669755014),(1875,1121528814205796553),(1876,927828394320977935),(1877,13577312602188029493265),(1878,41875611087037464098909102294173999118),(1879,1121528814205788361),(1880,1094495670428688586),(1881,86446239720617418101612558),(1882,7600896314770914394139),(1883,8855274911783164182555),(1885,1085496717980573866),(1886,119861130215514),(1887,71032730812567764683939986),(1888,12322934001327489499150),(1889,41875428490876228158385511650449162254),(1890,1121530461661241528),(1891,7600923336362504347663),(1892,133055739748507),(1893,9298276039463032791218),(1894,69823804974949733793865862),(1895,1094503917571063974),(1896,1094503917638443174),(1897,995415378779332754),(1898,9298212975317508284491),(1899,1085495068646342832),(1900,554663635604325655665584472097),(1901,1860030631871332366),(1902,1139543212648366256),(1903,111234162421339913628229664),(1904,8966153565948462940307),(1905,1121530463204679852),(1906,76473450479738995181469876),(1907,1139547610761625714),(1908,1139547611231649965),(1909,96718677547955176427749399),(1910,7969961829223346978962),(1911,8265069173412978876431),(1912,1139540462124204220),(1913,1058466873409249419),(1914,9298140911124588765262),(1915,8855364983772758269967),(1916,12987016787981905813536),(1917,1094498969366208720),(1918,1085466478122467473),(1919,12766097227253968789533),(1920,1121528814205984944),(1921,8597223194671640666322),(1922,1139544311152943261),(1923,42041764549371168404957674997466751155),(1924,7464550728467797728579036809797680),(1925,1085491220020134100),(1926,1139544862318485692),(1927,1139547610761887925),(1928,986402131270672523),(1929,12765628834750780792858),(1930,11585037196439035723823),(1931,9335174031210683383981),(1932,8855274878243026100282),(1933,9187460452737296728210),(1934,1139544861982810317),(1936,13355929156955920621615),(1937,1094503917571219657),(1938,1085497267669303441),(1939,65894353330339971014918343),(1940,8892398125847945208020),(1941,571983915489858026226276548746),(1942,75264598447103409489789108),(1943,9335174025712856998109),(1944,8043694749126906568850),(1945,972895730301067431),(1946,1013423729169260689),(1947,134704335896755),(1948,1121529913650462901),(1949,1842003587098837032),(1950,8597218685024632193230),(1951,123709823844433),(1952,8892344068353730928655),(1953,623997044324487282064853745838),(1954,9187537015030876397771),(1955,8855364996965891448886),(1956,1013428127618662560),(1957,1581110),(1958,8892375602350840471697),(1959,126456320155706),(1960,1058466322848104590),(1961,9187573052624592257192),(1962,9150666051479267508390),(1963,9150598488137800417440),(1964,8707921672960638042284),(1965,123323420671523352985853984),(1966,9187491979034602627275),(1967,8671005660219421343883),(1968,960756330244797690802749276192),(1969,13355924648408021327914),(1970,9298244509318241714317),(1971,819742004003135622),(1972,616564265231213465769741869088),(1973,37783211917454912755327005),(1974,9335169527061702738093),(1975,1013431426757615773),(1976,963879732268687506),(1977,623997044361407791259945992392),(1978,1099011914909573335),(1979,1094495120471548039),(1980,118209782145054),(1981,8892299034010014261387),(1982,1044962121572728967),(1983,69823768112992283472289931),(1984,8855148803289835233310),(1985,9298280542513306992820),(1986,1094495120404078731),(1987,76171514204273961841959112),(1988,1302574),(1989,105565397712954),(1990,10551929462364255281166),(1991,8043618172539943247899),(1992,12322906976431257542670),(1993,9187518994033014792304),(1994,75264524642109965081100456),(1995,1139547611231748280),(1996,8265123242997524987979),(1997,117659959279639),(1998,134702590951592),(1999,7600923335263932358715),(2000,8634004010904221769771),(2001,225322920576877649162462814222),(2002,66497524733845255006347404),(2003,24181431311148993462222862),(2004,225322920576877649162462814225),(2005,85768014356507),(2007,1085494517682217105),(2008,1094495120403939478),(2009,1094502817254269082),(2010,1094495120404390089),(2011,1139544311555645621),(2012,11806425149670160719904),(2013,1621361843598065703),(2014,1072128616654514500039738646542),(2015,23878388113937700028153887),(2016,34156139261156903793131568),(2017,13577312604387052888081),(2018,2398328957001978265617),(2019,1080969473349263407),(2020,792357796103220073476047437872),(2021,13577312604387119996975),(2022,73148535495876896238436553),(2023,12987485177736650776608),(2024,8523368657784785199302),(2025,86441553675605619815735313),(2026,9298280541962477576307),(2027,616567892931432919337413492890),(2028,1121528813870227632),(2029,14020088512500382269497),(2030,106390084321065885076029457),(2031,70126220951324129169359015),(2032,136355683876942),(2033,1058466322915647623),(2034,1085487920612253835),(2035,1121530463808970936),(2036,1139539912234213546),(2037,1085496716705767594),(2038,1085496717511073962),(2039,72845898154042524701949985),(2040,1013428674152865937),(2041,13577312602188029632529),(2042,8966135553199758000274),(2043,7708172341677700124820318760296474),(2044,34457669766817254902169618),(2046,18136064199188363872485390),(2047,1121529912375124149),(2048,1751930493697449994),(2049,9335137990317962666160),(2050,1013430876934668495),(2053,1121528813467697312),(2054,1139547611231649980),(2055,86742825904327642453377050),(2056,1121528814205984849),(2061,17833574498879822037737478),(2062,9187564039926302974112),(2064,1121520016233332893),(2065,1139543212782420168),(2066,9335174032310597722319),(2067,9335174031210683621558),(2068,1085497268072161446),(2069,1823983689688825871),(2070,950361788171845811),(2072,1099011915513651410),(2073,1139543212648169648),(2074,1085491220019675281),(2080,9335174031207529119901),(2082,1139544311555612853),(2083,9335147005214604058805),(2084,8855491110951476633678),(2088,86441553765684210439553055),(2090,309514329630174494103362068497),(2092,14206428078128464511811598),(2096,14942272553111431372815),(2098,1121528813870096557),(2100,9187577550176570228920),(2101,1121528812259319953),(2102,136351656190009),(2103,10551893420373096783894),(2104,76473745663672971553325268),(2105,9335110971468507898056),(2106,111230030706451772110012464),(2107,874058210368691508877979942944),(2108,23878683284360327426474001),(2110,7600923328665922953231),(2111,279807093454708262015361998880),(2112,34155991763780352463994912),(2113,104576695564622343550132250),(2114,9298140877039728304144),(2118,10588994084000590200861),(2119,8043708243427744768027),(2121,1059696320886729280101571313679),(2122,136351656935452),(2123,1121528813870317752),(2124,39880734527046500988218038830977089672),(2126,981886983952621703),(2128,8707655931444491026493),(2130,264946673867810079443064709137),(2131,1085494517749383337),(2132,131956831314032),(2133,9335174031210683146397),(2136,9298244509318241558704),(2137,9298212975316300472413),(2139,1945623766286172220),(2140,5050916749743348250800121921994896),(2143,8043645193034236928064),(2144,9335174030110903369933),(2147,309517351944682983435171766286),(2150,5801308950768048777645503533146144),(2151,3579078221848289452046),(2152,136354073067610),(2153,9335174025712856735933),(2154,7600896314764337471503),(2155,614090803558139169737283010694),(2157,6369300612288459074867893543829551),(2158,747786513489713412628992614414),(2159,8855491099955487432747),(2160,41875550224941885146564326238527291406),(2161,138555109589116),(2163,128658296430698),(2164,136351925583930),(2165,8855473062466562695215),(2166,126458468679770),(2167,5801348568476083368658189708288032),(2169,86867928686625),(2171,136355549462640),(2172,1884215),(2173,1884342),(2174,2031830),(2175,86871888371745),(2176,9150566947541339070491),(2178,1094503917571096749),(2179,9298086840441269624910),(2180,113252852031503),(2182,131947905556559),(2183,131955220553809),(2184,12987588805058301231136),(2185,123155906691105),(2187,136353804419100),(2188,8043708236831480209423),(2190,1982551),(2191,136355549724784),(2192,940910601039015841510602686524),(2194,76473450479738993235148974),(2196,8117414155483744403483),(2198,136354878406714),(2199,708167595791243854139286085654),(2201,8117553796212875042955),(2202,136349106462736),(2204,9298212957725321977899),(2205,1040450275608486038),(2206,1058470170803527819),(2209,74961665925842512922607687),(2211,9298244509318174482601),(2212,596757829619378413292138127536),(2213,113257281757265),(2215,34564106502593652944883161886815764614),(2216,12322888955985366671374),(2217,111527207249060129654824974),(2221,9039945046393288827087),(2222,1040455771018895529),(2223,117658348314654),(2225,1085484072322023566),(2232,8043483056850581823504),(2241,1499182),(2243,76170370064718250629636177),(2244,1884281),(2246,73450730016758360065032392),(2248,11584825526706189361181),(2249,11585118260681968443421),(2250,264943046905883795369207521306),(2255,981871590654828571),(2257,708171221535739103332985470998),(2259,18943669410329915909079727572120764447),(2261,1058466873409659027),(2262,76171182131347190535807123),(2264,100949475383920686996774982),(2265,1499200),(2269,71032730817082911062605962),(2270,10552519427318371049494),(2272,911220587444230069240163860512),(2273,1139544310817661106),(2275,1139531116342124698),(2277,856725237389638869256136818714),(2278,6369290704535133481679323430084634),(2279,2031846),(2280,91282533105685083189534734),(2281,37783396411922745173434400),(2283,9262120979),(2284,91277847339953085911261215),(2286,11806713413031996907552),(2287,1085484072322023622),(2293,2170378777931900061016850704842769),(2294,85766269542459),(2296,1139544861915750605),(2300,1139534415280079048),(2301,1094498968694874259),(2304,777488611213829415970521333810),(2305,8560329700476840362167),(2306,8560329700476840386743),(2309,8302021239699354034383),(2310,8966158070098450620623),(2311,8302021240799134081227),(2312,8670983143871089336523),(2314,9335147004664445804751),(2315,1040449725517127703),(2317,1531950),(2318,70730683838633239379574991),(2321,8966171583096624423118),(2324,73450766923757856256327884),(2327,75264524642109967430238414),(2330,1135009371148263485),(2332,76473745663669672883962017),(2333,69823804979453883109859462),(2334,70730204160229230425260170),(2335,972895731106586825),(2337,30908242657111673064529238687224348704),(2338,73450877631245545411035336),(2340,1058470171273437386),(2342,5111761502069282085085689812615227),(2346,12765561280206010277919),(2348,27808651527885493341773846),(2354,128658296979562),(2357,123158188507169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x392c67c8e5311e5 0x1f6c3ec87711326 0x36ac2e382810c8a 0x49ac1c588212366) (w 0x27ac41a80b306fe 0x18c6731851b071a 0x1d561bf838d24d5 0x171c318830f18b9)) (q (w 0x46cc14087551b56 0xc32318c38b1042 0x28dc36880210cd2 0x285e28d8da903ba) (w 0x10a421c8ee90241 0x77476785c708be 0x28b45ca8dab07a2 0x285c18789550eda))) (q (q (w 0x148d9863108ce 0x2cc3aa838b1042 0x29bc8774b259cc6 0x2c94038808f04ba) (w 0x25543b48917125e 0x119c74e8a17061e 0x46cc1c282810c62 0x20841e881dd1d9e)) (q (w 0x20d405987550716 0x22d45c1408f9cc6 0x31747c946318b2a 0x1b42b48597030e) (w 0x27474582a510ee 0x10a43688465061e 0x52c23d868715d6 0x70431884670912)))) (q (q (q (w 0x3b3c28d808f1a0a 0x17741e881dd06fe 0x148d98dab0b8e 0x447473180b3070a) (w 0x398c05980b91056 0x247a047ce3f00db 0xe62059ccf51232 0x139a152c18717da)) (q (w 0x299a214c08f0a2e 0xff440f451b8042 0x5a41548a310d6e 0x1b2c84e80ef061a) (w 0x193c5d78385173a 0x1d544108dad0b46 0x103c6c6843b087a 0x27401181b107fe))) (q (q (w 0x128c6d080710136 0x39045c08ce30a32 0xf3c5688e691bea 0x1c04784e70212) (w 0xff6214806d06fe 0xff423e8ce309cd 0x1b441843fd811e 0x97c2d68da48c63)) (q (w 0x162c3d889d91f7a 0x1adc0388a2a8d6f 0x20f235bc50706fe 0x216c73683472082) (w 0xc3c35b838d0682 0x1ec43b883a1073e 0x21dc214837f0b16 0x141c1e7825707fa))))) (q (q (q (q (w 0x42456884b109ce 0x2d3c35583851056 0x11245d746b78c62 0x3acc0b5816900de) (w 0x14fc17f803500e2 0x1dbc48b89930b0e 0xc5c1d080ef0ed2 0x21dc0038005061e)) (q (w 0x141c73483cf07fa 0x10a41bf84e70362 0x2b44258838d213a 0x3ab201ac3850212) (w 0x363421d8baf04aa 0x1b3c6718da10b8e 0xc345158f3700e2 0x12c428c850706fe))) (q (q (w 0x1bc0e98bac80df 0xe3449c80351702 0xf3c56886b708ce 0xe1441584e70212) (w 0x10a403686ab169e 0xd6318825707fa 0xe841ce82772141 0x4247348e2680df)) (q (w 0xd601a808f03a7 0x23741c2838d1ac9 0x10a401a88ed0502 0x74c1c5882107fa) (w 0xf3c1fe8a2a811f 0x9560e9842909ce 0x3634208820b0fed 0x226c46e808f1f52)))) (q (q (q (w 0x21945a783850962 0x74c40882550136 0x4241e78ad119c6 0xa0403688e909ce) (w 0xff4214803511da 0x233a047c38b1042 0xd4474808f0d56 0x1b41c588210852)) (q (w 0xd621487552366 0x22ca036c66510d1 0x23e45688090af6 0x36920e9ca330e05) (w 0x42456842558502 0x10a6191830c87fb 0x18c620f8d6d0c05 0x15a332c37f0731))) (q (q (w 0x2d5c209805f1ada 0xe1491a405f8116 0x1c0e5db8acc8d6f 0x6123aad0d31dc5) (w 0x395a3fbc12f0112 0x2a41ece6509f6 0x26c04b8a511c1a 0x119c5c78696916b)) (q (w 0x285e1f0883a919f 0x33446ca81b71651 0x110467183b907c2 0x1a1c91441b7805e) (w 0x60c58f8fd719c6 0x5c20c1c4b1183e 0x1a240ce8fe705be 0x3d946cc884305ba)))))) (q (q (q (q (q (w 0x124410885af0382 0xa7c14b82911042 0x9dc28985d5053a 0x20ac22685250002) (w 0xa7e35488370d5e 0x27644b4838320f9 0x8442d78f630f92 0x167414f8277089a)) (q (w 0x16e468e882e9467 0x145c283828f104e 0x299e13b86af1056 0xa7c5338a331041) (w 0xa7c1c78f42853f 0x34f42f5883b05d6 0x20dc22685250002 0x20ac28c85130d52))) (q (q (w 0x36da14fcba10d5e 0x24ac768838f07a6 0x451c4cd8be09467 0x28cc14f883294cf) (w 0x1aa441b8ba10baa 0xa7e17586af1056 0x113414f81831059 0x20ac35488371742)) (q (w 0x362c671429f8d5e 0xa7c7ec8ce294df 0x1abc4158a6f1052 0xe3c0db429f9742) (w 0x47808b3d0922 0x38bc64141838306 0x6de5fa83b907d6 0x282c270861b06c1)))) (q (q (q (w 0x425c10085d51466 0x2cf453881829467 0xa7c5fc8a331dae 0x1abc4158ba10baa) (w 0x60e354883705d6 0x282c1dc8d41036d 0x3f646718bf91756 0xa541c841b78baa)) (q (w 0x138410081c10516 0xbac1c8429fa12e 0x34f42d08a67064a 0x146428985d519e2) (w 0xc940c181b7053e 0x1abc41586a9106e 0x3f7c2df44e185d6 0x20dc0db85d509c2))) (q (q (w 0xbac357882b0d52 0x13d413485c289c3 0x1a247f382d50ce6 0x1384146828b0382) (w 0x20ac2ea81b7053e 0x1aa441b82eb0d5e 0xee20c1c183064a 0xd24807429f9caa)) (q (w 0x60e0c18ba085ab 0x39ec6be80271be9 0x31b41dc44e19cea 0x48747918d7e9467) (w 0x41e6845d1fa2 0x29c4487920c94cf 0x43e2537c00114ce 0x390c36841838306))))) (q (q (q (q (w 0x1b4473c867495a3 0x1a1c56884fe8ceb 0x19d427f4ad18952 0x89a33ac4a90d0e) (w 0x187c0ae865304ce 0x57623e8feb0822 0x4632133c5e11361 0x2e1a2f0c3b50a26)) (q (w 0x12d454749b1a47e 0x2c963428d3b0ce2 0x1d2a2c6cc710b19 0x20525c0c2111ec6) (w 0x44645c088c300f2 0x20b47d5832a9703 0x1dc4387839d05da 0x49342c38a1d0f62))) (q (q (w 0x34ca176c1831462 0x20a43d38b670ff6 0xda445e4a1d8b0e 0x255c85f8da70502) (w 0xb7441085c7143a 0x40341bc838f0c12 0x41768685175e 0x145c2838183064a)) (q (w 0xe0c357882b1742 0x1aa441b85a10b3a 0x22d46ad4369a1f2 0x307c4e38b1e916b) (w 0x2a3c16c49578962 0xffc76d42d9857e 0x302c02b87a700f2 0xddc121858b1cce)))) (q (q (q (w 0x5fc34b8fc70682 0x5ac3ff816f1042 0x19e434480ef071e 0x141c0c189890ce6) (w 0xb6427b83830a2e 0x4140058063025e 0x255c1b480010202 0x2e8428988b519c6)) (q (w 0x20ac354883721f2 0x5ae17583250d5e 0x2b744b482ef1f91 0x1dc44ec87fb1702) (w 0x3f1c2c587b10f4e 0xb660c183250d2e 0x23fa177c19d0fed 0x1fec5168f210c86))) (q (q (w 0x2ebc3d387ab0c12 0x1a5c7e382d90b16 0x60c1c7882105de 0x16741c185170a0e) (w 0x255c00083690b42 0x2e8428988b519c6 0x20dc357882b21f2 0x162a3fbc16b0d52)) (q (w 0x23434b8fc720ee 0x75c3678205005a 0x7041a088210bba 0x4034782838f0c12) (w 0x141c0c18baf1dd2 0x41b483830a2e 0x144c45a8ce312ae 0xf4c28286671742))))))) (q (q (q (q (q (q (w 0x5ac87c87f70016 0x1aa441b86af1056 0x28b40c18120805b 0x4262090c58b0f56) (w 0xc3c0fe81fb00de 0x4842e386cf0b86 0x1e9c3b889a52396 0x112c233858b0f62)) (q (w 0x2340c28633022a 0x8b416c819d00d2 0x199c016838f1042 0x2c1e985050946) (w 0x145c2838183064a 0xda42ce83830a32 0x1fdc215816b0002 0x255c2d08513116a))) (q (q (w 0x20dc87c8ba119c6 0xb6357882b0d52 0x19e4233887d1815 0x94403886730896) (w 0x3b406d834106ee 0x1a40b4816d030a 0x60c19282d9033a 0x16741c185170a0e)) (q (w 0x16843fb842b0002 0x338c4ab8369025a 0x43e45d08513116a 0xb425a85050776) (w 0x20dc357882b02d6 0xe7483a406f8d52 0x1ec43d58771145a 0x67434b8fc70b16)))) (q (q (q (w 0xd0406d830f02d2 0x26247cb86090892 0x60c0378baf201a 0x41c185170a0e) (w 0x338c4ab8369025a 0x16d45d08513116a 0x5ac01684b50a0a 0x1aa441b86af1056)) (q (w 0x1ff2016cf8921f2 0x20ec419806f9bf2 0x4032046c183106a 0x3e9433b40db964a) (w 0xafa076c4b5025a 0x8c33880bd0546 0x171473286c503fa 0x3b472b84f50b7a))) (q (q (w 0x14641928ce300d2 0x20dc00082ed033a 0x141c87c81830d52 0x1abc4158ba10a2e) (w 0xe3c016838305d6 0x4f40808e8e8047 0x335a076c4b11cc2 0x1a243628b7b0376)) (q (w 0x2c5c81886771c56 0x12d473d8d3b0046 0x3b41c78ba1000e 0x20dc19290f9005a) (w 0xbac357882b0d52 0x16f436287ae8243 0x8c096ce5709ea 0x38a400080db0242))))) (q (q (q (q (w 0x43e40768513071e 0x20dc1928ba1005a 0xbac357882b0d52 0x6ec3628cd68047) (w 0x12d471582272062 0x4860968ce30012 0x23445c8b611161 0x162c3d58a2d0242)) (q (w 0x406d80230d2e 0xe3c41080ed1c52 0x1aa441b8383005a 0x141c87c8183064a) (w 0x20ac5d085130a2e 0x145c41782eb0d5e 0x8e5d086af1056 0x12a4016c3cd1465))) (q (q (w 0xa243fe408d97d2 0x48672186d281db 0x4b62548f030ce9 0x338c1dc88d909f9) (w 0x13f42da8a54827b 0x16d4070850482d7 0xaf20cec66f0ce6 0x1b1427e816b0b6a)) (q (w 0xacc7fa416b833a 0x8166de858883fb 0x1c52116c1a70935 0x407457042a38dfa) (w 0x46ea16cd00b0aae 0x14fc5e842ed977e 0xda629e853907fe 0xffc3d386d70a69)))) (q (q (q (w 0x4540bc8b09122e 0x48c006436986d2 0x2b46ff8353019a 0x28ec1cf817b02f2) (w 0x1dc439a871f0fe2 0x15142c487b10f52 0x19ea006c07504fe 0x1e54363442b935a)) (q (w 0x1edc2ea86e88893 0x126e3b2800a8897 0x391a224c4492065 0x1dc1e04633878a) (w 0x80c0fc85c28ceb 0x11ee23d8d8c8407 0x41941bb46d7959a 0x1c5634f88388dfb))) (q (q (w 0x2b3420889bb2311 0x1e5641485171072 0x1fde41885170e29 0x9ac058838d1429) (w 0x39d48a4867f1c16 0x19642d382451282 0x356c21c83cd0a2e 0x52c3fb89bb081e)) (q (w 0x91656688290a22 0x207c3fe8fef2149 0x3a7471380b91042 0x209c412800b0716) (w 0x20cc1bf8385194a 0x20dc2fa882d1052 0x104c2078439048a 0x20e456687f71376)))))) (q (q (q (q (q (w 0x1444414814b0a2e 0x1444414814b0f2a 0x916623881e8173 0x9947ac83850be9) (w 0x187c2d089ff0482 0x9ae34e883684cb 0x194c28b883904ca 0x144452c8acd0c3e)) (q (w 0xfe441342658fee 0x9aa1fcc355069e 0x1e5657084451966 0x145c4abc26b1071) (w 0x379427a8c8c938f 0x145428b86d9138e 0x99613287f70a22 0x89c4e3c38b0be9))) (q (q (w 0x27fc2ff84190666 0x188c37985a10bfa 0x1444132883b1ad2 0x2e422687f70f2a) (w 0x145456685171072 0x17f628b865684cb 0x16741a482111509 0x2f144138821022a)) (q (w 0xdfc1c583ff1c9e 0x20dc4118eb10962 0x144436c869d0d46 0x209441985171072) (w 0x145457082650bfa 0x6b40dd8b3a8caf 0xdd45678505014e 0x2c06f89c902b2)))) (q (q (q (w 0x393c4e686f3150e 0x10dc21e843b1846 0x3ac4258838b082e 0x1a7435188371046) (w 0x145c41c8511159a 0x2b842fe80b9089a 0x195c41d83930a2a 0x209c1bf85f4814f)) (q (w 0x29e28b8839014e 0x18a437983a30ca5 0xa0c1bd415994b2 0x1e40ac883508e2) (w 0x2e428883811042 0x17f441282651066 0x2c9c3fe80a7105a 0x56628a89bf159a))) (q (q (w 0x21c09281871435 0x208440f8281234e 0x1a8c411838b071a 0x2e428b88390d3a) (w 0x20942d482651066 0x209c053882d0bfa 0x1e14613415982b2 0x18a43798a870c9e)) (q (w 0x26fc0ac883514b2 0x5662888acd0a2a 0x20741d1c22d0ff9 0x2e41088d9920f2) (w 0x105e1a482651066 0x209420b89c71041 0x20ec053882d0bfa 0x105e28b883902b2))))) (q (q (q (q (w 0x207c4108079218d 0x68c1c087fd103a 0x105c4138b270352 0x99441980b9159a) (w 0x56441d80a7105a 0x9aa20bc67f030e 0x144452c841714ce 0x9ae05385171072)) (q (w 0xa241b28fdb1f81 0x1a8c41191b30692 0x207411687fd08e2 0x9ac41a860b17ee) (w 0x20b420281591076 0x20e42fe8825014e 0x2e413288330a2e 0x29e28b88392312))) (q (q (w 0x165478584a91361 0x3dec00540b99536 0xed47bd41599b86 0x29c05c8b4e84cb) (w 0x2a84413426b9062 0x1dc439a8b31042a 0x60440f4365830e 0x2a46eb81ac882f)) (q (w 0x5cc000855b014e 0x209c846906e8153 0x1ff47a681ab1042 0x3cc0c388290152) (w 0x156c40e80a7160e 0xc3c58384170002 0x33bc4cc8e1b0002 0x1040a783b30bbe)))) (q (q (q (w 0x473c41d80a704d6 0xed40ac8cee8153 0x6b43568f4a84d7 0x4644774417812e) (w 0x604413881f1662 0xc3c0798187074e 0x134c26f8b2b0da2 0x606053898f1536)) (q (w 0x39fa04fc28f013d 0x105c04f80a10d5a 0x72c68a84610162 0x20b440e81810772) (w 0x250c13587f51c0a 0x2a454d898f090e 0x20ec0538831239e 0x2a61e68fd0813f))) (q (q (w 0x270c5374181890e 0x2b842eb858e8397 0x13f426981cb18fe 0x1a7441c41cb8b2a) (w 0x299c41b8ced04d7 0x16540e583c915c2 0x42da0e5c0a7013e 0xa3e2a4836507f2)) (q (w 0x19d47e2921b1049 0x38d40cf8827103e 0x604414828f103a 0x72c24c87fd013e) (w 0x29c2cb81871076 0xc3c33c8b2b01e6 0x425c5d58ced06ba 0x67e053809f12ae)))))))) (q (q (q (q (q (q (q (w 0x13fc5bf8a1913d1 0x67c4168ae1094e 0x12342498a59014e 0x8547bc419f8396) (w 0x1e440c388230e6a 0x422885970d46 0x29c4199245105a 0x3bb2147c0f31052)) (q (w 0x2c845178ae3057a 0xeec14785a11caa 0x12a441c84ff09fa 0x124c3fe819f17f2) (w 0x72c233849914b2 0x27e053809f0302 0xafa0cfc55914dd 0x13fc78380e1060e))) (q (q (w 0x12348e184a91c2e 0x67e0cf85951e16 0x1644000894302b1 0x2e44df85590ace) (w 0x29c04f8783033e 0x5665a788308173 0x28643e641cb8172 0x3c2c24684a71a06)) (q (w 0x27c05385590b2a 0x3c2c3c4826a851f 0x29c04f8cc3137e 0x2e414788370396) (w 0x2e64ff8836813f 0x20f47a9800115a9 0x2e5c7d9812d1cf6 0x240028d430b42)))) (q (q (q (w 0xf847978a0a8397 0x20cc2d7883b051f 0x20dc41082810396 0x43ec354838f1742) (w 0x209c04f8835014e 0x72e4118389104a 0x3dfc00085552451 0xe9e7da8ae086cb)) (q (w 0x165c91c85af1075 0x2ae46f680011066 0x208414090fb1742 0x1443548837071e) (w 0x208c0e5813f00a6 0x20d41c48825104e 0x14e1c680a7013e 0x34e20e5cab51a71))) (q (q (w 0x20b41bd88331bda 0x208c35688310396 0x208443b8471071a 0x12c02687fd1052) (w 0x13c0448097012a 0x27c41a805300e2 0x14e1c48825104e 0x20dc6688d930015)) (q (w 0x208c04ac6a921f2 0x14e0538053071a 0x3cfa0e5c3491075 0xe5440e86450ade) (w 0x27c41a80a7068e 0x2ea48c14395904e 0x105e2b7859687f3 0x165a21ec1870732))))) (q (q (q (q (w 0x29c0c38399016e 0xab4001449380a6 0xcb4001c011007e 0x2d2433d9193007f) (w 0x456c67542ad822e 0x2ff42e38adf0d9a 0x1ff42ca828908ce 0xab440e822d016e)) (q (w 0x111c3b489170eba 0x29c272883b0692 0x207c413809f106a 0x20e4354882300a6) (w 0x1a9441884930d3a 0x2a4c32142ad906e 0x209c04f88350512 0x14541fc87da8a2b))) (q (q (w 0xdcc3fe859508ce 0x207c413822d0ade 0x37340e0849300a6 0xcaa1fcc0a71a1e) (w 0x1d745a4867b007e 0x45c2238769122e 0xab41fc881d068e 0x208c41888390926)) (q (w 0x139435486a50d3a 0x207c413809f106a 0xfe412883700a6 0x209c1cc818f0745) (w 0x20e2156c053103e 0x1a8c16a853f142e 0x3cc092891f24b2 0x32d4251882d1046)))) (q (q (q (w 0xe8e5bf8f7719ce 0xee4570843f14cd 0x14fc7b4812d0bb6 0x45455a882c87f3) (w 0x1a0c48e867507fe 0xe7441487fd0ed2 0x1a1c1879005091e 0x14c40f86cd0daa)) (q (w 0x27c41a803f055a 0x165441388250692 0x123c0764493814e 0x124c2e3812d17fa) (w 0x20ec1fc859508ce 0xab44128827051e 0x29c04f8835007e 0x4b61c58bf281db))) (q (q (w 0xfe657585a11921 0x2076c0ed0259 0x15ac2ac83651b5e 0x323c49791d086cb) (w 0x3f2c1ff87690c12 0x1e443ed84532382 0x20a43fe8a3d1752 0x16548028467091e)) (q (w 0xa3c1fc883906ca 0x209401f82ad0746 0xa040538053103e 0x20d441380ed1042) (w 0x3cc5834365813e 0xfe6828906f105a 0x2fa40798d0b2379 0x245c1fc88292276)))))) (q (q (q (q (q (w 0xd9441d8cf90ed2 0xe8c07688210502 0x2094029881f104e 0x27c41a803f055a) (w 0x14fc92a40ed814e 0x13fc41c84a3171e 0x1ff4079869f0912 0x207c4168fd3123e)) (q (w 0x29c156882500a6 0x269448b80ed1062 0x2b84628817686cb 0x12c45838dc701e6) (w 0x207c053891706ca 0xd96156803f00a6 0xc3c4f585c90729 0x33e47dc83a11076))) (q (q (w 0xa041b287690fa2 0xfc1568825104e 0x20c4053809f106a 0x3b48e7436581da) (w 0xd940968820872b 0xd2452f8cf4825b 0x18fc6e1810a8747 0x282c58989bf0716)) (q (w 0x14fc4a183a31076 0x4b46e290050296 0x27c05387690fde 0xfc4128053104e) (w 0xd9441080ed055a 0x3b41c590fa825b 0x1b521b2c3651042 0x123c03744939cf2)))) (q (q (q (w 0x460a037c83b08ce 0x43ec1b2882907f2 0x2094029881f122e 0xfc07680a7055a) (w 0xf840378b8e86cb 0x27c41a80a71b8a 0xab401f8825104e 0x3b4418871501da)) (q (w 0xd2448e87fc80df 0xf845c7883b091e 0x20b409283951b8a 0x29c037883314e6) (w 0x207c413809f106a 0x3b401f882500a6 0x1be1b2812d1052 0x55418a84cf059d))) (q (q (w 0x33e467a86e1022e 0x156c41d881d246a 0x10400083db0ab2 0x1fbc096806f0a7e) (w 0x3b41b287690e4a 0x209401f8659055a 0x209c04f8835014e 0x486a01fc053103e)) (q (w 0x5dc48b87691f72 0x2c1c2ad80f30732 0x209c04f8835014e 0x10601f8053103e) (w 0x20e415380190119 0x208c87d86a31efe 0x29c0208001070a 0x34e44114041807e))))) (q (q (q (q (w 0x3b601f806f870a 0xe1487d40418082 0x301c90d412d807e 0xf0c07983ff1052) (w 0x2c1c5708ab50776 0xe6408c882d1386 0xfc029881f103a 0x299a08cc0a7022a)) (q (w 0x381409680010902 0x3b408c812d8ab6 0x4b440e40418082 0x20ec413804106aa) (w 0x3b405b815881db 0x20ec0208355103a 0x3f340ac4041904e 0x1042ac89bf0ad6))) (q (q (w 0x42c0128dc081db 0x12046e18ab3070a 0x26fc2ac80ed0002 0xfc02980a70082) (w 0x208c15c921a804b 0x483487d4041870a 0x29c41483850296 0x207c020882681db)) (q (w 0x61c04f883500a6 0x942ca80ed0b2e 0xfc037803f014e 0xfe77f882c804b) (w 0x852020c3a70001 0x92029c077067a 0x270c01f406f86fa 0x1cb41dd8a0709fa)))) (q (q (q (w 0x207c08b8bf1141e 0x68c40e883b0ffa 0x38d491c81870356 0xdfc05380410b2e) (w 0x20a40378825004a 0xdfc4118d3908ce 0x1c9c69c403f804a 0x13f4071810b1992)) (q (w 0x283c1ff83bb0a06 0x11c403b81171612 0x68c40e87fd103e 0x166c3ab81870356) (w 0x29c414803f0b2a 0xdfc411809f106a 0xfe0378825004a 0x347c331836d0b45))) (q (q (w 0x3ffc1bf828f0d0a 0x29c05490fa8083 0x1be01f802506fe 0x34e204fcb930049) (w 0x27c5f480ed8952 0x29c01f806f0296 0x2e84012837f1046 0xfe012837f1046)) (q (w 0x1be2d08c9b1c59 0x278a04fcecf106d 0x1ffa053c5410a86 0x3a5c177411985c6) (w 0x20ac3578822825b 0x5666a6883682ab 0x25435481a399c6 0x256357882b1742))))))) (q (q (q (q (q (q (w 0x43cc1c6882321e6 0x5b40008d38854f 0x208c153805b025a 0x14940c390f3071a) (w 0x4bc04a412d889a 0x43cc1c68823025a 0xc3c3048fc0812b 0x452c1408001175e)) (q (w 0x177441a88371f2e 0x2e840c186a91056 0x208441186af21f6 0x1494879838d071e) (w 0xdc40e08341089a 0xe24412809506e6 0x20bc87983930332 0x38ac14f40958b72))) (q (q (w 0x20cc1058d410b42 0x20dc14087bf1b46 0x2e840c186a9106a 0xd24357882b21f6) (w 0xe241c788251042 0xe3441180951076 0x23204ac82f21e6 0x2944555841319c6)) (q (w 0x2e8441589831572 0x208c3578d3921f6 0xee2048c091071a 0x20a2096cce315a2) (w 0x16e487980950122 0xe340aa4091905e 0x328204ac82f21e6 0x294473981850966)))) (q (q (q (w 0x6166568d38825f 0x2f441a83fb148d 0x16bc13b828100ba 0x17641980051076) (w 0x1742b28d030231 0x4bc044805b030a 0x208404a8389104a 0x2444168133071e)) (q (w 0x43cc0cc838d1046 0x20bc0c383930b72 0x42c7d88d3880bb 0x208c00280090276) (w 0x48a2044c38306fe 0x2462b1855f19c6 0x338c282801b178d 0x2c77687cb07a6))) (q (q (w 0x12c4048853519ee 0x208c35188391a72 0x397c41b401ba1f6 0x2f658b8a72812b) (w 0x396c88980890035 0x174413837f0706 0x131441b401b830e 0x201403b887e8113)) (q (w 0x206403b88c88233 0x217c5a288be825f 0x6162ac897a8267 0x6662b48a592041) (w 0xa7e3c181670cfd 0x15646458e370f05 0xab601f882a854f 0x17547a1899b0b4d))))) (q (q (q (q (w 0x92c33d42cf86fe 0x62603a81170312 0x20da171c48708c1 0x491441b42ef8cee) (w 0xcf607e82ac862b 0x3d621aaccb3106d 0x20da1b2c37d0b42 0x327c889436d9312)) (q (w 0x45d74395830e 0x118c326893e874f 0x3b8441b43f98b7a 0x6162b5818487f7) (w 0x25720a4c7b70291 0x17441344c58702 0x16840c68ba280bb 0x4941a4832a899f))) (q (q (w 0x323434790308a2b 0x15a61a48c9c8acf 0x35741c58ae912cd 0x15ae20e89110e26) (w 0x163e20e8ccf2265 0x163c426801b19a9 0x227447e856b11ea 0x25342538bd514fe)) (q (w 0x1bec230891108ce 0x144938f3511d2 0x3f9447b841d0116 0x219c15480388ad7) (w 0x357409f85a50ce6 0x296c47a8f511886 0x2f5444e83b711ee 0xed42538a7f11fa)))) (q (q (q (w 0x1d9c4744039883a 0x3f9420e808b0072 0x107404580050df6 0x118201cc56b1042) (w 0x10744268039129a 0xbb201cc8c10116 0xbcc197456b96ea 0x16e62d08f388b23)) (q (w 0x20da2e4c6a91045 0x196416044b18962 0xace15988368583 0x20da15ac2b5106d) (w 0x1a2441b42b7856e 0x193634688368bfb 0x20da32bc671106d 0x19cc41b46638cde))) (q (q (w 0x16862d088368cdf 0x169a338c96d106d 0x19a441b45a78cb2 0x19b633688368cd3) (w 0x12fa333c667106d 0x1a1441b44bf8cb2 0x19d634588368ce7 0x20da254c4a9106d)) (q (w 0x12bc41b44ad895a 0x130632c84c0895f 0x20da25bc4b7106d 0x1a1c41b44b5896a) (w 0xaee15d88368cef 0x27d2341c6591151 0x19643bc46858cb2 0x1a2655a88368d0f)))))) (q (q (q (q (q (w 0x2b7a2d2c6590b49 0x2c2c41b468b8cb2 0x1a3e5e288368d1b 0x20da34fcbaf106d) (w 0x2f7441b46ad977a 0x1c9657588368e2b 0x20da3b3cc21106d 0x19645444779991a)) (q (w 0x1e1632c8c7e8f07 0x20da3cacbf9106d 0x324441b47bf984a 0x1fde64388368f9b) (w 0x20da3ffc92b106d 0x2afc41b48a9945e 0x246e48d883691df 0x20da493c65919d9))) (q (q (w 0x323c41b492b9b2a 0x25764e1883692af 0x32f24b6cd2d106d 0x1964680497b8cb2) (w 0x263e32c8c4a9313 0x20da4cccd3f106d 0x361441b49c39812 0x27266828836938f)) (q (w 0x20da4e6c65918ed 0x383c41b49e99bca 0x27fe6e3883693eb 0x20da087c659021d) (w 0x33dc41b4a179c22 0x286e73088369433 0x20da3d7c7af106d 0x196468b4a1d96ee)))) (q (q (q (w 0x28ce5488836945f 0x1a5251dce2d106d 0x196476446958cb2 0x29465cc8836947b) (w 0x20da52dcefb106d 0x27f441b4a5f9d96 0x2a16554883693fb 0x20da544cba3106d)) (q (w 0x3dd441b4a8f9eee 0x1fae3f588369523 0x20da549c6591ed9 0x325441b4aa19caa) (w 0x2ad67cb88369553 0x20da55fce57106d 0x348c41b4ad59f0a 0x2bae7d9883695bf))) (q (q (w 0x20da585cfb5106d 0x3edc41b4b219f62 0x2cc68068836964b 0x20da4f5c9eb106d) (w 0x2f3441b4b3ba082 0x2d3e82388369693 0x20da5b0d045106d 0x3fd441b4b67973a)) (q (w 0x2dfe813883696ef 0x20da5c0c6591a9d 0x50441b4b879bda 0x7460e888368283) (w 0x2342095c6590255 0x441441b48d18cb2 0x23e632c88f89733 0x231a4a0c6591281))))) (q (q (q (q (w 0x19647f048c78cb2 0x2e8e8188836973b 0x20da2f1c5e3106d 0x19646b54bad9772) (w 0x2ede6e28836975f 0x20da5dcd1fb106d 0x470c41b4bbd9a42 0x2f3632c8d54978b)) (q (w 0x28a073c0e7106d 0x441b40a38cb2 0x295652a88368003 0x20da5e8d223106d) (w 0x42ac41b4bd59d62 0x2f86914883697bb 0x20da5f6c6591ee5 0x19644f3466b8cd6))) (q (q (w 0xd7632c835c93cf 0x27c2093c659024d 0x19641eb49f18cb2 0x2fc6838883687af) (w 0x20da0a3c147106d 0x282c41b4bf79a76 0x56e0ad88369417 0x20da5fccd3d106d)) (q (w 0x196425c4c099ffe 0x1a6632c86988973 0x20da172c2e5106d 0x3b4441b4ab19562) (w 0x266e4cd8836983f 0x20da19dc33b106d 0x13bc41b4c2198d2 0x30966f7883689df)))) (q (q (q (w 0x3002613c6591f05 0x30dc41b4c018cb2 0x311e32c8ca6986f 0x20da625c6591b59) (w 0x344441b45bb8b76 0x303632c8c0c98a3 0x20da634cca5106d 0x361c41b48d991b2)) (q (w 0x12f632c84bc98e3 0x20da63bcee9106d 0x347c41b4c7f9e2e 0x29ce5398836990f) (w 0x20da393c727106d 0x3c1441b4c8d9e5a 0x324679c8836991f 0x20da597cb2f106d))) (q (q (w 0x32b441b4b139626 0x29d653a8836992b 0x20da15ec2bd106d 0x170441b4c9f9d26) (w 0x32867a988368b83 0x20da537ca6f106d 0x36c41b46178c2e 0x15c62b8883681b7)) (q (w 0x20da2e9c5d3106d 0x299c41b4a299452 0x329632c8f8694cf 0x20da0fec1fd106d) (w 0x67441b43e787ce 0x2c5e58b8836833b 0x20da45ac8b5106d 0x20f441b413d827a))))))))) (q (q (q (q (q (q (q (q (w 0x4860908836907b 0x20da046c08d106d 0x2b4441b43e187c2 0x185630a883695a3) (w 0x20da583cb07106d 0x485441b41b7836e 0x1b6e36d8836994f 0x20da2f0c5e1106d)) (q (w 0x1f2c41b416b82d6 0x2de32c80b68f97 0x20da0afc15f106d 0xa3c41b419f833e) (w 0x1060208836851f 0x20da037c06f106d 0x24441b412d825a 0x2f605e88368123))) (q (q (w 0x20da1b2c365106d 0x52441b43a7874e 0x133e26788368293 0x20da2b3c567106d) (w 0x1f9445045b98b72 0x224c5d988b08cb3 0x14b23f2c8ab10ba 0x3fdc196452d880a)) (q (w 0x46e08d8549069e 0x30c20cac1950f65 0x338c5d5434f80a2 0x20c635288308f67) (w 0x2d9a41bc4a31d41 0x1b8a618cc210b46 0x24e43214cad8fe2 0x5b2659c86b10ca)))) (q (q (q (w 0x190206cc0d9029a 0x376a0a6c643188a 0x11dc3ba4c45837a 0x32f62368b048eeb) (w 0x222444591b110fd 0x14d4268897a9987 0x396072866e92f7 0x3fc2668c24906ed)) (q (w 0x12a40a54cd5834e 0x3892675c4fd1fa2 0x28c0004ced9432 0x3a6c2cb4cef92ca) (w 0x9dc3048df699ef 0x6a45f587569a03 0x2fae1c38cd68eaf 0x385c3788331057d))) (q (q (w 0x342e0c190e89a0b 0x31dc77382492005 0x322464042498c56 0x18a423e86529903) (w 0xfb61f68e709a1f 0x1902688c38300b9 0x3ee4140876d145a 0x39c0708b209a2f)) (q (w 0x302070ca1b012a 0x1fc437040e797c6 0x246c64083b89437 0x246e2d08c9b0c3a) (w 0x2b7c3398cbb1321 0x38a444349918c3a 0x32ee1488fd89903 0xa2c84b8f9d1755))))) (q (q (q (q (w 0x48bc7ea4d1f851a 0x131c4da4d2198b2 0x48d456088b8936b 0x1dc43f783a29583) (w 0x34b629f8ef89a47 0x24d2375c4790dd5 0x355c4b54935812e 0xf3427b8cea9a67)) (q (w 0x34ee30486409a73 0x477a69ece210b11 0x117a132c265129e 0x11924a7c08b129a) (w 0x85a69fc0e31ab2 0x16b43a086410c16 0x1d0667c889d0e02 0x23f430185ad1a75))) (q (q (w 0x119c3214d3b98f2 0x2d64301845d0c12 0x34ec4f5912d12d2 0xdc0f482310e82) (w 0x288c35f830f0596 0x25547dc89230142 0x1d4451682571546 0x5ec48b87690e62)) (q (w 0x26458c41e980e2 0x209c12281e88463 0x2084273837f01e6 0x477c41a91df070a) (w 0x3a1c2e3864483d3 0x70c86f8a2d048b 0x5ec51186bf0e62 0x2a45c3926b08ce)))) (q (q (q (w 0x3cc1c281e91a72 0x13dc273892300e2 0xdfc11888211f8e 0x7a68ef881f1a7e) (w 0x1d060548b291a69 0x22742b5821121cd 0xe142b5c5a50d4a 0x288c35f81c30e82)) (q (w 0x25ac0a5859a8e83 0x12c3c28741030e 0x20840508fc703d2 0xdfc07991df0462) (w 0x207c69f84f709ce 0x1f5435b41e980e2 0x26e462f890a8463 0x300c0d6885311ca))) (q (q (w 0x28841a0830f02de 0xdfc07184a31316 0x1cb450384f709ce 0x1ade079881f02f6) (w 0x1adc4598245115d 0x1cc4516837f15e2 0x208451181c302f6 0x12c022869d0d4a)) (q (w 0x135c26a84d31c26 0x1c440f8d3f094e 0x9160f484a901e6 0x22ac45690cf1085) (w 0x17bc73a88f88d6f 0x2884118830f0b4e 0x12840b486b71316 0xdfc23382450362)))))) (q (q (q (q (q (w 0x11451181c30952 0x135c26a84d30096 0x7a41da83b7094e 0x208407984f71a7e) (w 0x1174038881f1c26 0x61c0b480148463 0x9fc8b88588802b 0x119c0b486b71cd6)) (q (w 0x1e9c578845d0362 0x5ec11889171f8e 0x12c0228821002a 0x34fc1bf80f31c26) (w 0x135c2538071103e 0x288200ac1e909a6 0x5400541e984ee 0x119427b84e701c6))) (q (q (w 0x8c6092892c802b 0x439c35289691139 0x19148e08312848b 0xee453883db21be) (w 0x2df423382450952 0xb2c3868ad9070a 0x1da43a88a2d1f8a 0x1c6c055823b122e)) (q (w 0x119c03a821b0e62 0x86e3fe862704fe 0x1d44558aa71f15 0x2c404841d0477) (w 0xffc1bf84a30436 0x91601f896a8437 0xffc251823b1011 0x91410d8daf083a)))) (q (q (q (w 0x207c2318c6d06fe 0x13dc27380f301c6 0x2ca4046423b802a 0x9fc56c4313981a) (w 0x8ec18981c30ffa 0xdfc122821b1b5e 0x139c00a8c6d08c6 0x3cc071881f09ee)) (q (w 0x8c6118891e8437 0x38c4a2821b2305 0x86e00a84f709ce 0x23e211dc6a51139) (w 0x12a41858c010626 0x13dc0718463129a 0x107410d808b0602 0x13dc273800b002a))) (q (q (w 0xd4489401581c6 0x43600a80e3021a 0x13041db809f2479 0x12b41dc421b8976) (w 0x146c63685a71652 0x91601085c514f2 0x43400580210436 0x1d0c6f3801501c6)) (q (w 0x6d44494015802a 0x473444b410d9012 0xf6e43b839e8437 0x38c00a84fb1ee1) (w 0x2b0491a8892802b 0x171649088b689cf 0x17be40890850b11 0x119423383ff1a79))))) (q (q (q (q (w 0x189e01080290a36 0x42a052c0150149 0x12a400a80e31c4e 0x151431346b7814a) (w 0x1c3650589668c4f 0x1c3414d86270c79 0x1adc88984a3105e 0xee41fa8027013e)) (q (w 0x12a427d802118da 0x42c05284f71286 0x14a2313c0e3002a 0x172235bca311f1e) (w 0x32ca313c627002a 0x1cd4516817b1f02 0x21d42c487b10f56 0x6ec51a85651c76))) (q (q (w 0x14fc30481c303be 0x208429d86031652 0x12c0268e3d0b4a 0x1c420d8bbf15de) (w 0x2c587846714f2 0x2c3c01091df129a 0x12c42538a790836 0x5407180f30c4e)) (q (w 0x1192313c0a509f6 0x1c3605284fb199a 0x543868e131901 0x12c42d384a709f6) (w 0x221a386c627014a 0x1c3420e8de71cea 0x29400a84b10b4e 0x38c6a2470d8c4e)))) (q (q (q (w 0x844844015802a 0x1c3427d80e30016 0x5605280150c4e 0x5600a803f0149) (w 0x134c00a84d115c5 0x5fc23140218296 0x5427b84fb0b36 0x146c57f40a58042)) (q (w 0x541c68021014a 0x29620e8e768043 0x3b4a0bfc38d0029 0x84417452f8a5e) (w 0x35840768a708c4f 0x54071810509f6 0x3b60bf8823161a 0x1c3600a8105192d))) (q (q (w 0x43dc4fb87cf111d 0x77c0fd8ec51742 0x2341c784671042 0xc4c91d85a70cce) (w 0x3f72046c0970152 0x282c31e8ab70f5a 0x25341fa83191006 0x118c443896708ce)) (q (w 0x221c25483b9071e 0x234932829b16ca 0x25c20e841f0826 0x41427b84fb0e1a) (w 0x3b4313817f002a 0x22041228a3e811b 0x5404d802702fe 0x3a5c07181110052))))))) (q (q (q (q (q (q (w 0x220204dc17f011a 0x26c20d84c1013e 0x23408880270052 0x541c1817f01c6) (w 0x26e3738880811b 0x2bfa054c93508c9 0xa60bf802909f6 0x23401480e30151)) (q (w 0x846884029802a 0x200ac0150052 0x337c30c4021897e 0x2364af882c8053) (w 0x2bca054c2950c59 0x10fc59a40e38352 0x41629f8b2e81db 0x44620e84131e35))) (q (q (w 0x22220bfc4f51d49 0x2ea46bb88b106fe 0x14fc54b87b10e6a 0x14f4258853b11a6) (w 0x54c02c41918322 0x1c7439980ab02f2 0x1d4c0fb825e80b3 0xec438c87bb00b2)) (q (w 0x1914307860d0efa 0xa0c11e84c70c86 0x334151800e80b3 0x5ec0bc80ad002e) (w 0x276439a871f04be 0x15ec2c480590fb6 0xbdc0e7400f8506 0x7ac38287450b5a)))) (q (q (q (w 0x2b43228017019a 0x28b412f817b02f2 0x1eac4ec87350e3e 0x3e141800f0f62) (w 0xec3a9871d0155 0xa0c109897911ae 0x186a00bc071001e 0x44ea01dcf01059e)) (q (w 0x338c02ccbe9002a 0x2c5a056cd8b0157 0x2f2066c5a119be 0x326c54883b909be) (w 0x2ad205ec5a10fee 0xdb42ee84f5017e 0xd7c19881c1190e 0x75c04f40bf86c6))) (q (q (w 0x7ae28b805882a7 0x168402c89f51c51 0x29fc44889fe83ef 0x2522109c4b10836) (w 0x2c7a04ec09d079e 0xe1c070423d9ece 0x29dc29d42458b42 0x157462742958842)) (q (w 0xeb44e481c08547 0x1be066806e859f 0x40ca189c5451951 0x2dac5a78a7d14a6) (w 0x297c79543198b42 0x338a1b1c1bf0566 0xf3e33983e119b2 0x46421d1cfcf0745))))) (q (q (q (q (w 0x2d2c29c44bf868e 0x37ec02c44c1882a 0x15760388a2089ef 0xf3402c85111291) (w 0x183690889ba8af7 0x28dc0a58677127d 0x2e47158621084a 0xb6c19c81c11cb2)) (q (w 0x7fc33182ef157e 0x3a3400380050ffe 0xb6e04f81dd0b42 0x296c335818d13d1) (w 0x1ffc2d083b511de 0x43447b590948c1f 0x19e440f89f721c6 0xa8432b8389034e))) (q (q (w 0x1e9412083a91692 0x123433f8f290ca6 0x174c1dc89e91c56 0x183c25d857b0002) (w 0x1ffc0ff82db0946 0x1400385a11d1a 0x76e04f81dd03b6 0xee421b84390b29)) (q (w 0x176c65086770d8a 0x7fc2d081db0f5e 0x76e04f81dd0ffe 0x174c2ff8bbb13d1) (w 0x183c25d857b0002 0x7740ed8b7f05b6 0x168400280071d1a 0x76e04f87ff03fe)))) (q (q (q (w 0xee400083f50b29 0x2a84715857b162e 0x27c1c3826f04e6 0x76c2d08e650ffe) (w 0xea62578c7085b7 0x118c0a5818d127e 0x12360ff800b084a 0x2455f860f0975)) (q (w 0x9cc5c38e2b091a 0x1ffc04f838704de 0xb6c0ed85a11cca 0x168418282ee85b7) (w 0xc14477460f813e 0x186616d809f0b42 0x183c30c8f330975 0x27c2d08e2b162e))) (q (q (w 0x2872307c00905b6 0x23bc79485e90766 0x39641598b6716c2 0x1684307805512ae) (w 0xb6c04f87ff03fe 0x3e3c3ce882c8c1f 0x61c29f856f103e 0x128c4dc86f3071a)) (q (w 0x90c1778071150a 0x109424685fb037e 0x2c5b882270576 0x36cc2f483b3070a) (w 0x76c3ff81ff0b42 0x183c04f82db03b2 0x1b146d08de28487 0xc1432b82ef0772)))))) (q (q (q (q (q (w 0x7fc2d085db1942 0xc641b18a84891b 0x90c0c6830b060a 0x1ffc04f85a1091a) (w 0x2a0c6c60f05b6 0x2852121c8ef0576 0xe34372857d19aa 0x33ac0a589c3200a)) (q (w 0x2e1c7158425162e 0x183c121818d0172 0x27c0ed82db03b2 0x18943bc418d8b42) (w 0x75417d8caf1c36 0x38ac1dc8cb10172 0x1b942ca41d98b42 0x1de45cb8bea83b7))) (q (q (w 0x12ec0ec8abf03b6 0x10944e1800916ee 0xf141f583ef0792 0x2c5c5c380b90772) (w 0x7660c685a11c56 0x2c5c33b8a510da1 0x90e2d081d91c56 0xac005841f1511)) (q (w 0x18e40dd8f550bd2 0x2a6c5cf402b8b42 0x2e425784a90056 0x6347158b17170e) (w 0x16840ec88a9076a 0x115c4e942db8486 0x3d040bd87310f1a 0x16540798187103e)))) (q (q (q (w 0x208427f867f0712 0x176470e83d5157e 0x2a6c6578b6916d6 0xffc05c83bb1d76) (w 0x6347158b17170e 0x76447788a9076a 0xb6c2b385a10cc6 0x2fac55f42fb8486)) (q (w 0x13fc7aa85e90612 0xbec31c802b0376 0x38ac58b8b870172 0x76447783b5031a) (w 0x90e16d82430b42 0x24212845914b5 0x6347158b870486 0xdd2121c5a103b2))) (q (q (w 0xe94198845912e6 0x1bc470b85950b2e 0x90c53e86250cea 0x2c5c0ec88ef1152) (w 0x168405c8b871c56 0x19d41bc41d9831a 0x127c1dc8a050356 0x16542cb8e1707d6)) (q (w 0x1b9400089c28487 0x43f2121c2431152 0x168419c8243079a 0x2c5c147861d03b2) (w 0x76a121c18d0c46 0x90c32b88ef15a6 0x6342d08623162e 0x90e0a5835883b7))))) (q (q (q (q (w 0x165416dc4f51e4d 0x90c5ec83550766 0x16840c681db0e2a 0xc661e28d5085f7) (w 0xd8e0bd86a3025d 0x1cbc3f386c31071 0x171c40f833d06c6 0xe3c41181a713da)) (q (w 0x61c1ba838b1c3a 0xccc1d283350a0e 0x16641778679195e 0x1a7c2ca85ff150e) (w 0xd5417d91f10de6 0x154121831917b2 0x16840ed871512ae 0x2a220edc1d9031a))) (q (q (w 0x198c3bc8b8f0d8a 0x76c0c685a105b6 0x12d400542db8b2a 0xd541d982da85f7) (w 0x1684121831917b2 0x1652121c957031a 0x27d44548bd908b2 0x16844ab8243076e)) (q (w 0x168452d4243831a 0x133c19c8aa08633 0x22a450e8a9b0632 0xed41db89f511de) (w 0x90c2fd81db0b42 0xacc66b431983b2 0xafa19ac5a1037a 0x307c19a8e5903aa)))) (q (q (q (w 0x110416d43358b42 0xc6412183b9088a 0x2ddc1c28b7885b7 0x7e41318caf19ae) (w 0xf2450e8ed71386 0x16841d98cb107de 0x91c2fd81db031a 0x98e18c81d90486)) (q (w 0x35bc1388c331bd1 0xf3441583b90882 0x98c16d8db90b42 0x76412185fb031a) (w 0x177434d42718632 0x51c7aa4339837a 0x9c44e185bf0672 0xee416d8cdf079a))) (q (q (w 0x90c123831904c6 0x16840c681d903b6 0xee42ed8360831b 0x1f4091817883b3) (w 0x90e2478b8e83b7 0x5da123c001079d 0x24a40bc4263987a 0x40a44ee86f284e3)) (q (w 0x97c1cf81c30682 0x106c9248fe285b7 0x38640a243199886 0x106c34441458a76) (w 0xd56092882c8673 0x20821b0c24b02ed 0x24e473641d183a2 0xde6140898a86c7)))))))) (q (q (q (q (q (q (w 0xe3e2f18a451569 0x1b721d2c9f517e1 0x11662a28873131a 0x2b32246c1030ec9) (w 0x1c0c53944cf964e 0x2d7458b457d8962 0x3a422dfc5a1160e 0xbea2f1c3b9162e)) (q (w 0x15463a84ff196a 0x255c20883a71c56 0x178c2df818d0c46 0x438a17dc5a10f9a) (w 0x27e48688e230a8a 0x187c05483648b7f 0x2f1c68986528153 0xffc05485bf030e))) (q (q (w 0x27a430f895706b2 0x2a60c685a11c56 0x44921acc6c50f5d 0x2a430e86f30666) (w 0x12c4010835913d2 0x77400e81d70946 0x1ffc04f85051c56 0x141c50b8b171ab6)) (q (w 0xf4c74687810ba6 0x16840028007196a 0x12d430a8778803b 0xcd2010c5a10012) (w 0x435a054c2bf10b2 0x88c0548a85037a 0x178c1d98e2b0876 0x2c2d08abf0952)))) (q (q (q (w 0x13fa054c01d0042 0x2c5c2f183658952 0x10ec89e80a88b7f 0x16fc2d0861f0016) (w 0x1f5a054c01d0042 0x3f1c5c58ea90c0e 0x82476c80c10d2e 0x7041bb833522ba)) (q (w 0x168453d818d150a 0x82640f837f1042 0x98419ac9591d65 0xd3c2738c0b010e) (w 0x19e44e882e71db2 0xacc7aa86570386 0xe3440f8209037a 0x208430f80a906fe))) (q (q (w 0x11046b780470e4e 0x88c10f822512ae 0x84005805100aa 0x38ac10583b7003a) (w 0x11e0c685a10b7e 0x16845cd8b670381 0x13d46488c8c80ab 0x89402a8e65157e)) (q (w 0x2420c8223043e 0x16842df8e2b003a 0x2dea02ac2fb008e 0xadc13781df0376) (w 0x2ee40b582ef183e 0x15400584b5057a 0x16fc715801d008e 0x252023c2fb0b42))))) (q (q (q (q (w 0x11c56a8b2113f6 0x168400e85bf1c56 0x22ac2a28b5a808f 0x3cc4c14055915a) (w 0x5ec83081768153 0x77e4b78c6082d7 0x8262b3864d1745 0x87e3c880c30b15)) (q (w 0x89659e802f0d15 0x3b92137d001014d 0x2ef400541df83be 0xade4a68d828567) (w 0x2d0217dc3d3013d 0x117427e808b159a 0x9c17d434f88ca 0x28fc55c401d803a))) (q (q (w 0xbee1e68db2804f 0xe7c1ce81ef0861 0x19ea1e9c7710e1e 0x4040234419846e) (w 0x15144cb8cf48203 0x27f42db8ab48863 0x16de0c9823e8acf 0x159e18685671759)) (q (w 0x3e3a085c0090215 0xbac68545bf82e6 0x178e1bf86468ba7 0x58a2f4c1730cc9) (w 0xdfc36d41638c92 0x6660cc900a8bf7 0x2e2a2ffc48717ad 0x312c5a8460f82e6)))) (q (q (q (w 0xb04186461580b2 0x81e49f81bd040e 0x136423a85b51ac5 0x119486f84df1152) (w 0x447c40b8b8707d2 0x214432c856d11aa 0x14409d804b0316 0x107429a853d022a)) (q (w 0xe14450837f1166 0x2d5a0c5c38d10d6 0x19642b68817129a 0x4541bf88b310d6) (w 0x23d2160c38b1042 0x43ac50f881323d6 0x22bc42680391ebe 0x4541bf844d113a))) (q (q (w 0xe2c410804b0276 0x5dc3e08c788073 0x1a7c09a858b09d6 0x245c3ae89930436) (w 0x3ee43f187690ede 0x11d641586a11042 0x3b9c40e83471145 0x1a8423a8341246a)) (q (w 0x1d400744759056 0x2024458885d115a 0x52c7e38475001f 0x11846dc83e908ce) (w 0xdc3558039170e 0x14408a882b083a 0xe6416085310096 0xe34256813b06fe)))))) (q (q (q (q (w 0x12c41c58821070a 0x12b420e804b22c6 0x225c08b856c8073 0xb0688b89e5101a) (w 0x8440c444759042 0x22c442e88931086 0xe6427384751012 0x38e460d83c51e22)) (q (w 0xe341c2837f170e 0x35b47f286890a76 0x14f425691df14e2 0x107473b80991042) (w 0x11d635588ae8313 0xd1c2b686ab1025 0x20ac4238f4f022e 0x20ac1cc8475103e))) (q (q (w 0x3da447e44759042 0x20ac7a786ab1226 0x3a8c5388b89070a 0x34cc413800523be) (w 0x62423a855b0aca 0x147f28e770132 0xe341c2837f0012 0x14fc29e84ad0d12)) (q (w 0x22ba0c4c41d0a76 0x1a8435588b70032 0x30412082288a63 0x16c1f880571366) (w 0x22c4a682b7129e 0x11e440340c1883a 0x16240e189ee8453 0xf1422e84671652)))) (q (q (q (w 0x23ca120c3851be6 0x90409a889b1bee 0x4d643b8821070a 0x6ec6c086cd1225) (w 0x180c50e86670c72 0x26409a82ed0e26 0x3040528071009a 0x14fc34483850aca)) (q (w 0x12b48d988550312 0xe3420e853b0a7a 0x2802060c3b306fe 0x2ca40e1882523da) (w 0x11d443b83c508ba 0xdfc03880991042 0x304052808b070a 0x46cc42a81890d12))) (q (q (w 0xdfc1c6841d0a76 0x20540c888ea8183 0x44e4497803d0e72 0xf6c531876921be) (w 0x14fc038808b10ee 0x39dc410841d0a76 0xe2c27384450c62 0x1fac69a8f110772)) (w 0x21540c483850182 0x14ec29e84ad2366 0x3061bf838d083a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,995415378846400626),(1,284752203117718200872092229647),(6,2535541388330094334811160543748113),(7,318541517716494255925193671329029629935626),(10,14161666199),(11,2900664380113412069922025073008657),(12,1121523315909451977),(13,123160000913441),(14,1058472920454586482),(16,623996741871657929922768322674),(17,977368534273679392),(18,15101255872),(19,579425761895389517357620773002),(20,1085496717980836020),(21,23021416407076794149391889443272594995096633622642),(22,8523364152535823220878),(23,1008923428546789520),(24,11806208973589243486237),(25,6125797787819870336855373083172906),(26,136903090692231),(28,66196474082245791328591986),(29,623997044324496290913711562926),(30,309519165923766780676683456544),(31,1843415),(32,76473745582602679024566386),(35,1058472920454709362),(41,6775032974612055878588697816588305),(42,4543799551108154024646519560601626),(44,127008090284239),(46,15033958433),(47,936862535705043083),(50,72845898136035275971076235),(53,126456320933946),(54,4746544408705659745456456798027790),(55,72846451641947976275509362),(57,37782879903088132489469969),(68,1032479775902164654429017956383),(70,10552519427318371049486),(71,871582331471090706600543387680),(72,75264155662188648540119154),(74,1017933926738837618),(77,126458535764150),(78,8006855318471955570823),(79,1058472919313989746),(81,16644489331),(82,986402128183541899),(83,1747449987975569480),(84,1040449725315268631),(85,1121523315238363340),(86,1121528813870309583),(87,792347518684199853932508037176),(89,309512515282083774287235506198),(90,66498631664601462463430801),(91,8523409193480435769459),(92,1062978720179241074),(93,9335174025161289031864),(94,8892389116448727556210),(95,76473745609623726764548210),(96,67707926504669257082691698),(97,12322825909438941618190),(98,62871116281940435107168392),(99,5111781306086415294320222111416352),(102,8892389116448593272946),(106,264946977058585738679398121486),(108,4462669911486872350414054800588938),(109,626472923849592661209804882034),(112,8338914727845095194738),(113,1013428677173059741),(114,1098993768202395762),(115,72845455288043727999828104),(118,9298244509318241820877),(127,212949565034410780403521675274),(128,8671010164365583343730),(130,9335173996571570094173),(133,819742003734601862),(134,41875550200184899299463985026981953583),(135,9187460451637516640371),(136,75263639108311990523805835),(137,4612203982417885093917),(140,7600878292668978028559),(141,940939013525403961419945697309),(142,1751932692720738310),(144,616567892599378012461369319538),(147,75264524642086874934255731),(148,626472924402976964624937893966),(149,16644751475),(150,9187446934790850691186),(151,9150512881256066441231),(152,75264524637605818181296335),(153,4543769830269976613703121300045838),(156,9150593972440189042721),(158,75264155635162102235725938),(160,990912327095312498),(162,66499000662538279307149450),(163,616562451916671906465533198450),(164,75264524642104469267742834),(165,123709286916303),(166,7464223873909382567510261274902572),(167,1035949424760234190),(168,8634058098081557733406),(169,8671010155020405497970),(170,1753270),(171,58034269075629479643316253),(172,1139547608681250930),(173,9335174030110500823154),(174,8892389103253648261258),(175,121510330515570),(176,76473708761182573486997692),(177,9335174030109829619916),(178,38884462676264130927638662805811617806),(179,1139534415615697111),(181,122414291183444772564230166),(186,8892344073855182692552),(190,827016490425324027076103684110),(191,1035947225468428422),(192,8892371098751481864399),(193,16173719607),(194,76473192207307015183794383),(197,39881282251152488960385863616211845167),(198,1058472921126355058),(202,37782326473739374294351901),(203,1008911880117420065),(204,1121528813467205789),(205,7969961829223347151006),(206,73753072219680453824766066),(207,76473450461724046782029938),(208,126456052285468),(209,9335174016915689930866),(210,8855419053355559501905),(215,86446239720617418101612566),(217,111234457600773039487164461),(218,623994323613861535828511416337),(219,9187564043225575850098),(220,222104838832168),(227,31131758528153741401669642),(229,138542827675707),(230,109412398870107956041179215),(232,9187537021624724111406),(233,71335294236808805858263178),(236,616563963000150436861204414632),(237,10551947481160811274251),(239,9335137998015014060238),(242,240188176272882659873069162527),(243,423402998674928286149736914961),(244,53497365846896096621805582),(245,1121523315909517519),(248,5801323809674264364125649811922976),(249,130868618266211813188427790),(250,36271648864101102483046444),(251,71032915266509249380204658),(254,68312352552513623454531698),(257,127006882013353),(258,34155991763780352531103776),(259,41210936224580500004994884107664244851),(260,9150643533480057020530),(265,9335110967620418527346),(266,10551893412126692392977),(268,8670987641972487217325),(269,6369290704536166553420337533911066),(270,8523382168583667310797),(271,1069686582993754852333218693134),(272,75264155635160452833616006),(274,343046002966309965159637920885452076875891),(276,6862837375895211745338),(278,123709487816849),(280,27506087995559712257204246),(282,427444833521999235499864098696168592367630),(283,710606902395427608525661249562),(285,126456320385082),(286,66196437179749895100358790),(287,37782510941182860168790047),(289,9187491979584224264337),(290,71032915284528045936205938),(291,76473745654661374050680946),(292,9335174030110097776754),(293,1292566082363932698),(295,2810212435535938036314063761064562042285187104),(298,279805884528870633537433624608),(300,94902890714776554564698127),(305,19647258430245742634549270),(306,8892299034010014236811),(307,1121528812863619241),(309,2031731),(311,240188478504301524285701414922),(312,19647110820264355939172366),(327,9335174024612942643314),(330,1058470172011749515),(333,126458468417626),(335,1139543211977138336),(337,626472924366164547869290889416),(338,9187491972435854737441),(339,1139543211977171104),(341,11585118260682304167978),(342,1843286),(343,18943669410322057190275958781503733807),(345,8338914710249687531634),(346,102816485367922),(348,34155069282441135797829663),(349,100617327632498),(350,1017931725836279922),(352,41210408765549026457557688777217269792),(353,240188176272918688670088126495),(355,18943669410329915171187442776304508942),(358,4612122915974116933661),(359,9187564034977091125362),(360,7707625170669437038695704552898632),(361,128150416794022560659816468),(362,86745039536134485736423450),(364,1121528813467689120),(365,3568530334905864208099545302053484225104183310),(366,136904768463029),(369,1085491219147604110),(370,75262532168530987465097330),(372,73751411801025943633633427),(374,8670987648569691291822),(375,124258908258418),(381,74962256293718162717466831),(393,37783396411922195417628704),(394,70730462468694406227099762),(396,76171182131347190535807111),(401,136352328261805),(403,14020088509750529499165),(410,91584174453979592094113806),(411,6973675491067398676618),(412,8670956121173276180594),(413,4685783854137226491796772124737650),(414,123698749366295),(423,594276206368351686514341101707),(426,119850727104539),(427,126458871070816),(428,75264303290188282170097778),(429,1139514622124212257),(430,76171514199764863649734771),(432,18136064199188913963876374),(433,41875550185329618828039415127968317470),(434,972895731307430002),(436,542281209391555010140188172302),(438,1139547609016713330),(444,279794096136885655473190256654),(445,264946674421302480245042307086),(455,626472924144758580237777051762),(458,72846045642424524180013089),(459,307042076882505450743671619628),(460,105563720744993),(461,37782916774041237999403034),(465,517287690242628605853346771535619414253600),(466,76473745587107379774406770),(467,76473745632143375913828466),(468,1121520566324584562),(469,76473745654669071705972919),(470,1121528812863414441),(472,216059672625224),(480,309512515282083774287235506190),(483,1085481323139809415),(485,15200680102428179562528),(487,9335174030110165229682),(489,8782565628357388804040473824280608),(491,569518312498392242719450267763),(496,1139547609688113266),(499,1058472916428152946),(500,8523382166934332252302),(502,127008157278374),(507,517282369375186862169785429886410250338310),(508,614088083290492036487918715022),(509,8486470661086043594866),(510,968389382498607239),(515,12765628834200420605963),(516,7343049349592778218679346689310730),(517,57491484122092335728539755907505143818),(523,1139534415279685789),(524,1967621532168661969764119082123278),(529,10588994084000791658528),(531,1053957225595887754),(532,74960485190087913254469782),(533,11621714496409299034126),(536,309514329630138468605683499040),(537,309514329630138465305336471574),(538,15200626076826045120544),(542,9335065929973333475361),(547,11806740428032691372064),(548,1139543212648005808),(549,75264524642109967228846253),(552,12322906976431257542726),(555,12322780866295170981919),(556,37783211994024354503131168),(570,569517102687011798617718751376),(573,1058469621383405766),(582,8523382168583600005267),(583,123709286916241),(584,132505379938449),(585,9187523502580646174871),(586,38883448298260984596220237280796999711),(587,827030387648830269847115128846),(589,69823546725036849028481158),(596,118211795902578),(597,972895731307700371),(598,120410819158130),(599,117112149532786),(600,120410953375858),(602,118211661160562),(603,120410684416114),(604,626470506330017346576241139827),(606,8080637785666051260531),(607,11584848044704326213661),(608,4766911016672049768654339180806282),(609,4206258514807447158802),(610,1008902528093659167),(612,2398346971400487780369),(613,309514329630138468605683433504),(615,8302025744398761336977),(621,76171514199765411257778348),(624,69823804979453883109982376),(627,1135012671697158205),(628,38884462676264129894350790795062362126),(631,41875732783973988881666786822137716850),(635,1040453024387555530),(636,119310837670039),(640,8855491120847081283680),(646,945838393240854617),(650,94905288935630121780789279),(653,114363102060679),(659,1860030631871299598),(662,7343088965789655503642497999257626),(663,995413179554685074),(664,8301967188805968126016),(665,1058466873409667279),(686,43221496380180544797007894),(691,626472924365939348094363811954),(692,2535585955985303166299219354181646),(693,569518614397688619871133622315),(694,19647258389713345988214801),(696,1139527816330846322),(698,19647221500728248306376718),(700,1135030266232520860),(701,1040455223410811022),(702,8670983145520625279090),(710,626471412618535671879138083004),(711,8080619774019407945867),(712,11584821020907001929754),(720,129208120270962),(722,15436898419),(723,15705333875),(727,37782879758955350617096239),(728,1364634672860545038),(731,37782510941182860571664415),(732,1121525515335147634),(733,70730241089731879131857010),(735,981886983817388059),(736,309519467786282299260091490318),(738,5801383230797404846343258486087702),(740,1491059),(743,936862535235281035),(745,136355616604215),(752,9187514494833447780466),(753,9335174030109896532046),(755,9150670557827942711496),(756,100615783194655),(759,871585958248666644077842006032),(762,1491065),(764,12322785372643577421855),(765,76473745587108477003858034),(766,136905640812658),(767,9335174024063186772175),(768,132505111175335),(770,9298140900131283918875),(771,581900130225930512271197724686),(774,71032915311550745426919631),(775,4868288394206338693908301862920218),(776,126457663111246),(778,69823509831548701609443443),(779,626470506182407361891413753970),(791,1139541011611418792),(792,1062978718636040331),(793,1085494517682487497),(794,9335174029561348718773),(795,11806753945428643217456),(797,534855082268526168386226962446),(798,138553901629564),(799,8855486620552029077654),(806,139104664068210),(808,626470506219332373586554446000),(811,134155586650226),(812,8855301948774091194429),(813,38884462676264130927647717288361721888),(815,517286689366230118061172669833153459150879),(817,134155586912370),(819,134705409843314),(820,134705409581170),(822,124808731189362),(823,134154512908402),(824,842271545871089778),(825,139104933027954),(826,139104664330354),(827,136905641074802),(829,10551803340134145040398),(831,1085491220020125856),(832,1040455772629491847),(833,117660630016064),(834,136352327688256),(835,1062974317032202355),(836,986406529451376754),(837,9298280537014675341427),(838,1017933926604423282),(839,9298276030116244635762),(841,1008927827130237128),(842,9150688572223633391731),(844,1135041810433212531),(847,1139547610761887858),(854,1121511768218574962),(856,15053083658781287170102),(859,57494222539580762643956300438370402335),(863,14508844018487257410486286),(864,1020099166546597742856454406176),(867,9335137998013873062076),(875,8670983143871089336518),(884,8560329705974331482318),(885,13577312604388260847633),(887,986402681496264843),(890,42041784819369028507202486142413168672),(892,213856219643910),(893,8486466158039661658246),(894,623997044324473749823011897524),(895,8634098644228005576842),(896,213308745809960),(899,224851335921670),(900,224853617901608),(901,279807093454649707523289243680),(903,3547451),(904,15348200029416728420384),(905,1058466323519627468),(907,37783211921946417352228890),(912,1753203),(913,37222278570141407825091914340938940556),(914,9335133493865563725938),(916,9335137998015349202993),(917,18777536180887004683810397234389057567),(921,3514655),(922,3547423),(923,14462787848422581518390),(924,747786512751789650465547075598),(925,8154325639884241059904),(926,6125540257300004097690147737665578),(927,990912328437547147),(929,117658348609675),(931,3219811),(932,3219755),(933,896344759624742151614636867626),(934,1139534413400637597),(936,3481903),(938,76473745668179318281838764),(939,1121520016166494365),(940,309519165923789298674753200160),(941,3219787),(942,3383611),(943,43223045924703183296651290),(947,9187491979034468393074),(952,3547457),(953,218258695880776),(954,34155733450810477121011761),(955,222656742391880),(956,76171477279255118197964914),(957,3579064710499651502097),(958,224306009833544),(959,124836680667673518697349151),(961,9335169523761758765171),(962,8043753311868605218931),(964,9335174030110903435477),(966,3481935),(967,3514703),(969,34457559077345613054541842),(970,9187564043225643262066),(973,2842945),(974,27808651527870649867649038),(976,3514715),(983,9187577556224219463794),(985,9187577559523090161868),(987,1121528813870252205),(988,2957607),(991,9187564043226247241842),(992,8855491084563197567006),(993,1288112508703596558),(994,95662813470735),(995,9187564045425672847533),(997,986406525491798130),(998,1139534964968824946),(999,36574175444396339576037408),(1002,1139544862318485724),(1003,8855419042361449373723),(1006,36272091640008665385730100),(1007,12987052816778052313120),(1008,132505983885488),(1009,34156139261156903793066016),(1010,6369256037378551627566080588136495),(1012,8264979067335235330075),(1014,41875732783973988844894913459260096719),(1016,3416445),(1017,76473708761179823500034248),(1018,616566985831266862540575596744),(1021,3383659),(1023,1058473471284658290),(1030,136353804320784),(1048,1884275),(1051,104579868404599722252656671),(1054,38386042735230309766337391595998986354),(1067,1008911880251736097),(1072,126458199785502),(1080,12322934001327489499206),(1081,12987070831177367224352),(1084,9150639005139001606187),(1086,29319698112943135964528654),(1088,15436791990),(1091,15436529779),(1094,34155733468823776454246414),(1099,136353804664890),(1108,124259646742642),(1114,69823472938063306794721394),(1117,136353804828750),(1123,126457662562382),(1126,136354073329754),(1127,75264487699076176057335889),(1128,15436791923),(1130,131956832125040),(1131,11142342353119804121105),(1132,75264155639667351533183090),(1133,138553901891708),(1143,124259109585010),(1148,16644882547),(1149,136355548913776),(1158,9187564043226247192749),(1159,14832836817),(1160,113813011112078),(1162,9335137998564367138984),(1163,3383583),(1164,2629919),(1165,9335137998015349612658),(1166,34155069282443883503108113),(1167,10551947470165694996502),(1169,6420237140058287759494),(1170,1058459725644046478),(1171,76171514199764863985320051),(1173,75264524660127114651353202),(1175,3383599),(1176,12986944725439260139551),(1177,8486484160886587252763),(1179,29319845736439718850330655),(1180,8855148803293056737310),(1181,2629935),(1182,1058466873409683663),(1183,1117024664621293736),(1184,74962256293718162583183475),(1187,34156139369243293977493518),(1189,15200626059232449781792),(1190,116562259992721),(1191,7822351843439678726283),(1192,9187564045425673248975),(1193,37783101309046414865981457),(1194,11806425149669892284448),(1195,1062978720179503218),(1197,38884462527692584542482336373040078880),(1198,986407080079966322),(1199,10551947470165694996494),(1200,86441775180659589822799886),(1201,16644489303),(1202,16644751542),(1203,16644882614),(1206,9335174018015335997554),(1208,1135043461982617785),(1210,118211527385238),(1211,128657223237738),(1212,14508844018487257410519054),(1213,8117553800061971415155),(1214,139104596893867),(1215,2629947),(1216,1139543212648366288),(1217,1040449725315334286),(1218,1013430323420307610),(1219,1044962122311065775),(1220,1135044009322422387),(1221,19647258394216945615552526),(1223,981902930294153331),(1224,9335174030111171895410),(1225,3514721),(1226,9187564045424532250829),(1228,76473745654661923538010226),(1229,1121523863517569138),(1230,1292586425543950368),(1231,3121473),(1232,120407060603014),(1233,626472924402985975673557475504),(1234,3383643),(1235,2892123),(1236,2842939),(1237,3416379),(1238,2580767),(1239,707150362641645626),(1240,8486475169637500330190),(1242,28110809168797856445071400),(1243,1013431426891784399),(1245,1040449725382910154),(1246,986406530055225478),(1247,139103322218696),(1248,76472638732920062094139546),(1249,9003029041347177382002),(1250,19647110820272602746191886),(1251,972895729294139506),(1252,1121515066753458290),(1253,626472924513770032253898473670),(1254,9335169523761758806131),(1255,138555109851260),(1257,136353267761230),(1258,117660630564928),(1259,117659959279646),(1260,3547439),(1261,138552827887740),(1262,139103053766856),(1263,475425196925401661345327464598),(1264,136354475982944),(1265,213310893555784),(1267,75264524664628514315952243),(1268,74962256311735308865028210),(1269,1139547609419415666),(1270,136352328237113),(1272,9335169526510873321587),(1273,986407080079843475),(1274,124259378307186),(1275,136352328237120),(1276,136354475720800),(1278,1139547610090455154),(1280,19647258394225192422604814),(1281,3383631),(1282,1139534415279661201),(1283,3416411),(1284,968388282987126926),(1285,1139547610493419634),(1286,2744607),(1287,24181431293125797785845777),(1288,1139543210634641553),(1289,1085494517078286505),(1290,62871780463815627174445190),(1292,990912325082046578),(1293,1878069771875614780),(1295,8486340029205837258813),(1296,19647110820264355939139598),(1297,14508844000472858901004302),(1298,136354878177310),(1299,8486340030308973068315),(1300,76473745564587181741637746),(1301,72543814295617704243101838),(1302,3481969),(1303,623997044287575771271648575603),(1304,1135030266030686301),(1305,9335038901779036323954),(1308,94905289007684416478355482),(1309,71032915275520298536501362),(1310,121510196109427),(1312,34156139382775536758947882),(1313,109416679050661412314103857),(1315,9298244509318241452204),(1316,7084382987553988771984),(1317,75264635318065312367788238),(1318,75264635367604908268863694),(1319,986406530055766216),(1322,68312278770055771986509938),(1323,279798327561762288056119066655),(1324,132506252378321),(1326,932325396946477194),(1328,11142315338119445266446),(1329,19647258394225192691040270),(1330,9187564032779678744752),(1331,8523391177432659263602),(1332,139104597278893),(1333,42041298039091981039655947453574930446),(1334,105562780213279),(1335,8892371096552592826482),(1336,132505379938511),(1338,8634044614227690414194),(1339,129207784136843),(1341,129207784038539),(1343,1139531116342493384),(1344,139100906021032),(1345,3481963),(1347,139104060407989),(1349,1139543211641249949),(1350,3416427),(1351,986407080079450226),(1352,1099002568590942322),(1353,9335169526508390031475),(1354,1085497268072218825),(1356,9187564032779745624237),(1358,1058466323049865370),(1359,12987016787981637378080),(1360,1017931727581429874),(1361,1080943079768596527),(1362,14020088508102268911676),(1363,27506087995559712257204238),(1364,1139534962686836850),(1365,1040445326866129038),(1366,8486470663288824971407),(1367,8486470663288824971398),(1368,70730462473201303516487794),(1369,1013428127551529110),(1370,1139547610493157490),(1372,1040449725315760270),(1373,968390482010407111),(1374,1013431426891849943),(1375,8338874179505261527154),(1377,118211594215559),(1378,995413729243398294),(1379,995409880751382726),(1380,968388282987135177),(1381,139102785249468),(1382,123709622509772),(1383,7084401006900703273116),(1384,9187451444438664429682),(1386,986406527370879090),(1387,136904298930380),(1389,7084387452663326171179),(1390,747788327911460538984306098190),(1391,9335174027361318928498),(1392,123709890977992),(1394,136903694032953),(1395,4564076983260720467581598351704078),(1396,9187577558973267247304),(1397,1049459124130234482),(1398,9335151511563212128460),(1402,614088989948012807706455433376),(1403,1121520013012082833),(1404,123709823721632),(1405,139104060407869),(1406,139104060383445),(1408,977398780709625990),(1409,29319845722916825407553568),(1410,29319698112943136233275424),(1411,986407080079573106),(1412,24181431311140196295327758),(1413,986406529921523826),(1414,1753143),(1415,1058466322915647686),(1416,1837521980254511180),(1417,1139547609419292786),(1418,118211594494102),(1419,1058472920589369458),(1420,118209782145162),(1421,66499000698567076326113426),(1422,1292586425544015904),(1423,120410617782426),(1424,986406526230118514),(1425,27808651491856696322809878),(1426,1139534963089514610),(1428,127007620407462),(1429,1121520016703504534),(1430,8634067138824709456076),(1431,9335174018562608398450),(1432,1139547609687883890),(1433,23879015370781403396653070),(1434,9298244509318241820880),(1435,37781108803955435071840278),(1436,13356005721448725102666),(1437,9335174000970690699378),(1438,1121528813870252208),(1439,9335174030111171772494),(1441,29319698112917294823981078),(1442,29319698112917294823981070),(1443,70730683825120790760251596),(1446,86871888756769),(1448,1040449725517127830),(1449,12765709902292852490266),(1450,62871780463815627778539664),(1451,114363102093451),(1454,1139539913509396685),(1455,1139539913509298381),(1457,13577312604388663763017),(1458,131956831862896),(1459,1121520564311597170),(1461,1085494518957400233),(1462,1824026575072108616),(1463,86444948020647964447080479),(1464,8670987639222433071242),(1465,15089945594790528114737),(1466,1058470171138973835),(1467,8338910223695174844530),(1470,1058459725509836934),(1471,9335174026812368273522),(1472,8302021239149329752179),(1473,8634058125577939419334),(1474,309519165923820841466545766479),(1475,1058472919582457970),(1478,75264635363109005894017224),(1479,1121520017039089872),(1480,9335137998014544224463),(1481,1884353),(1482,136901614297260),(1483,1121523315976634537),(1484,1058472919582482546),(1485,1121523315976364201),(1486,136353267212366),(1488,2031671),(1490,8560329705974331457736),(1491,1040445877024596103),(1492,15975173127648921772049),(1493,1121530463808970968),(1495,8302016736099458162803),(1496,129758143275051),(1497,94904624852840169098043423),(1498,8671005660219488985293),(1499,75264487744117670493724786),(1500,1017931725567844466),(1502,1017933924591100018),(1504,827043686533867342118183862342),(1505,74961665925842512922607814),(1506,1139528917520367730),(1508,1058466322848489614),(1509,6774948801943641015287354764525582),(1510,9335169526510470668403),(1511,309520072249192106574746091552),(1512,8634067138824910782578),(1513,111225787599529898595065903),(1514,990912328974811250),(1516,8707921672962785788108),(1517,1842040971433844776),(1518,9335174026808475754610),(1519,129206643695786),(1520,69823546729544850863652978),(1521,132503232192657),(1522,1139544861982859464),(1523,98416425255046),(1526,623997044287575774020696080499),(1527,1121528814205984976),(1528,76473745587107379573063794),(1529,2031798),(1530,9298244509318241714380),(1531,1139547610090717298),(1532,76473745654662473360932978),(1533,75263639076759851607670918),(1534,309519165813032273038830600224),(1535,104576695564619044209549341),(1538,5050916748228279694518374927663136),(1539,23879015370789649801011222),(1540,1121515067424546930),(1543,4206317070394803175430),(1544,1013430326641533073),(1545,123708816728209),(1546,1581102),(1547,569510452340436130371662635030),(1548,34155069322960886986653713),(1549,76171514199766513923891408),(1550,5132046386646391757549858316468368),(1551,1058473471284396146),(1552,9187564043223428407410),(1553,1040449725516931207),(1554,76473192180282668304949362),(1555,9298280537012527595635),(1556,38884462676249622268006569637300264992),(1557,5111746643766496111482519551737903),(1558,30408402863224766256237706587844902943),(1559,136904298438801),(1560,9187564044872695849074),(1562,4612208486017445355549),(1563,9187564043226246914162),(1564,12322933991431280402446),(1565,940939013525403965817992208413),(1567,1139544860908806301),(1568,9298240006267967611082),(1570,9335174029561080242357),(1571,9335038907277064642675),(1572,8855148803294063091727),(1574,13577366650333239771216),(1575,76473745650166570851860680),(1576,1139531116543623282),(1577,120960977551387),(1578,1022604971449958754996294475818),(1579,712762),(1580,75264524642109967228846280),(1581,118761685434451),(1582,34155991687204313848217632),(1585,66498742345067554189582476),(1586,118211594018951),(1587,105563720646689),(1588,8523364149785433104498),(1589,1035945575932190859),(1590,113813212414094),(1591,136355146809450),(1592,1121520566325100658),(1593,76473450484245341574242449),(1594,136354476007629),(1595,1139547609687761010),(1597,118761684885575),(1598,10552240204141474078734),(1599,9335174026810422042738),(1601,1085494518957662409),(1602,1121523315976626377),(1603,9335174016363585175666),(1604,132506990485703),(1605,1139543211977072800),(1607,1139531664151781490),(1608,1121525514999603314),(1609,1044962120432017577),(1610,8670956121169920614514),(1612,1139514621117661341),(1614,2535585955985303143781221217329166),(1615,626464158805286995980201558130),(1616,9187537018878160076914),(1617,76171514199739022441808041),(1618,76171514199764863985188979),(1619,9335106467318923386994),(1621,8892371093253520957623),(1622,1878069771338743868),(1624,127008761258150),(1627,9335137998014275797193),(1628,29319845686869884500394006),(1629,9187564043224904753297),(1630,34155733468823776722993184),(1631,1085491220020101280),(1632,100610615795727),(1633,6774919089568276229852973167591478),(1634,9298244509318174744777),(1635,120960977158219),(1636,837756402579759239),(1637,8892344074404670046384),(1639,121510733349021),(1640,9298023808194401697969),(1641,181974812164168),(1643,8560329705972183711912),(1644,1139544862318362829),(1645,1121523315238314134),(1646,9187523510829668040878),(1647,1085496717980852429),(1648,1121528812594897041),(1649,136903762043084),(1650,1121523315976560841),(1651,1040450275608289415),(1652,8560329705974532849870),(1654,70730278001252016575266930),(1655,1117014218254172342),(1656,1085495068377948360),(1657,1139539913106604205),(1658,11806479192865622130720),(1659,1013428677307007133),(1660,11806479192865622065184),(1661,9187564043226314375342),(1662,1139547610493149365),(1663,616564265785070719723181252782),(1664,71635385522569407101362208),(1665,1139531116678127770),(1666,9335151500564605853842),(1667,1121528812326477993),(1668,616566986089566322167060824244),(1670,9335174025712856965339),(1671,1139543210769096880),(1674,1121520016703463627),(1675,34156139369243294849949728),(1676,7674777888649368551563),(1677,139100905865373),(1678,309514329630174497402702397472),(1679,9187564043225642967215),(1680,623997044324473768516387455091),(1681,8783303496237146274366720655712288),(1682,5050916748228279694518374927654944),(1683,9298244509318174679241),(1684,1139539913509134509),(1685,130306826453197),(1686,12987503185538090393632),(1687,1008925627905630408),(1688,123159866687693),(1691,72544183090809514660061227),(1699,1139547611097399374),(1700,8634058125027780444298),(1701,1044962122311327951),(1705,9335174029561080512725),(1708,113809252556943),(1709,8523373161384681005198),(1711,8486488680436113793171),(1715,986399382491603098),(1718,114363102224523),(1720,1040445877025063113),(1721,1053963273782313099),(1722,1842034374364004401),(1724,34456489031063754745643026),(1725,113808983597131),(1732,9298244509318241714379),(1733,9187564043225576104141),(1734,1058460275534569670),(1735,76171514199766512648708300),(1736,1085485721589465289),(1739,1139543212648243404),(1741,8634058129426230091926),(1742,5132063720829772909830683879964879),(1743,708163969013839053447290413078),(1746,34155991763778153507848224),(1748,1040455772629557383),(1749,1044962121035997319),(1752,1040449725315375251),(1753,9150666051479267909830),(1754,708167596529302768272017711126),(1756,1067469673812541582),(1757,1121530463137489065),(1764,1139534415481405600),(1765,9335137988668561154249),(1766,1139547609419407541),(1767,4169432591649756012561),(1768,95665095450673),(1769,9335174031760506552529),(1772,8855365002463449587776),(1775,1121523315305357481),(1776,76473745654662473696542925),(1780,71032730763038616022532234),(1781,136353335009462),(1784,579421832554398342737652990090),(1787,37782916774043986778521632),(1790,1842004685268148230),(1791,114859759342597481028821024),(1792,37781330205425513064038426),(1793,1824007878944710662),(1794,123709890822301),(1795,1013428677374443677),(1796,1819489987075645487),(1801,932356186829086859),(1802,981904030141407378),(1804,120960977551507),(1807,74961702841851407526166688),(1809,29319845736440270149992480),(1816,1085494517749563561),(1817,14020088509751536082989),(1818,1013430876934512797),(1823,1884374),(1826,8080651300866537078923),(1828,313091682872998208164800610350533086134406),(1830,8265082710607321956496),(1832,19647258443765338347929626),(1833,12987642854850899345440),(1836,1058470170803470504),(1838,623994324019996184319509495980),(1842,8523413684433464967302),(1845,67707557569739948162424879),(1847,37783138180027561815023688),(1850,1040455773166624934),(1851,986402131404865678),(1854,8043708259925788049435),(1856,977399330801049742),(1857,19647258394225192691089440),(1858,1630414672719790122),(1859,1044962121573064870),(1860,128107534688406),(1866,96718677547955175890878481),(1868,1121528813870399654),(1871,1040450824827379878),(1872,104576031409769848825667615),(1874,1035947225669755014),(1875,1121528814205796553),(1876,927828394320977935),(1877,13577312602188029493265),(1879,1121528814205788361),(1881,86446239720617418101612558),(1882,7600896314770914394139),(1883,8855274911783164182555),(1886,119861130215514),(1887,71032730812567764683939986),(1888,12322934001327489499150),(1889,41875428490876228158385511650449162254),(1891,7600923336362504347663),(1894,69823804974949733793865862),(1897,995415378779332754),(1898,9298212975317508284491),(1899,1085495068646342832),(1902,1139543212648366256),(1903,111234162421339913628229664),(1907,1139547610761625714),(1909,96718677547955176427749399),(1911,8265069173412978876431),(1912,1139540462124204220),(1913,1058466873409249419),(1914,9298140911124588765262),(1915,8855364983772758269967),(1918,1085466478122467473),(1920,1121528814205984944),(1924,7464550728467797728579036809797680),(1925,1085491220020134100),(1926,1139544862318485692),(1927,1139547610761887925),(1928,986402131270672523),(1929,12765628834750780792858),(1930,11585037196439035723823),(1932,8855274878243026100282),(1933,9187460452737296728210),(1934,1139544861982810317),(1936,13355929156955920621615),(1938,1085497267669303441),(1944,8043694749126906568850),(1949,1842003587098837032),(1950,8597218685024632193230),(1952,8892344068353730928655),(1953,623997044324487282064853745838),(1954,9187537015030876397771),(1955,8855364996965891448886),(1956,1013428127618662560),(1957,1581110),(1959,126456320155706),(1962,9150666051479267508390),(1963,9150598488137800417440),(1964,8707921672960638042284),(1965,123323420671523352985853984),(1966,9187491979034602627275),(1967,8671005660219421343883),(1968,960756330244797690802749276192),(1970,9298244509318241714317),(1975,1013431426757615773),(1982,1044962121572728967),(1984,8855148803289835233310),(1988,1302574),(1990,10551929462364255281166),(1992,12322906976431257542670),(1994,75264524642109965081100456),(1996,8265123242997524987979),(1997,117659959279639),(1999,7600923335263932358715),(2000,8634004010904221769771),(2001,225322920576877649162462814222),(2003,24181431311148993462222862),(2007,1085494517682217105),(2012,11806425149670160719904),(2013,1621361843598065703),(2015,23878388113937700028153887),(2017,13577312604387052888081),(2018,2398328957001978265617),(2019,1080969473349263407),(2026,9298280541962477576307),(2028,1121528813870227632),(2030,106390084321065885076029457),(2034,1085487920612253835),(2035,1121530463808970936),(2036,1139539912234213546),(2037,1085496716705767594),(2038,1085496717511073962),(2041,13577312602188029632529),(2044,34457669766817254902169618),(2046,18136064199188363872485390),(2048,1751930493697449994),(2050,1013430876934668495),(2053,1121528813467697312),(2056,1121528814205984849),(2061,17833574498879822037737478),(2065,1139543212782420168),(2066,9335174032310597722319),(2069,1823983689688825871),(2070,950361788171845811),(2074,1085491220019675281),(2084,8855491110951476633678),(2088,86441553765684210439553055),(2090,309514329630174494103362068497),(2092,14206428078128464511811598),(2098,1121528813870096557),(2100,9187577550176570228920),(2101,1121528812259319953),(2102,136351656190009),(2103,10551893420373096783894),(2105,9335110971468507898056),(2108,23878683284360327426474001),(2111,279807093454708262015361998880),(2112,34155991763780352463994912),(2113,104576695564622343550132250),(2114,9298140877039728304144),(2119,8043708243427744768027),(2121,1059696320886729280101571313679),(2122,136351656935452),(2123,1121528813870317752),(2130,264946673867810079443064709137),(2131,1085494517749383337),(2132,131956831314032),(2136,9298244509318241558704),(2137,9298212975316300472413),(2140,5050916749743348250800121921994896),(2144,9335174030110903369933),(2150,5801308950768048777645503533146144),(2151,3579078221848289452046),(2152,136354073067610),(2154,7600896314764337471503),(2157,6369300612288459074867893543829551),(2158,747786513489713412628992614414),(2159,8855491099955487432747),(2160,41875550224941885146564326238527291406),(2161,138555109589116),(2163,128658296430698),(2164,136351925583930),(2166,126458468679770),(2167,5801348568476083368658189708288032),(2171,136355549462640),(2172,1884215),(2173,1884342),(2174,2031830),(2175,86871888371745),(2176,9150566947541339070491),(2179,9298086840441269624910),(2180,113252852031503),(2182,131947905556559),(2183,131955220553809),(2184,12987588805058301231136),(2185,123155906691105),(2187,136353804419100),(2191,136355549724784),(2192,940910601039015841510602686524),(2196,8117414155483744403483),(2199,708167595791243854139286085654),(2202,136349106462736),(2204,9298212957725321977899),(2206,1058470170803527819),(2209,74961665925842512922607687),(2212,596757829619378413292138127536),(2215,34564106502593652944883161886815764614),(2216,12322888955985366671374),(2217,111527207249060129654824974),(2222,1040455771018895529),(2223,117658348314654),(2241,1499182),(2243,76170370064718250629636177),(2244,1884281),(2250,264943046905883795369207521306),(2255,981871590654828571),(2257,708171221535739103332985470998),(2259,18943669410329915909079727572120764447),(2261,1058466873409659027),(2262,76171182131347190535807123),(2265,1499200),(2275,1139531116342124698),(2279,2031846),(2281,37783396411922745173434400),(2283,9262120979),(2284,91277847339953085911261215),(2286,11806713413031996907552),(2300,1139534415280079048),(2304,777488611213829415970521333810),(2305,8560329700476840362167),(2306,8560329700476840386743),(2309,8302021239699354034383),(2311,8302021240799134081227),(2315,1040449725517127703),(2317,1531950),(2318,70730683838633239379574991),(2327,75264524642109967430238414),(2337,30908242657111673064529238687224348704),(2346,12765561280206010277919),(2348,27808651527885493341773846),(2354,128658296979562),(2357,123158188507169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546962 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11d409ac3c51a31 0x2b84052808b0132 0x12b4060855b0296 0x107429e853b0d12) (w 0x3061c6838506fe 0x304025841d1221 0x229401e889e8313 0x2d5a0c8c8931142)) (q (w 0xe340048b1b087e 0x30409d83850072 0x3d7c1838ac48483 0xee4454815f0b46) (w 0x2c6c0c4804b0482 0x30401c80090276 0x22b2120c38d070a 0x264c3b48589088e))) (q (q (w 0x64419587630eba 0x14fc1cc81150316 0xdfc53f84e715c2 0xe2c4108ab9170e) (w 0x19bc154846700a2 0x118421f83b909be 0x62420e804b0482 0xe14004813b1636)) (q (w 0x62e0608039071a 0x21a440a856d1161 0x2eac35080c6856f 0x137c33782a90316) (w 0x20ac487843f0772 0x2b841208ab908c2 0x2c6c1cc818914fe 0x30409d804b0072)))) (q (q (q (w 0x10740048385071a 0x1344722403986fe 0x1c841e6805904ca 0x31ac25e40c18072) (w 0xe420e800909ca 0x10746c88f10818f 0x62e26488208313 0x11844338a270132)) (q (w 0x468a120c41d0dde 0x65c2c487b10e6a 0x154c27f80f3020e 0x29c447484a70a26) (w 0x21341208467090e 0x204c47e83490312 0x1a9447c889d115e 0xe41bf80c71056))) (q (q (w 0x3061c280c11fca 0x22b4408856d10c9 0x457c55c856a818f 0x107442e885b1ca2) (w 0x12c08a803906fe 0x2ae44154107827e 0x201c728856b0d4e 0x45401c841d0ada)) (q (w 0xdfc7e381070096 0x23f41408e00820f 0x2ae4854856b113a 0x107435386a51056) (w 0x30401c804b022a 0xe648d9838b1042 0xe620c4c37f027e 0x219a0cbc37f071a))))) (q (q (q (q (w 0x457c0da886d03d6 0x200442d869d0d4a 0x15ac0f5882a8483 0x46cc01c8a630d4e) (w 0x228c2ba885284cb 0x994342869d226a 0x14ea132c03906fe 0x1a9c2b5882b09ee)) (q (w 0x43401c841d14c6 0x20847e3824104ca 0x1c404580970132 0x6240cb80c10072) (w 0x624052837f09ce 0xecc1e1834e821b 0x11720c4c41d0b1e 0x3c441e1819792ea))) (q (q (w 0x12f420e8189002a 0x4ec01c841d0012 0x3061c280c1021a 0x544ee89c1032d) (w 0x12f429e853b1a06 0x30401c841d0012 0x118c1f984fc821b 0x62651e89dd0786)) (q (w 0xd04083800f1165 0x29c44a6814b1de2 0x2d5c4888db908ce 0x62429a84a70732) (w 0xdc55c85a505da 0xe3401c837f083a 0x4ec41083850182 0xe4390810d0096)))) (q (q (q (w 0x3924379400f8716 0x27742538db9150e 0x4ec1c3891114fe 0x2ae400780510702) (w 0xe604c8005083a 0x107455c800f110d 0x192c13a40c18132 0x6f40df81e30c72)) (q (w 0x15fc301815f057e 0x384570843f0b46 0x4ec01c80c117aa 0x2444004800500a2) (w 0x107455c838708c2 0x107473b800f0132 0x243c46c40398132 0x1a9c060c4ad1ae6))) (q (q (w 0x490c44541079056 0x1abc4ea897713b6 0x384c083894d1056 0x1bec007846108ce) (w 0x107400280990072 0x50c09d813f0732 0x25ec1ae41078702 0x29c40608ca50a6a)) (q (w 0x11844888e13020e 0x1404c80390df6 0x25ec0944107883a 0x2b7a086c44d1332) (w 0x4346278441188e 0x24440838a7f13ba 0xe420e809908c2 0x20ac4b18381027e)))))) (q (q (q (q (q (w 0x2e1a083c00f0072 0x1bec41581070d4e 0x14028841d0132 0x107404c8e770072) (w 0x25c04591128073 0x135c70f4107814a 0x14dc0b48e350eae 0x22c20e855b18ce)) (q (w 0x61c0528097008a 0x25c0458b4d020e 0x26dc09a410d814a 0x2d3209ac03915c2) (w 0x482c2cc415f8ab6 0x434083815f0a6e 0x25c045841d030e 0x3c4404107814a))) (q (q (w 0x29404b873f026a 0x1cfc57089b71592 0x221c344410d883a 0x14ec27b800f083a) (w 0x11e400b4135883a 0x20140da887a802f 0x14f4007809a82bf 0x5c4454169883a)) (q (w 0x22242228deb17de 0x1abc1dc8885100a 0x5a419d845b078a 0x29404580391042) (w 0x3c415810d020e 0x134c09a8009097a 0x207c20e853d0a76 0x26a00bc0a5012e)))) (q (q (q (w 0x14f400b804d170e 0x29409a8009097a 0x43ea00bc41d001e 0x2b7c0af4097801e) (w 0xfa46dc8a710296 0x20844b286af0182 0x4fc0a1813b0072 0x20ac23084651222)) (q (w 0x2e1c007804b1572 0x25c00b8051083a 0x25c55c882b0d4e 0x3e20e80170096) (w 0x5e00791ab0015 0x308a01cc4b10a71 0x2a9a028c5a30cda 0x181459940978946))) (q (q (w 0x1e412e409b9daa 0x18c40ae40a584fe 0x97a060c47d0c3e 0x19142d685ab0b62) (w 0x347c1124107a2a6 0x1f04036410d8baa 0x10c195406d82a2 0x2c4c31f40438652)) (q (w 0x2b6c45841359416 0xc3c1d0825b0287 0x1ec4367877113b2 0x36942c585c70b5a) (w 0x5762d08abe82a3 0x257a0afc46d06d1 0x1c4a0b4c545133a 0x7d20c4c05918ea))))) (q (q (q (q (w 0xe8454f82cb07ca 0x65e3b487a7073e 0x136a0dacfd90f65 0x425a093c5d5024e) (w 0x6d20f1cfd919c6 0x429a0f1c1e305c2 0x8e43714225853a 0x37fc5ed81b91316)) (q (w 0x1cb43f889170ed2 0x38248c1423982f6 0x9960f987b08483 0x9d60be81a508a9) (w 0x9fe45581251125 0x76c4af80ff123d 0xb2e2898ad081ff 0x2c2c64a8a8f229d))) (q (q (w 0x158c66785a319c6 0x318c00080e10122 0xdfc2e440918596 0xa6418f83ae860f) (w 0x20a42ce84e08653 0x182c1088b851482 0x17942a285b91066 0x146413b883b106a)) (q (w 0x2cec1ca85c70a0e 0x266c6048825075e 0x6f41be831d06ce 0xc1c416837f030e) (w 0x20842c0801b21fe 0x20a40fb8832863b 0x161438b846d0422 0x377c36785070cf2)))) (q (q (q (w 0x20841bf90f90bba 0xcee3d48825063e 0x22419d8ca31069 0x209441d81250a8a) (w 0xca41be834106de 0xc740e08299063e 0xdfc41181870702 0xc1c40f9113105a)) (q (w 0xa662c0801b21fe 0x318c4a68a6721f5 0x19c14982cb0122 0x6fc262837d06d6) (w 0xe4c0c383070532 0x1604889801b06fe 0x2fca00dc81f21fe 0xe0c00d806786fe))) (q (q (w 0x24601f882e8037 0x165a149c5a119ad 0x6c0484299899e 0x39625a80e48037) (w 0x17218ec47106f5 0x14da00dc01b007e 0x16218fc4b3026e 0x2c541dc43298a0e)) (q (w 0x44c78e048677 0xd3e5668cf70b2e 0x19ba1b3ca0d0bf1 0xdbe254836b8cee) (w 0x2acc1e1801509f9 0xd3e1a78f4886f7 0x3bf21c3c6230d3d 0x3bbc274439399c2))))))) (q (q (q (q (q (q (w 0x140c7408504872b 0x2e9c1e88df0875f 0x14fc6b94005800a 0x4f41da8be08787) (w 0xb845d543db99c6 0x380c70443f1a12e 0x11063e381c0883b 0x116e1f08d0d1415)) (q (w 0x77a232c345073d 0x14fc2c344758b42 0x3b0c276809a894f 0x12b463844bd82e6) (w 0x133e11f8c56898b 0x23ca269c7e911b9 0x24da26bc4d31c02 0x5ea26dc8e12166))) (q (q (w 0x151c49b44df8e6a 0x221443d883f09d3 0x13b641586af1d7a 0x228c47284e910a5) (w 0x13a641586a113c2 0x87a1eac3b307a9 0x14de48b87350f4e 0x2014237821500ee)) (q (w 0x13c443e40778d5e 0x46403b821589d6 0x229a03bc6af10fe 0x97a2b5c8ab20a2) (w 0x2dba130c2611a6e 0x228c4298547046e 0x1a1405188e511e2 0x16fc0b988570d3a)))) (q (q (q (w 0x16161c588228aeb 0x151c11b458f8ba6 0x209c11a884f11d6 0x1cb44d585bf02ca) (w 0x215c75987310ea2 0x82472c423582e6 0x14ac2518b6b07fe 0x8451886b7107a)) (q (w 0x1684023801d08ea 0x20842df85a9046a 0x215c759872d140e 0x9041cf402182e6) (w 0x12fc16285510eee 0x8dc3ef854d068e 0x23944418849015e 0x8446e88991156))) (q (q (w 0x245c4d587690f4e 0x20840438eb30e5a 0x113427485d30b1e 0x15d42df817310ae) (w 0x2be2b4890a8043 0x31cc34a81bd0541 0x187454984491e1a 0xe7c39481c0837b)) (q (w 0x6f41a0837106e6 0x21e42968bb28413 0x208445181251202 0x8d410480ae846b) (w 0x26ac5038a8d0ed2 0x21c828872d122e 0x4e4451838b1042 0x1a1405188e511e2))))) (q (q (q (q (w 0x2be01081730d3a 0x12a45e285070335 0x119c32883bb160a 0xa3485385d91426) (w 0x10146478a8b0382 0x31bc4fc896519de 0x90622684750716 0x27e2224c38b21d1)) (q (w 0x223c87183490626 0x904224838b13ee 0x174c057802102e6 0x7cc5468a428483) (w 0xeec22b87910f16 0x2dac2ec859d1926 0x10146478a8b0382 0x49444b889f0002))) (q (q (w 0x2084043802104fe 0x2bc1c8844d08ea 0x38c2189c24102e6 0x2ccc23381c10776) (w 0x10147c88c8f1516 0x11d444b889f0002 0x5e4398878d089a 0x429c14e88148893)) (q (w 0xeec2fc846708de 0x2a2c0e085d91926 0x1a844158001191e 0x11248d388eb1202) (w 0xc4c0bc87310f1a 0x16a40b984750722 0x174c0578021089a 0x861208821010e)))) (q (q (q (w 0xc4e41385c11075 0x2094189809113c1 0x420c44f4313810e 0x8418944499136) (w 0x8605782411042 0x6c41586a10271 0x8641681730042 0x3b72057c38b0145)) (q (w 0x2b3c26a84fd0b6a 0x2a1c3c189cd0dda 0x18740ef84b90de6 0x2a343b482350412) (w 0x1cb448b89ab140e 0xa7c057882120a2 0x113434e812b0d0a 0x208a057c8250042))) (q (q (w 0x30ec4294139867a 0x26ac50387f1045a 0x4144264872d226a 0x242c1a4838b1042) (w 0x1a7409586850146 0x8441280af024a 0x82600d812a815f 0x2a1c56740af815e)) (q (w 0x3074314822d1422 0x144430b8593159a 0x67e33f819f0716 0x469c48086a10559) (w 0x174c41285851042 0x84057818d0b52 0x15bc6938e04846b 0xe6424c85990b36)))))) (q (q (q (q (q (w 0x63411a818714da 0x20b40108173015e 0x3f4023882a8043 0x1a7445140af81e6) (w 0x247c03880a8846b 0x151c11b867b0256 0x3ebc89a40a9824a 0xdc41b9856d0382)) (q (w 0x2a442981bd0682 0x22dc092882111e2 0x47e20dec2350d3a 0x27c42438d97152a) (w 0x18741c58b9d037a 0x845ce41bd8042 0x1a405880d8846f 0x452490e83f90b9e))) (q (q (w 0x36624583cd168e 0x45241a082771ca1 0x429489a848b01b2 0x240443c80a910a6) (w 0x5cc34e812b11e2 0x1a1409288210b4e 0x8dc1c58b6b046a 0x2d52054c1bd0b4e)) (q (w 0x39d41e691490162 0x4ac06cc4870af6 0x8dc1c580a91916 0x28c0b981bd0b4e) (w 0x6f64c990928153 0x141c4108c9d10e6 0x164092838b0692 0x1a1447888a31216)))) (q (q (q (w 0x8dc120c69d0256 0x18340c040a98152 0x8dc054812b090e 0x36490e8cbe853f) (w 0x36624381810a22 0x169c054838b0256 0x28c0b98237053e 0x60601088288153)) (q (w 0x70211bcb1916a1 0x6f214fca8b191e 0x2b2c099858b0682 0x324a099c8bf08ce) (w 0x297460e41bd8bb2 0xf345a38d1908c6 0x327c1288afc8627 0x94623e8a711596))) (q (q (w 0xe2c53780cd0626 0x6f402c8dcb18d2 0x2b1c5c14313879a 0x5cc18990fc86e7) (w 0x4522189c0a90302 0x284c128846304da 0xf345378dcb019a 0xa34853425180b2)) (q (w 0xe44128896484db 0x2a40c0831302e6 0x7f45cc81c084a3 0x7f62d08009083e) (w 0xee41e285d70ffd 0x7f400582bb11de 0x36a466f8b1700b2 0x2f0a0fec5a116d6))))) (q (q (q (q (w 0xedc1ff8071012e 0x2d1c4dd84630766 0x39ac4ad4097879a 0x12a45a880f31686) (w 0x25c233848b14e2 0x164283812502e6 0xc8c028830c851b 0x2c415080a11632)) (q (w 0x452468c86ff0406 0x121c2bd80d90cfe 0x29bc63483cd03fa 0x202482a88ac80a3) (w 0x25c146848b1172 0x141c1c5882100a2 0x6040fe817300b2 0x43f441280a904a2))) (q (q (w 0x16463a8b4680a3 0x2d0c05988f281b3 0x12a44f68b5101e6 0x141c06c846714e2) (w 0xa360928059019a 0x1c44f6827704e1 0xa34243857b2292 0xa360928059019a)) (q (w 0x128c23392171971 0x22b402a80d90a8a 0x22e409280590a0e 0x334412828d007e) (w 0x60412880a900b2 0x139c131403f80a2 0x41b405940558b7e 0x209c41d882301fa)))) (q (q (q (w 0x2094028882b04a2 0x278201fc82d007e 0x64c0fe8af50036 0x29b4245801b030e) (w 0x8401f882904d6 0xfc00d8965104e 0x11b43e791828043 0x228c44d88a1007f)) (q (w 0x8cc0cb4051912a 0x28b43a8864504ba 0x245c23682810e56 0x414434e88fb0e62) (w 0x16a41c58821010e 0x1a7447840a99052 0x84028882d0152 0x2a6010883480a3))) (q (q (w 0x1d32028c0510145 0xf7c0fa40b3834e 0xd141a18a2d1fe6 0x283c48e873104e2) (w 0x20644af828908e2 0x2dba097c125025e 0x6062238769122e 0x111a0c9c853068e)) (q (w 0x8b40c941f59232 0x16a4482812b025e 0x8411a88290d3a 0x14641680a300a2) (w 0x11e40c9c0711689 0x141c47888191456 0x161c1cb814c83fb 0x7cc23b87b10fb6)))))))) (q (q (q (q (q (q (q (w 0x2c62119c281168a 0x8d64c18ab9083e 0x1da41198343088d 0x3e8c1388917041a) (w 0xa0411a807112be 0x1b642f5838b1042 0x49412085070b4e 0x239447880591282)) (q (w 0x16a434e812b11f6 0x8ce41280510042 0x2504566847b0b4d 0x8cc0958059079a) (w 0x146051802100a2 0x8ce02c83cd0dad 0x146413820900a1 0x65e23681970c89))) (q (q (w 0x65c6ba8b110d61 0x1da422383450686 0x1cc448b8543145a 0x16a448f8cb91686) (w 0x8d6236812505d6 0x90617585a91859 0x9464158cc10429 0x3cc1208901008e)) (q (w 0x2324478846d046a 0x20ac01f809084bb 0x20a4412825d0d42 0x88c53d8056807f) (w 0x2c75f83ff00b6 0x295425184b50462 0x15e0b985a1003a 0x24047508c7b08a1)))) (q (q (q (w 0x281c3c6909500ae 0x1cb439885470a0e 0x27e448f8cb91686 0x15e874812512ca) (w 0x1e9c22883dd153d 0x3a843cf89a50f1a 0x1c1c0538797094a 0x2c242a0807d2002)) (q (w 0x3d4480840503ca 0x208402b80af01f2 0x16a4447812f0572 0x274c4fc846d12c6) (w 0x1df202bd0e9024a 0x143c360826316e6 0x245c2a085430d7a 0x49448f8cb91686))) (q (q (w 0x1f7c06884c280b7 0x281c3d38ea1153e 0xb4a03ec72d122e 0x35d443883430f1a) (w 0x1df41dd80cf0196 0x143c2818c5d01fe 0x141c35c86b50d7a 0x150402d80f30d46)) (q (w 0x32e23681e50a86 0xeec4d288370a09 0x32c54f8cbd0f4e 0x10140f2854300fa) (w 0x16c07980471112 0x43a423680570d46 0x27e44e9896512c6 0x2a4028882d007e))))) (q (q (q (q (w 0x16a41c58494807f 0xbac028803f031a 0x42944104057904a 0x2cc1c5880b00b7) (w 0xd041a48f9f1196 0x32e108918280fb 0x111c3b4875d065a 0x225473e88c300fa)) (q (w 0x634054817300ae 0x203a02bc051007e 0x1aec4738eab0166 0x1f6c1a083490b7e) (w 0x7cc531897914ae 0x208414080870422 0x226447288e10716 0x6340548057117a))) (q (q (w 0x214a01fc051007e 0x1da411689ed0062 0x2fca018c965122e 0x3cc1d7403f807e) (w 0x119c1638b4300e2 0x23fc1c580971042 0xf342838db30b42 0x1f5c88f88ed00b2)) (q (w 0x15e17585a91142 0x118c68c8a5d100d 0x20843e7846708f2 0x225c1e68c690716) (w 0x2e203ec8a31136 0x1cf40a6820b0c12 0x111c4aa83450686 0x245c51687510ed2)))) (q (q (q (w 0xa0417585a90e62 0x3cc02390fc8153 0xe2c41080a90b8a 0xfc02b807d11e2) (w 0x2e60b9802100a2 0x1a8441582fb00b1 0x14401085a10172 0x1cf44aa40b9807e)) (q (w 0xe2c41088790502 0x1da422383450686 0x16a439889170ea2 0x174412a40f585d6) (w 0x29c38080ff88ee 0x394437c83450686 0x24dc07b828100f6 0x20ac410887909d6))) (q (q (w 0x1c400889830716 0x3d42e2896101e6 0x15c03e812511e2 0x5cc0108051007e) (w 0x5bc42540118172 0xd041a38f310092 0x1c47288ab9004e 0x2534163821109ba)) (q (w 0x1f3c487895b11d6 0x25c41084670502 0x1641e68c690716 0x2e400886a11056) (w 0x5cc02b807d024a 0xbac02880210b52 0xb1c4104011807e 0x23fc2bd838b00e2)))))) (q (q (q (q (q (w 0xbac2d488a1223e 0x16c40c4049831a 0x242c42980b30716 0x15e1a08349068e) (w 0xcb402dc38b10f1 0x1f622387690eba 0x15e092890100ae 0x1a8404bc0251055)) (q (w 0x634024882500ae 0xfc02880210022 0x118c52e880e8023 0x1f3c23384791a32) (w 0x1f2474240499042 0x1c40a581f31376 0x12446e857b0a22 0xe2c41082810422))) (q (q (w 0x36cc2ce85a111c2 0x233402c83cd18d2 0x4444c88e511c6 0xfc028802102e6) (w 0x260c08580268023 0x2d12002c093000a 0x1a8c038880508f2 0x37ac87b81fd1456)) (q (w 0x20e2013c9f90a0e 0x208406c84670f9e 0x5cc4fc8027000a 0x259402c8deb21ee) (w 0xe72013d0d1024a 0x438c21d876915f6 0xf044dd921d122e 0x1c44f6814b12be)))) (q (q (q (w 0x9c2bd8511159a 0x37ac02c8db30b42 0x84868896521d2 0x46008803f00a2) (w 0x4600891b313ed 0x46008801b21f9 0x86410828123b1 0x1622013c01b12c9)) (q (w 0x359a01fc4690a9e 0x65a024cef30982 0x1e4476040518fa2 0xa0430381f307fe) (w 0x4405e90fc80af 0x11b402b409384d6 0x2f8202bc087120a 0x1a8441540a78f9a))) (q (q (w 0x2d7458b80a70167 0x1de2053c0110b42 0x2cc2d084b11542 0xe2c4108057014e) (w 0x24c13585a10022 0x1da4232805080af 0x24e070896480a3 0x9ac2d0801100ae)) (q (w 0x29dc5754057905e 0x2541848be7183e 0x29e2d08047003a 0x4aa02bc0571051) (w 0x2e602b80110312 0x14ca05ec4670325 0x2a7206ccb9113ba 0x1a0400584b707ce))))) (q (q (q (q (w 0x3c05c85a105da 0x15e413801100ae 0xd242b640b9804a 0x3de40588cb01eb) (w 0x280205cc0b90255 0x139c76b81c304ee 0x15542ad85d71962 0xffc584410b95c2)) (q (w 0x12b423381150a6a 0x42c78585950d1a 0x20a448d85a1010e 0x29c037838b1042) (w 0x1be00880570172 0x127c7668a051991 0x1ba41fa893f1466 0x15645ae8b170b2a))) (q (q (w 0x1de2085c0a70b42 0x16842aa8c410a5e 0xac0dd8f58825f 0x77404f8cb11eaa) (w 0x29c5b8800b082a 0xae1c585a1177a 0x1bc085812f052a 0x4402b80a7177a)) (q (w 0x1be05c85a102e6 0x1a3425683e702b9 0x1bc04940a78b42 0x1be00880b90b42) (w 0x35c2049c63302e9 0x81a05ccae1136e 0x8cc5c087130126 0x24f400a85332356)))) (q (q (q (w 0x2e400b81dd1b56 0x121c4f485c90836 0x14cc00b848107a2 0x15c037841b0172) (w 0x117202bc8270022 0x15a037c3c5090a 0x29b2049c17324d6 0x15a097c187206a)) (q (w 0x42c01541758412 0x156c779812f004e 0x5cc02b80930732 0x52a015c1750022) (w 0xac49e8533095a 0x24c1cc855b02ea 0xae02b801102e6 0x2cb202bcb111eb5))) (q (q (w 0x1f2049cbcd149e 0x1f64518117068e 0x36a4005848d0255 0xac008800f0b4e) (w 0x3c246800a8217 0x450c53541759b52 0x20844ee808717a2 0x626258838b1956)) (q (w 0xd1c33d89ad0435 0x8e20c9c8a3022e 0x14242c18b110eee 0x12c411b419789d6) (w 0x2a0c74241e5801e 0x1c43b0848b08c2 0xd1c0c9821b0582 0x228c0b98853022e))))))) (q (q (q (q (q (q (w 0x7f643c88211202 0xa7c00583d10379 0x36a400541bd9432 0x194a103c00f177a) (w 0x2f5459682098876 0xe7435e85870a7e 0x119c13b87690f4e 0x41bc1b4898b122e)) (q (w 0x139c1c58821010e 0x12c441c802b0312 0xd8210dc01104d6 0x230c75a8f9f0196) (w 0x209401581730436 0x1e9c2538bd48197 0x5e4599891707fe 0x14341c58821010e))) (q (q (w 0xeec59081151072 0x12c406580f30a0a 0x32e414826b0022 0x3cc2838b1d20dd) (w 0x157c2b18b1517c2 0x308c676853f199e 0x474c465421b8962 0x268401c91c70a7e)) (q (w 0x32c1c588210436 0x308c41288390056 0x32e13580110962 0x2084777842b1471) (w 0x5cc42581170716 0x3cc0e190588437 0x175c1e48b150b86 0x20846678eef0422)))) (q (q (q (w 0x23cc10d838b19da 0x32c47588bf0312 0xac0b984b11846 0x2cc412826b0022) (w 0x44341b440cb9072 0xa047284189810e 0x3e7c46282110437 0x5cc0c488c31d6a)) (q (w 0x12c42b28cec8447 0x12c461182230467 0x441c588210166 0xd2446542378056) (w 0x1cd43f8906f2242 0x3cc88887b10f52 0x33b429f8ccf162a 0x20ac2588c230446))) (q (q (w 0x8dc1c588210d42 0x20e413580110056 0x2c82111c0cb104a 0x25e44f080f3022a) (w 0x3bbc10882810d7e 0x23ac476918302e6 0x4441280cb0446 0x5cc935826b0056)) (q (w 0x3e607c817a8197 0x32e41c80cb0be9 0x19e42f8859d0cad 0x83e1078e330c26) (w 0x32c00881e50165 0x146a059c26b1072 0x36c45a1800b08ce 0x3cc02c8507022a))))) (q (q (q (q (w 0x20e405985f48197 0x2cc4fb91b30167 0x214c21590da8167 0x21c83c9135034e) (w 0xd241c5882110f2 0x2b84049867f1216 0x4ac2d381731906 0x24e34e88a3173a)) (q (w 0x242c68186090f05 0xd241a18115029a 0x298c4bc87db068a 0xa0452b80b703e6) (w 0x208443c8853010e 0x24c482838b00fa 0x1a740958b9d1146 0xac05980110b52))) (q (q (w 0xfb42904093a366 0x64c429829f03aa 0x20ac45d86a1010e 0x15645e8819f1e16) (w 0x2cc1c588210056 0x141205bc0110126 0x1a3c6c48b190b6a 0x14842588bd51ae6)) (q (w 0xc545708a591e16 0x2cc01580b7198a 0x10a205bc0110126 0xcdc1ba81030b76) (w 0x8cc54386f31636 0x2cb46118d731a56 0x43f42ac84b10072 0x4404980b30056)))) (q (q (q (w 0x2af45f0412b82e6 0xc320a6c5550aae 0xaec07285bb12e2 0x35cc6768b1b1632) (w 0x308c0a68bd10072 0xe2c01040e58962 0x24042238769125e 0x447c4e786a10692)) (q (w 0x39441588bb112e 0x2cc01580b70256 0x46cc0b980110126 0x25ec09d84268043) (w 0x156c2cc8597130a 0xac00881730732 0x8400d81870166 0x2be429084168127))) (q (q (w 0xe642ad801b030e 0x123c75490e0816f 0x20d42cc828108ce 0x63c1c58821030e) (w 0x156c5e880b7025e 0x2cc01080930732 0x46cc01581730022 0xfa2049c10b0043)) (q (w 0xaec6288ccb0162 0x103c0d68ba70016 0x1564243800f028a 0x156400781bd054e) (w 0x8404981730166 0x3a5440640b78022 0x31540fe87691822 0x81c43c83490b3a)))))) (q (q (q (q (q (w 0x1a844e788971202 0x208424381e51056 0x2dc6628ae10716 0x2cc00880930056) (w 0x3a7a05bd1b30042 0x304429083c516aa 0x1d44130853081cb 0x3ac08a81790e62)) (q (w 0xc14038800b0cce 0x2e9c6d981c30616 0x3c41e28e9f1556 0x2bb41dc864d035a) (w 0x20840728145081e 0x30946e487250716 0x2cc0158559194e 0x5cc0f2882b001e))) (q (q (w 0x2dc00880930042 0x447c03e911681cb 0xac2ad882b0d42 0x24c01081e50166) (w 0x315203ec0b70022 0x111c2ce876900b6 0x447c48082070692 0x20ac35089cf112e)) (q (w 0x84015807d03ca 0x39405b80110126 0x12245d3405ba366 0x28640f2880d0016) (w 0x46cc0c7800f0ab6 0x84049805b0bd2 0x28c010c0b30022 0xee413483ec80b7)))) (q (q (q (w 0x245203ecf0b1996 0x2964136807d0c52 0x148203ec55917a2 0xc5478585810122) (w 0xe4403e8cc515c2 0x16c059802b0042 0x5da015c1730022 0x306440c8031067a)) (q (w 0x2f5401c83ff022a 0x17d487b8823029a 0x2cc4e9896521d2 0xac008805b0042) (w 0x483c5ea402b904e 0x2594018c059029a 0x84059801100b6 0x4601080270056))) (q (q (w 0x1452010c5851041 0x1d744d287f10cbe 0xae1a487690ed6 0x46b418c800f0015) (w 0x38147b7837a80b7 0x123c57c8f5680fb 0x24e2b7822d034e 0x2ce4a68a090771)) (q (w 0x2de2d187cd1b39 0x4641c80112311 0x179a072c3fd0015 0x392075c61d196e) (w 0x3965de800f0962 0x2c33a83c70fe5 0x57c47840f18cc6 0x24647dc410b920a))))) (q (q (q (q (w 0x4be0678d788257 0x19e42be853f0dc1 0xaa404a866f0b46 0x12c44d587f10656) (w 0x64e044876a831f 0x2c6c7f6814f0afd 0x12c40048ad5192a 0x10cc6bd8b22829f)) (q (w 0x156c421419f8a8a 0x45e08a81170a72 0x338c0868a49212d 0x1edc59e8bef0c3e) (w 0x20847548a62821b 0x2f7c4f383410416 0x127413b8e4d0d8e 0x77c4c08edd131e))) (q (q (w 0x18143bd41a78c3a 0x6f647988cb1036 0x77e3b88cf91049 0x134c1c583490315) (w 0x62e2f789311136 0x6f40c581df0f61 0x1a2c13b85071046 0x262424e802f1fb2)) (q (w 0x20ac0d3810d08ce 0x17540b986a90d4e 0x1a44248418b8022 0x69e30e89811ba6) (w 0x187c0e08ce307e1 0x77e3db8bef044a 0x1bf41d680b50881 0xb84271882300aa)))) (q (q (q (w 0x425c5d580f3061e 0x3294289835d09fe 0x20ac0ef89890922 0x17540d386a90d4e) (w 0xee202ac18b0022 0x97a0c5cce30f12 0x6c47548c63066a 0x704832828b1042)) (q (w 0x110c13b81f91e1e 0x3f648608629087e 0x5cc642818b076e 0x62e0088e990386) (w 0x2cf484b8d1f1491 0x1754374844b245e 0x180413482a0834f 0x309a0f2c7b7167a))) (q (q (w 0x9a417f82a1037e 0x1aa47ec882303f2 0x32140c581e5093a 0x169c74c85d5034e) (w 0x3e520c5c01100aa 0x8940e0829119fa 0x69e2ea87b7167a 0x124437485130f11)) (q (w 0x30aa0d3c5d5034e 0x7f651884e71606 0x26e46580870135 0x22f447083492329) (w 0xd2450042079132 0x81c22c889b1dde 0x7f40b781150136 0x141c7f3867905ce))))))))) (q (q (q (q (q (q (q (q (w 0x20847a18cdd05fe 0x9dc148860905ba 0x2fbc7b282250382 0x70c0b987b7167a) (w 0x17542de83bb1d32 0x69c6908c85194a 0x4402a85a70316 0x13fc18588228137)) (q (w 0x124428986a906ba 0x62c0d38d210136 0x4402a85a71d32 0x2c5c6848bd880ab) (w 0x26e2dc85a10052 0x8041f68cf1193d 0x1edc59e90c103ca 0x62e2ea8ab51416))) (q (q (w 0xbc6e983f32045 0x17543398a0b0316 0x52613381488317 0x1dac51884e71959) (w 0xc3c16f863702e2 0x5c62fe82dd0d9e 0x318c68381fd1041 0x6c40b886fd0382)) (q (w 0x9dc7b28c1b0f6e 0xedc5f78609167a 0x17540c5809b17ea 0x277a0b8c1490a0e) (w 0x5c40de41a78cd2 0x62c0b981490a0e 0x14c2f741718022 0x245c5018993219a)))) (q (q (q (w 0xe8441087690ede 0x5cc0db82771a3e 0x394a029d097061e 0x9dc1d0876f1326) (w 0x1da0f2d097061e 0x3f6424e8b2905fe 0x425c029882b03ca 0x5c4233865b0316)) (q (w 0x4402a809b02e6 0x2254039889e80a7 0x9dc67c88071132 0xee43d88fd90ee2) (w 0x141c69381bd1262 0x119c017865b00a6 0x26c0b9818b02e2 0xe42017c01100aa))) (q (q (w 0x89414881c11842 0x1540b987b7167a 0x2c02029c02f0022 0x272c5ca8d05000e) (w 0x17543678a6906da 0x13b416e80b480e7 0xa5c14e8b950382 0x301461540778baa)) (q (w 0x20b205aca3109ce 0x5bc08a8395099e 0x94c410824f016a 0x291c85882eb0716) (w 0x1cc03b84ef1e02 0x137426886cf1056 0x19dc3ca851309b2 0xbc02984670922))))) (q (q (q (q (w 0x5cc2ea80550136 0x443c017c5a90022 0x1b42029c7210122 0x1e1428186910602) (w 0x1cc43c684550776 0x20b4043882520a2 0x1561c588211052 0x5cc3eb8ef71689)) (q (w 0xa0488481f280e7 0x141c49887b100e6 0x3e8c3118bb080e7 0x338c1ca8b090502) (w 0x237426988ed1dde 0x2084039889b117e 0x1c840b980550716 0xbc00880530b92))) (q (q (w 0xe2c3e28c9c80a7 0x11b448388a10692 0xd24015844680ab 0x231444a88cb1dea) (w 0x1560d2805500ef 0x23cc47683490301 0x24644d88bf11ba 0x5a204dc2870741)) (q (w 0x238c48380b59982 0x414448b805082e3 0x1acc1c588210502 0x20940b8882d0b52) (w 0x5c403b88bc82e3 0x14c2e4809100aa 0x2252029c02f0022 0x4ac82840559e32)))) (q (q (q (w 0xe2c59888210682 0x2a447540778002 0x23744769051234e 0xbac2d4889b117e) (w 0x162429f8b308153 0x7cc42087b11a36 0x228486a8281219e 0x30a095c1731132)) (q (w 0x1cc45a2882b0f1a 0x2084828808700ee 0xf8203bc1250716 0x2112039c00100e6) (w 0x151c5988c771932 0x36ec03b89370a7e 0x85483740778ce6 0x22f40288087122e))) (q (q (w 0xa04039882b00ee 0x2a4887812b106a 0x1acc6dd838b1042 0x1ac2039c6730b52) (w 0xbc411782c50e12 0xe74196832b03de 0x1ec43b8870f073e 0x141c1a089311686)) (q (w 0x139400083e11662 0x280c66140778d66 0x2d0c35787a709e2 0x14fc1f085071262) (w 0x49403b882b126e 0x20bc887882d104a 0x1ce2d4807316fe 0xe2c4108ef70b81)))))) (q (q (q (q (q (w 0x111a03bc173120e 0x11b446583490326 0x2a60d2805500ee 0x420441085c7130d) (w 0x227c6ba80330b42 0x7346ff8353042e 0x1fec3f8844703b6 0x167c3b889d90e6a)) (q (w 0x1d243d887a70f52 0x1cdc35885890e8e 0x2254450854518ae 0x443598173114a) (w 0x20ea019c2eb0b52 0x240a061c0f30866 0x30c0238241016a 0xe2c6e884ca816b))) (q (q (w 0x2d412882348187 0xcc03b80c31196 0x2f02019c0110d66 0xec41ee83e5189a) (w 0x4740bb40778eb6 0x142c275808313c6 0x152c03b8737043e 0x264c4988589007e)) (q (w 0x1dc448b8a03145a 0x111c3b4876d0ede 0x22f447388e30692 0x24405480331132) (w 0x1cc2d486b305d6 0xce008802f00a6 0xbc45a9879b19e9 0xb544b0891f089e)))) (q (q (q (w 0xfe092846d120e 0xbc4890899f19e9 0x49416a891f015e 0xfc77a88cb0692) (w 0xfe7a381a500aa 0x3d8203bc3110135 0x1be43de81b90366 0x24608f8dff1c06)) (q (w 0x32e2041c08301f1 0x20c0488449015e 0x28b43f881db00ee 0x1ea43b88735134a) (w 0x16243d887a70f56 0x2254450887b0a8a 0x10ca03bc5a9114a 0x208c41d843105e2))) (q (q (w 0x1cc01f86b300ee 0x440178053105a 0xb5448f403f8066 0x33d44bf851480ef) (w 0x221403b82f105ea 0x226c46e84d311e6 0x14c0398033007e 0x23f2017c011005e)) (q (w 0x168c1d240338d4a 0x24dc29f83e10faa 0x19cc123882b1e9e 0x194c13b81f2807f) (w 0x338c439861f0f62 0x338486a82cf0a0e 0x119c0b9838b1042 0x14e44a846f100e))))) (q (q (q (q (w 0x1ce6838ce10381 0x1fc43b483f71445 0x1cb448b85b3077e 0x31203bcdb5180e) (w 0x2abc5568505003e 0x3bc03484a302de 0x18ec2838ce31c46 0x47c03b80f307f6)) (q (w 0x59406a81150246 0x1014039882121aa 0x14c618889f17c6 0x2274233846f100e) (w 0x44528545112a 0x5cc01f8e3f0bc2 0x5e41df841c80a7 0x5cc86a85f903e6))) (q (q (w 0x37fc8c18735112a 0x1ea43b88a030fe2 0x14c2c487b10f4e 0xfc4528545113a) (w 0xfe01f883a80a7 0x3cc2838c5b24a9 0x424c48f88730f42 0x224410872d0f52)) (q (w 0xd24092838b0b82 0xfc11f882b0a8a 0x44017883100a6 0x177c096403f905a) (w 0x14e32986550c3e 0x7cc500879122a1 0x40c1fd4073810e 0x42a4140805080ef)))) (q (q (q (w 0x460c82889170d4a 0xbc414823b0d66 0x237a041c03f0022 0x20e01780830d4a) (w 0x5cc86a8281020d 0x460c048c8a1112a 0xf8202ac89d00aa 0x241c04dc38719c6)) (q (w 0xa0408380508153 0x245c2e080a908da 0x1463599051010e 0x2a61a4819319f1) (w 0x2314140809b1196 0x41c5882100a2 0x2d611f88da80a3 0x208428386f511a9))) (q (q (w 0x2d4339838b07c2 0x20ac41489370a7e 0xbc008805500a2 0x23d2028c083007e) (w 0x9840be85b3234e 0x21c39887510f1a 0xbac1c5882120a2 0x4bc28a40c380aa)) (q (w 0x1cd43878cf5123e 0x1fe414382850ee2 0xd248248aa51bee 0x230c46288cb1dea) (w 0x345c2e38ab4818b 0x18241a0831b1042 0xe9c5988b2f0716 0x406188c5018a))))))) (q (q (q (q (q (q (w 0x1542d18b6705d6 0x3161d283e08187 0x20ac49b853f016a 0x1442d180550186) (w 0x20c01f8011005e 0x1244029403f905a 0xfe01f882e80a3 0x15601f802f110d)) (q (w 0x1702028c29100a1 0xa6c87c863d0232 0x22042f0824700a2 0xbc0b9839100d6) (w 0x14602a8011007e 0xd242a280890e21 0x26c3088b650c7a 0xa6c03588810002))) (q (q (w 0xbc008805500a2 0x141c6914051807e 0x2d4c16187a3134a 0x184441d84050a8a) (w 0x36c035812524ca 0x20b444085a30002 0xbc008805100aa 0x249a01fc82f007e)) (q (w 0xd72028cca50a32 0x14429c853b1e8a 0x1ae0ee8f7c80ab 0x277453584f519f5) (w 0x3622041cc850776 0x13d41b4853508ce 0x13fa05ac5d519f6 0x3f640da8ce30d32)))) (q (q (q (w 0x20c02880b48187 0x17542d385bd130e 0x9246dd81c0816b 0x2eaa06acc210ce6) (w 0x243c1b480db8cce 0x175459a84670dd2 0x199c233836881df 0x1f6a07ccbab0292)) (q (w 0x141c901411983e6 0x1ec42fc89310776 0x276416d411d8f22 0x9dc233811d0ee2) (w 0x21c30e8edd1302 0x16f208fc38b1042 0x21c08f85a70106 0x20e2ea838b1042))) (q (q (w 0x47423381df0219 0x208404381790e6a 0x175402a838b022a 0x208404380b4821b) (w 0x20c08685a7130e 0x4401f87210baa 0x10dc62981328107 0x338c41089dd2182)) (q (w 0x351c1c585070a32 0x15403589a0816b 0xc0c06140558baa 0x3a0c13b812703c6) (w 0x261c0e188210422 0x1542d388c31d32 0x232c1a48d25220e 0x20c39085d5016a))))) (q (q (q (q (w 0x2094008803f02e6 0x7042108cf280ab 0x3c72041cdcd0016 0x2d667186c50c46) (w 0x2d467389f30105 0x20e2ed85dd13ba 0x14ea05ac51919fd 0x46432240c39882)) (q (w 0x460c086c0870502 0x4662e3883508da 0x10bc20684c719a5 0x114c498858907ba) (w 0x1e443d880370bf2 0x57c25981f30016 0xe2c41080870502 0x464035910d106a))) (q (q (w 0xfc2f580550a4a 0x13fc39a87c28233 0x223422a85070f22 0x15441a411d88da) (w 0x47c236810c823f 0x4362e3838b1042 0x1e442fc83bb0b79 0x20d4236828103e6)) (q (w 0x169c4c38821010e 0x1c8402a8119021a 0x188c05d8c92821b 0x33cc34381c1172a) (w 0x46667e84210a76 0x47e4f98f451c31 0x108408c8b9b1cb1 0x1ac67e811f0016)))) (q (q (q (w 0x146490241198106 0x20e041811913ba 0x466370865d2401 0x3ad2091c53f199e) (w 0xcaa024c1150092 0x5e419681770006 0x5cc2ed81230092 0x1d7448b84e505d6)) (q (w 0x111c3b587f10ed2 0xe04188cb0692 0x19e42e183030da5 0x1b8428c83c919b6) (w 0x20c465853f0246 0x3bcc88381188093 0x1ac024811f0016 0x1dac3ae87f10006))) (q (q (w 0x232c1a484470ed2 0xe46281730106 0x12631a862f0de5 0x1d7462a86611e29) (w 0x1241a084470ed2 0x2e6c46289dd189e 0x12646182110b4e 0x208402485db0169)) (q (w 0x1dd2024c5a70716 0x3134784854b0cfa 0x28b42e391210dbe 0x1dac3b689870fe2) (w 0x1d6430584471042 0x230c02488cb0692 0x1c8446280030b4e 0xfc0088055021a)))))) (q (q (q (q (q (w 0x25b422d4003904a 0x34ac80883688093 0x32ac410812d010e 0x2f8202ac4b10716) (w 0x1ae1d983b50a32 0x15441a8cc102bd 0x236202ac0110962 0x27c65883b9095a)) (q (w 0x108458b800b03ba 0x2ef45b38e59082a 0x3e2041c5a11736 0x2f445d283b91a62) (w 0xe2c410808701de 0x27e04185d501aa 0x27c69380f919f5 0x3541c58821010e))) (q (q (w 0x1ec410f409f8106 0x20d4236828103e6 0x20ac1c58821010e 0xc02a8011013e) (w 0x308c4d04055807e 0xf2a04fc4b10072 0x16747ec8c5504ee 0x2d61a48c590772)) (q (w 0x349c59680db19f5 0x2f4404f80b50766 0x3494108853f220e 0x3541c588cb1042) (w 0x2c0a04fc0831186 0x2d629f85651f3e 0x182467e85c71a2d 0x2cc434f81c10682)))) (q (q (q (w 0x208414080b518ee 0x116c6dd838b0a0e 0x10c20440b58ce6 0x1ed43c382c90b3e) (w 0x152c5b687730fba 0x448436f8edf0a9e 0x1fec3f88a2d1326 0x1dac3b6876f0eba)) (q (w 0xd2482484470ed2 0x27c46280b51196 0xc04180551186 0x4435985a9104a) (w 0x1062001c03f0a4a 0x10e0b9884d144e 0x15602185531099 0x5e204fc5191fa9))) (q (q (w 0x15c47e40b58496 0x14fc2b2804280af 0x36e00188308087 0x3be10a853702f5) (w 0x2c7c0848bfb0925 0x3e62588b2115d6 0x12c4339896d1499 0x301c1dd895c821b)) (q (w 0xffc079810917f6 0x5cc29e8b21163e 0x477441d41198962 0x44e208fc46700a6) (w 0xaa4195832f0692 0x43408f85a305de 0x26ac3b481890962 0x4540bc872d122e))))) (q (q (q (q (w 0x12c403b83690232 0x2ad208fc825010e 0xdc42ef8b2f0636 0x168c5e885fb17f2) (w 0x19cc4c880430de2 0x48e1c986548087 0x119c2af8ccf0bbe 0xcac79d8056824f)) (q (w 0x26ac3d3820d03de 0x245c7fe82631316 0x2ccc0bc84f10e5a 0x14d429c83ff022a) (w 0x204c23486ad024e 0x1aac04380ef08de 0x340432a41278692 0x14fc66785df1d4e))) (q (q (w 0x48c2fb8c908257 0x10541dc85df1d4e 0x13ca091c12b0a76 0x15c6fe83bd01f6) (w 0x65c1e987990f62 0x844531827b04f2 0x119c08a812311ea 0x11bc409846b08d2)) (q (w 0xd24355808701de 0x83413d8f3a81f7 0xcb41cf839d00ae 0x26ac3b487a70656) (w 0x3ec0bc872d122e 0x15409384a3095a 0x235402188db0692 0x1aac077846d08d2)))) (q (q (q (w 0x20ac412808705d6 0x441c58821023e 0x10e01f80db0006 0x254005814f0b45) (w 0x1dc59080f90212 0x14c4614057821a 0xcb41cf821104ee 0x1cb448b89ab0ed2)) (q (w 0x1a40734053912a 0x141419d8cc9003e 0x5e40798071155e 0x202c248805302ee) (w 0xd2402b81150ada 0xe2c08688211196 0x1ab42f0889502e6 0x25b4525401f8962))) (q (q (w 0x4482029c4b10ce6 0x2c3968c950fe2 0x3cc084853f02f6 0x45475a8b210072) (w 0x7d40bc405782e6 0x232c1a488c500ae 0x32544614057912a 0x424410800b0eb2)) (q (w 0x45475a8b210716 0x14c4658077112a 0x2b0c36481a681cf 0x2abc27f80950cde) (w 0x5dc19580f30552 0x424c3b487330eba 0x39c1c588211f72 0x14c465834900ae)))))))) (q (q (q (q (w 0x12c403b801f118a 0x7e44a801102e6 0x230400f86ab1055 0xfc00180db0086) (w 0x7e2e48003905e 0x42e2021c0031045 0xe446958bd51976 0x12c42ea813d01da)) (q (w 0x3842d0806b0092 0x32e41e1800a80af 0x2f8458f811501be 0x3cc2da81210cee) (w 0x16842588b0712ba 0x36e024883a80ef 0x2d0a03bca8f00ed 0x1ec408a87711dd6))) (q (q (w 0x141c6718a9f163e 0x20d423680db00ee 0x15c41288290962 0xfc0b9882301c2) (w 0x554008801f0006 0x38c1a7401f8006 0x15e19e81af0352 0xa6203bc37f0145)) (q (w 0x440460c88190356 0x274c87b90d1080a 0x42e98c6f0d46 0x259403b818d06fe) (w 0x28e1bf882306fe 0xffc5588c191031 0x14e429a85a1022a 0x43dc25880e1029a)))) (w 0x174c2fa89d312ca 0x208c051807706fe 0x145c02b407786fe 0xaf))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,995415378846400626),(1,554659404363948011002140033055),(2,38884604653134077347378233811682967697),(6,2535541388330094334811160543748113),(7,14698537099),(8,136352328269855),(10,14161666199),(11,1058466873409659014),(12,1121523315909451977),(13,1761313),(14,1058472920454586482),(15,4685791277847899815895538187108383),(16,442414),(17,977368534273679392),(18,15101255872),(19,16644489249),(20,1085496717980836020),(21,6510963002542203947807878729392159),(22,8523364152535823220878),(23,4685791281475193810644015610331167),(24,8523409192380924551282),(25,138553901154419),(26,136903090692231),(28,990912328974418034),(29,623997044324496290913711562926),(30,309519165923766780676683456544),(31,554663031657942712200563261471),(32,76473745582602679024566386),(33,554659404363947946130215796767),(35,1058472920454709362),(36,9335174024612539981938),(40,76171514199764863985311859),(41,76473745605122327905419378),(42,313090685282530799691018944845631382085646),(43,47524951726440963790806034946682257439),(44,127008090284239),(45,9298240006267967594703),(46,15033958433),(47,936862535705043083),(50,72845898136035275971076235),(51,2031809),(53,9187519000632232583282),(54,326709956585003488761982289980815722135566),(55,1040445326933696657),(57,2089286283461090998871428260167711),(59,614088083253594041992696037407),(62,1013431426623332509),(65,9187537021628080119922),(68,1032479775902164654429017956383),(70,10552519427318371049486),(71,871582331471090706600543387680),(72,4868288392391437480103747749535775),(73,9335169517713907490961),(74,1017933926738837618),(75,15101067350),(77,9335174026811630346354),(78,8006855318471955570823),(79,9298280541962410467443),(82,11142189240628413808657),(83,71032915284526946693070962),(84,2535583480105224595538670629683231),(85,1121523315238363340),(86,1121528813870309583),(87,8671010108833265868823),(89,7933054828629254611086),(90,18136064199188913963876366),(91,5132063720829772909830683879923826),(92,8523409193480704614602),(93,9335174025161289031864),(94,63171650280566999824457754),(95,76473745609623726764548210),(96,1085496716705767610),(97,76171182131347190535766170),(98,76473745587108479353143410),(99,4543735167950942730439379034308634),(101,4685768995228058917289347967615007),(102,8892389116448593272946),(106,76473745654668521144508530),(108,9335137998014544208072),(112,8338914727845095194738),(114,8338914727846504489074),(117,626472622171607642006491906256),(120,2821381867769768285201828621824797949308256370),(122,309504657042841293923350167569),(123,41874860400153510006591727773377880090),(127,279803768576577352367650185248),(128,8671010164365583343730),(130,9335173996571570094173),(131,34155954793723862473629710),(133,41210936202300602497567016657275314190),(135,9187460451637516640371),(136,75263639108311990523805835),(137,4612203982417885093917),(139,557139214115542261926719643675),(140,338957629430810519070060458936126218174495),(141,940939013525403961419945697309),(142,4361238033757342429150546114109454),(144,616567892599378012461369319538),(148,626472924402976964624937893966),(149,41377109976755680324017817020023660576),(150,9187446934790850691186),(152,75264524637605818181296335),(154,626472924366146531821647741042),(156,123707272192023),(158,75264155635162102235725938),(160,990912327095312498),(161,8633941019883402027051),(162,66499000662538279307149450),(163,616562451916671906465533198450),(164,9187564043225643221106),(165,123709286916303),(168,22747340240412598083273344210952856103148692299808),(169,8671010155020405497970),(170,1753270),(171,58034269075629479643316253),(172,1139547608681250930),(173,9335174030110500823154),(174,71032915243979706371031154),(175,542281209981927381692559122446),(176,76473708761182573486997692),(177,9335174030109829619916),(179,1139534415615697111),(180,309514329630138465305336471566),(181,122414291183444772564230166),(186,8523413695980551921847),(191,1035947225468428422),(193,16173719607),(194,76473192207307015183794383),(198,1058472921126355058),(199,69290674791636794059016439861548113946),(200,41875550224943700084874300167228350496),(202,37782326473739374294351901),(204,1121528813467205789),(205,7969961829223347151006),(206,73753072219680453824766066),(207,4198810400709563766922617561538582),(208,126456052285468),(209,9335174016915689930866),(210,8855419053355559501905),(211,40712211953318274462248969795362013298),(219,9187564043225575850098),(220,222104838832168),(227,31131758528153741401669642),(229,138542827675707),(232,9187537021624724111406),(233,71335294236808805858263178),(236,616563963000150436861204414632),(243,423402998674928286149736914961),(244,53497365846896096621805582),(245,1121523315909517519),(248,5801323809674264364125649811922976),(249,130868618266211813188427790),(251,71032915266509249380204658),(257,127006882013353),(258,34155991763780352531103776),(260,1085481873164558512),(263,940943844211168035737010921517),(265,9335110967620418527346),(268,8670987641972487217325),(269,279794096136939706915794190362),(270,8523382168583667310797),(272,75264155635160452833616006),(276,6862837375895211745338),(278,123709487816849),(280,27506087995559712257204246),(285,126456320385082),(286,66196437179749895100358790),(287,37782510941182860168790047),(289,9187491979584224264337),(290,71032915284528045936205938),(292,9335174030110097776754),(295,2810212435535938036314063761064562042285187104),(300,94902890714776554564698127),(304,747788327911460495553596801038),(306,106690101873919229694304270),(311,240188478504301524285701414922),(312,19647110820264355939172366),(314,6774919089568719059797132448415758),(319,8043645209524696244251),(327,9335174024612942643314),(329,71032952232041246404968562),(333,126458468417626),(337,626472924366164547869290889416),(338,9187491972435854737441),(341,11585118260682304167978),(342,1843286),(343,18943669410322057190275958781503733807),(345,8338914710249687531634),(346,102816485367922),(347,4746559263987459479714847820873754),(348,34155069282441135797829663),(349,100617327632498),(350,1017931725836279922),(353,240188176272918688670088126495),(355,18943669410329915171187442776304508942),(357,1121514519010951282),(358,4612122915974116933661),(359,9187564034977091125362),(360,7707625170669437038695704552898632),(364,1121528813467689120),(369,1085491219147604110),(370,75262532168530987465097330),(372,73751411801025943633633427),(374,8670987648569691291822),(375,124258908258418),(387,1581171),(398,2292177231887023076820097089806350),(399,8117553798961654112403),(403,14020088509750529499165),(404,127008023109721),(412,8670956121173276180594),(414,123698749366295),(426,119850727104539),(427,126458871070816),(428,75264303290188282170097778),(429,1139514622124212257),(430,76171514199764863649734771),(433,41875550185329618828039415127968317470),(434,972895731307430002),(435,10588791429714879569951),(437,1121513419297931378),(438,1139547609016713330),(439,1121514519010885746),(441,8634071641874446803142),(444,279794096136885655473190256654),(445,1013428677844263113),(451,9335174026811630264434),(455,626472924144758580237777051762),(460,105563720744993),(461,37782916774041237999403034),(465,517287690242628605853346771535619414253600),(468,1121520566324584562),(469,76473745654669071705972919),(470,1121528812863414441),(487,9335174030110165229682),(490,963883583713894534),(491,569518312498392242719450267763),(493,75264155653179249926963314),(496,1139547609688113266),(500,8523382166934332252302),(515,12765628834200420605963),(517,57491484122092335728539755907505143818),(529,10588994084000791658528),(537,309514329630138465305336471574),(538,15200626076826045120544),(542,9335065929973333475361),(547,11806740428032691372064),(556,37783211994024354503131168),(557,9335174024612539990130),(587,827030387648830269847115128846),(589,69823546725036849028481158),(596,118211795902578),(597,972895731307700371),(599,117112149532786),(600,120410953375858),(602,118211661160562),(603,120410684416114),(606,343043510197258061072239566208631807664142),(609,4206258514807447158802),(610,1121520566727778418),(612,2398346971400487780369),(613,309514329630138468605683433504),(615,4612122917624860639263),(617,8265123232001669980187),(619,343041848662213785122819237991125008777247),(621,5111746641948974820441273131073567),(623,1950076232918024206),(624,69823804979453883109982376),(627,1135012671697158205),(635,1040453024387555530),(636,119310837670039),(640,8855491120847081283680),(659,1860030631871299598),(686,43221496380180544797007894),(691,626472924365939348094363811954),(693,5801308950768269715189291750260767),(694,19647258389713345988214801),(696,1139527816330846322),(700,1135030266232520860),(701,1040455223410811022),(710,626471412618535671879138083004),(712,11584821020907001929754),(720,129208120270962),(722,15436898419),(723,15705333875),(727,37782879758955350617096239),(731,37782510941182860571664415),(732,1121525515335147634),(735,981886983817388059),(736,309519467786282299260091490318),(740,1491059),(753,9335174030109896532046),(755,9150670557827942711496),(762,1491065),(767,9335174024063186772175),(770,9298140900131283918875),(775,4868288394206338693908301862920218),(778,69823509831548701609443443),(792,1062978718636040331),(794,9335174029561348718773),(812,8855301948774091194429),(819,134705409843314),(820,134705409581170),(823,134154512908402),(824,842271545871089778),(825,139104933027954),(827,136905641074802),(829,10551803340134145040398),(832,1040455772629491847),(833,117660630016064),(841,1008927827130237128),(847,1139547610761887858),(854,1121511768218574962),(856,15053083658781287170102),(885,13577312604388260847633),(894,623997044324473749823011897524),(899,224851335921670),(901,279807093454649707523289243680),(912,1753203),(913,37222278570141407825091914340938940556),(914,9335133493865563725938),(921,3514655),(923,14462787848422581518390),(924,747786512751789650465547075598),(925,8154325639884241059904),(929,117658348609675),(931,3219811),(933,896344759624742151614636867626),(936,3481903),(938,76473745668179318281838764),(940,309519165923789298674753200160),(942,3383611),(943,43223045924703183296651290),(947,9187491979034468393074),(958,224306009833544),(959,124836680667673518697349151),(962,8043753311868605218931),(966,3481935),(967,3514703),(969,34457559077345613054541842),(974,27808651527870649867649038),(983,9187577556224219463794),(987,1121528813870252205),(988,2957607),(991,9187564043226247241842),(992,8855491084563197567006),(997,986406525491798130),(998,1139534964968824946),(1003,8855419042361449373723),(1006,36272091640008665385730100),(1008,132505983885488),(1009,34156139261156903793066016),(1010,6369256037378551627566080588136495),(1014,41875732783973988844894913459260096719),(1016,3416445),(1018,616566985831266862540575596744),(1021,3383659),(1023,1058473471284658290),(1048,1884275),(1054,38386042735230309766337391595998986354),(1072,126458199785502),(1081,12987070831177367224352),(1088,15436791990),(1114,69823472938063306794721394),(1123,126457662562382),(1127,75264487699076176057335889),(1128,15436791923),(1130,131956832125040),(1131,11142342353119804121105),(1143,124259109585010),(1158,9187564043226247192749),(1159,14832836817),(1160,113813011112078),(1163,3383583),(1164,2629919),(1166,34155069282443883503108113),(1167,10551947470165694996502),(1169,6420237140058287759494),(1170,1058459725644046478),(1173,75264524660127114651353202),(1175,3383599),(1177,8486484160886587252763),(1179,29319845736439718850330655),(1180,8855148803293056737310),(1181,2629935),(1187,34156139369243293977493518),(1189,15200626059232449781792),(1191,7822351843439678726283),(1192,9187564045425673248975),(1193,37783101309046414865981457),(1194,11806425149669892284448),(1195,1062978720179503218),(1199,10551947470165694996494),(1202,16644751542),(1203,16644882614),(1206,9335174018015335997554),(1212,14508844018487257410519054),(1214,139104596893867),(1216,1139543212648366288),(1217,1040449725315334286),(1221,19647258394216945615552526),(1225,3514721),(1226,9187564045424532250829),(1233,626472924402985975673557475504),(1234,3383643),(1235,2892123),(1236,2842939),(1237,3416379),(1239,707150362641645626),(1240,8486475169637500330190),(1242,28110809168797856445071400),(1245,1040449725382910154),(1246,986406530055225478),(1247,139103322218696),(1249,9003029041347177382002),(1250,19647110820272602746191886),(1251,972895729294139506),(1252,1121515066753458290),(1258,117660630564928),(1259,117659959279646),(1262,139103053766856),(1269,1139547609419415666),(1270,136352328237113),(1273,986407080079843475),(1274,124259378307186),(1275,136352328237120),(1278,1139547610090455154),(1280,19647258394225192422604814),(1281,3383631),(1283,3416411),(1285,1139547610493419634),(1287,24181431293125797785845777),(1290,62871780463815627174445190),(1292,990912325082046578),(1293,1878069771875614780),(1295,8486340029205837258813),(1296,19647110820264355939139598),(1298,136354878177310),(1300,76473745564587181741637746),(1302,3481969),(1303,623997044287575771271648575603),(1309,71032915275520298536501362),(1317,75264635318065312367788238),(1322,68312278770055771986509938),(1324,132506252378321),(1328,11142315338119445266446),(1329,19647258394225192691040270),(1330,9187564032779678744752),(1336,132505379938511),(1338,8634044614227690414194),(1343,1139531116342493384),(1344,139100906021032),(1350,3416427),(1352,1099002568590942322),(1356,9187564032779745624237),(1358,1058466323049865370),(1359,12987016787981637378080),(1361,1080943079768596527),(1364,1139534962686836850),(1369,1013428127551529110),(1370,1139547610493157490),(1373,968390482010407111),(1382,123709622509772),(1387,136904298930380),(1390,747788327911460538984306098190),(1392,123709890977992),(1394,136903694032953),(1395,4564076983260720467581598351704078),(1396,9187577558973267247304),(1403,1121520013012082833),(1404,123709823721632),(1409,29319845722916825407553568),(1411,986407080079573106),(1414,1753143),(1415,1058466322915647686),(1416,1837521980254511180),(1417,1139547609419292786),(1419,1058472920589369458),(1420,118209782145162),(1423,120410617782426),(1425,27808651491856696322809878),(1426,1139534963089514610),(1429,1121520016703504534),(1431,9335174018562608398450),(1432,1139547609687883890),(1434,9298244509318241820880),(1435,37781108803955435071840278),(1436,13356005721448725102666),(1438,1121528813870252208),(1439,9335174030111171772494),(1442,29319698112917294823981070),(1443,70730683825120790760251596),(1448,1040449725517127830),(1449,12765709902292852490266),(1451,114363102093451),(1455,1139539913509298381),(1457,13577312604388663763017),(1459,1121520564311597170),(1461,1085494518957400233),(1464,8670987639222433071242),(1466,1058470171138973835),(1467,8338910223695174844530),(1470,1058459725509836934),(1471,9335174026812368273522),(1473,8634058125577939419334),(1478,75264635363109005894017224),(1479,1121520017039089872),(1480,9335137998014544224463),(1481,1884353),(1482,136901614297260),(1483,1121523315976634537),(1485,1121523315976364201),(1488,2031671),(1491,1040445877024596103),(1492,15975173127648921772049),(1493,1121530463808970968),(1495,8302016736099458162803),(1497,94904624852840169098043423),(1498,8671005660219488985293),(1499,75264487744117670493724786),(1500,1017931725567844466),(1506,1139528917520367730),(1508,1058466322848489614),(1509,6774948801943641015287354764525582),(1511,309520072249192106574746091552),(1513,111225787599529898595065903),(1514,990912328974811250),(1518,9335174026808475754610),(1522,1139544861982859464),(1523,98416425255046),(1526,623997044287575774020696080499),(1527,1121528814205984976),(1528,76473745587107379573063794),(1529,2031798),(1530,9298244509318241714380),(1531,1139547610090717298),(1532,76473745654662473360932978),(1534,309519165813032273038830600224),(1535,104576695564619044209549341),(1540,1121515067424546930),(1543,4206317070394803175430),(1545,123708816728209),(1546,1581102),(1547,569510452340436130371662635030),(1552,9187564043223428407410),(1556,38884462676249622268006569637300264992),(1559,136904298438801),(1560,9187564044872695849074),(1562,4612208486017445355549),(1563,9187564043226246914162),(1564,12322933991431280402446),(1567,1139544860908806301),(1570,9335174029561080242357),(1571,9335038907277064642675),(1572,8855148803294063091727),(1575,76473745650166570851860680),(1578,1022604971449958754996294475818),(1579,712762),(1586,118211594018951),(1587,105563720646689),(1588,8523364149785433104498),(1590,113813212414094),(1594,136354476007629),(1595,1139547609687761010),(1598,10552240204141474078734),(1599,9335174026810422042738),(1603,9335174016363585175666),(1604,132506990485703),(1605,1139543211977072800),(1614,2535585955985303143781221217329166),(1616,9187537018878160076914),(1619,9335106467318923386994),(1624,127008761258150),(1635,120960977158219),(1640,9298023808194401697969),(1644,1139544862318362829),(1648,1121528812594897041),(1649,136903762043084),(1650,1121523315976560841),(1651,1040450275608289415),(1652,8560329705974532849870),(1656,1085495068377948360),(1660,11806479192865622065184),(1662,1139547610493149365),(1671,1139543210769096880),(1674,1121520016703463627),(1675,34156139369243294849949728),(1676,7674777888649368551563),(1678,309514329630174497402702397472),(1682,5050916748228279694518374927654944),(1684,1139539913509134509),(1685,130306826453197),(1686,12987503185538090393632),(1687,1008925627905630408),(1688,123159866687693),(1700,8634058125027780444298),(1701,1044962122311327951),(1705,9335174029561080512725),(1708,113809252556943),(1709,8523373161384681005198),(1711,8486488680436113793171),(1718,114363102224523),(1732,9298244509318241714379),(1733,9187564043225576104141),(1734,1058460275534569670),(1735,76171514199766512648708300),(1741,8634058129426230091926),(1743,708163969013839053447290413078),(1746,34155991763778153507848224),(1756,1067469673812541582),(1757,1121530463137489065),(1765,9335137988668561154249),(1767,4169432591649756012561),(1772,8855365002463449587776),(1776,76473745654662473696542925),(1780,71032730763038616022532234),(1781,136353335009462),(1792,37781330205425513064038426),(1793,1824007878944710662),(1795,1013428677374443677),(1802,981904030141407378),(1818,1013430876934512797),(1823,1884374),(1832,19647258443765338347929626),(1836,1058470170803470504),(1838,623994324019996184319509495980),(1842,8523413684433464967302),(1847,37783138180027561815023688),(1850,1040455773166624934),(1854,8043708259925788049435),(1857,19647258394225192691089440),(1859,1044962121573064870),(1860,128107534688406),(1868,1121528813870399654),(1871,1040450824827379878),(1874,1035947225669755014),(1876,927828394320977935),(1879,1121528814205788361),(1881,86446239720617418101612558),(1883,8855274911783164182555),(1889,41875428490876228158385511650449162254),(1891,7600923336362504347663),(1897,995415378779332754),(1899,1085495068646342832),(1907,1139547610761625714),(1915,8855364983772758269967),(1925,1085491220020134100),(1929,12765628834750780792858),(1930,11585037196439035723823),(1933,9187460452737296728210),(1936,13355929156955920621615),(1938,1085497267669303441),(1950,8597218685024632193230),(1952,8892344068353730928655),(1957,1581110),(1964,8707921672960638042284),(1966,9187491979034602627275),(1984,8855148803289835233310),(1988,1302574),(1990,10551929462364255281166),(1996,8265123242997524987979),(1997,117659959279639),(1999,7600923335263932358715),(2000,8634004010904221769771),(2001,225322920576877649162462814222),(2003,24181431311148993462222862),(2012,11806425149670160719904),(2013,1621361843598065703),(2015,23878388113937700028153887),(2017,13577312604387052888081),(2018,2398328957001978265617),(2019,1080969473349263407),(2026,9298280541962477576307),(2028,1121528813870227632),(2030,106390084321065885076029457),(2035,1121530463808970936),(2036,1139539912234213546),(2037,1085496716705767594),(2044,34457669766817254902169618),(2050,1013430876934668495),(2053,1121528813467697312),(2061,17833574498879822037737478),(2066,9335174032310597722319),(2069,1823983689688825871),(2070,950361788171845811),(2084,8855491110951476633678),(2088,86441553765684210439553055),(2090,309514329630174494103362068497),(2092,14206428078128464511811598),(2098,1121528813870096557),(2100,9187577550176570228920),(2101,1121528812259319953),(2103,10551893420373096783894),(2105,9335110971468507898056),(2111,279807093454708262015361998880),(2114,9298140877039728304144),(2119,8043708243427744768027),(2123,1121528813870317752),(2130,264946673867810079443064709137),(2132,131956831314032),(2137,9298212975316300472413),(2158,747786513489713412628992614414),(2159,8855491099955487432747),(2163,128658296430698),(2164,136351925583930),(2166,126458468679770),(2167,5801348568476083368658189708288032),(2172,1884215),(2173,1884342),(2196,8117414155483744403483),(2199,708167595791243854139286085654),(2204,9298212957725321977899),(2206,1058470170803527819),(2222,1040455771018895529),(2223,117658348314654),(2243,76170370064718250629636177),(2255,981871590654828571),(2279,2031846),(2283,9262120979),(2300,1139534415280079048),(2317,1531950),(2318,70730683838633239379574991),(2346,12765561280206010277919),(2348,27808651527885493341773846),(2357,123158188507169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546962 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30d42a4865d0329 0x36e50787fc8147 0x2cdc1978211109d 0x21c56e8ec305e6) (w 0x13f425183811042 0xcf40c680db0776 0x2e3c23381730082 0x165c0d58e350b7e)) (q (w 0x1cb44d585170002 0x20ac02b87310ea2 0x60c03b83070d5e 0x230c08d884481b7) (w 0x63406d88bd1196 0x145c0008e350082 0x1cb43f88a071356 0xc1c357882b00ae))) (q (q (w 0x2ffc42040db80ee 0x226444a889f114a 0x38d43968a0701b6 0x145c00080570082) (w 0x63403b86af1056 0x1061bf8823060e 0x15e258876707b5 0x10403b837f02aa)) (q (w 0x1061bf88230d52 0x83c2c589b50b11 0x12d415f8f990802 0x115422983bb09fa) (w 0x2ecc0d284d280ef 0xbcc0e28077065e 0x20cc1088a610556 0x1d443c687a71796)))) (q (q (q (w 0x245c4d58a8d0fe2 0x41bc043872d0e62 0x1041bf83811042 0x399203bcc090306) (w 0x168452a838109f6 0xdfc03b8047003a 0xaac1a6901a80ef 0x7145e5832f1e2a)) (q (w 0x26ac3c682f30392 0x844396873120b2 0x30540c1906f010e 0x16f206dc0411066) (w 0x11c2d0835909f2 0x1de1bf807701b6 0xb4430489572091 0xffc3f887a70b0e))) (q (q (w 0x11cc23b872d122e 0x247c21985451646 0x22f445f88cb118a 0x60c359804100ee) (w 0x2cc463b875480ef 0x9d40f840db8ce6 0x29843a987330f1e 0xeec60a8173010e)) (q (w 0x37e41980f30a06 0x151478989a7153d 0x20bc41d8835024a 0x20cc06f8507105a) (w 0x1dc05782f71052 0x406d80410306 0x3d2c5d08b0d104a 0x42a03bcf4b0d52))))) (q (q (q (q (w 0x43a40c189650962 0xe0441080870bea 0x1dc354804106fe 0x38e0eb81c081bf) (w 0x20d206fc0df1051 0xeec01d882f023a 0x1ac09e85051a56 0x3f441584b10092)) (q (w 0x21c02080f3015e 0x37c03b83811042 0x140479040e78d52 0x2982076c89b11e6) (w 0x57c41290df0b22 0x20cc08a803b01da 0x16742d08b1f1a56 0x384024806b027a))) (q (q (w 0x26ac54687510962 0x1abc39687311056 0x10404380e702f6 0x1dc1c0882106fe) (w 0x3d2c41486a901be 0x20b44af88248077 0x3f4415898300e2 0x144c016404181e6)) (q (w 0x1c426f402d80b2 0x13642c38d5b0f62 0x3c06580390a7e 0x2d4407980590a0e) (w 0x1abc7a540398962 0x2d44632823c80ef 0x1ac05584b1005a 0x5cc1bf80771056)))) (q (q (q (w 0x1ae03383070076 0x9ba03bcb0d1e95 0x2d143ce840708ee 0x1cb409284a3140e) (w 0x20b45a88833106a 0xc1c07980af0082 0x164283806b1e96 0x2ac63680711b16)) (q (w 0xec03b83cd00ce 0x11dc7378b388083 0x1e4a065c8e311ce 0x128c23b8c6523ae) (w 0x21cc2a08231120e 0xffc02788330196 0x14fc4dd8d8d01b6 0x1e9c2c5858708ce))) (q (q (w 0x5ec3968917151a 0x1ac18385a90082 0x10b402c850709ca 0x2ac63680711b16) (w 0xec03b83cd00ce 0x1dc02c8517105e 0xee412803b00ce 0xbba020c00f0935)) (q (w 0x2d12027c01517ce 0x6c03b406786aa 0x6c586403b8076 0x166457c849e80d7) (w 0x207c01d8b9280ef 0x22947ee88a08077 0x2f52065c899100e 0x36e10e840f087e)))))) (q (q (q (q (q (w 0x36430e8c89161d 0xe0c01d40d99722 0x1e42d6825e8077 0xb206fcdcf0506) (w 0x40b45fb40e1821e 0x3d740a240e793fa 0x177c59a40ed801e 0x121c09887f50b2a)) (q (w 0x3e04754873881df 0x95c05040f99042 0x3ee12b89228143 0x8aa07ec257044d) (w 0x95c150410984ae 0x43612b83908217 0x208208dc2731041 0x95c50a40998132))) (q (q (w 0x47e12b81e0823b 0x24aa091c2191041 0x95c5b8412784ae 0x4ce12b8e64825f) (w 0x1ce209ec2571eb1 0x95c176414584ae 0x53e5ba8820829b 0x13820afc2571a31)) (q (w 0x95c41e416584ae 0x5f612b8de882e3 0x7da0c0c6811041 0x914410418984ae) (w 0x27604e88208317 0x74a0c9c2570525 0x95c0d3419584ae 0x160028820832f)))) (q (q (q (w 0x109207cc25701f1 0x696097813307aa 0x207a051c1130145 0x209a089c03b0022) (w 0x182437541a78076 0x17601d805c8353 0x6ae5da843f070d 0x43c6718d530771)) (q (w 0x319c6098398835f 0x319a0d9c43d15ae 0x6d60c3839915ee 0x49aa0dec03b0049) (w 0x2bdc1cc41c58076 0x11345af8b3e8393 0x1da43f783a2839b 0x74e3b1875d1326))) (q (q (w 0x67e2e08071033d 0x207a05cc0b9002d 0x4040b841d79f12 0x762d0801d008e) (w 0x2e5a080c07101c1 0x180a0b8c5dd19d2 0x151469240fd81fa 0x77601d82a483b7)) (q (w 0xea40a381230771 0x53c005804f008e 0x339402d81d10302 0x62458640478b42) (w 0xbac5d08b7f008e 0x226a027d0f90d52 0x48e01d8893003e 0x10cc455818b13a9))))) (q (q (q (q (w 0x51e45688b91bb2 0x43e4354818b1619 0xec0a3802f05d6 0x2bc1758ba116fe) (w 0x1aa440f804f0246 0xae445f402fa1f2 0xbc0d3801f11da 0x43e401d881f009e)) (q (w 0x7600e8b0c805f 0xbc00e8f89005d 0x7617590f90d52 0x328420a8a3b03b1) (w 0x29c02b805b02e2 0x2dfc01d801d031a 0xbac87c8ba10b42 0x5f41dc401d8d52))) (q (q (w 0x4f2017c0090752 0x6fc1db804f8c72 0x5745bb82bf0976 0x16c6728047005e) (w 0x72023c5a116fe 0x1da02dcf89038a 0xe6420a855b15ee 0x16c0c68f891942)) (q (w 0x61c2d0803b03a2 0x1aa400e801b008e 0x16e17590f91742 0x1de210813f0185) (w 0x176c0c981bb009d 0x1dc09784150772 0x13e2d08b7f014e 0xafc1db81bf1cb9)))) (q (q (q (w 0x16840ae8b770976 0x1c00481a480ef 0x432003c5a100ee 0x11c02d8007009e) (w 0x2dfc01d801d0036 0x1aa417590f91742 0xee41f58148800f 0x1ffc0148677162e)) (q (w 0x1c2ea85b90f5e 0x43e45d086a90b42 0xed4151400785d6 0x6c55d84fc8037) (w 0x103c53f401b99c6 0x18d200dc01b0766 0xbac4fe80e705ae 0x1a7a00ec6a9000e))) (q (q (w 0x1dbc30489931a5a 0x41fa014cfb90e16 0x2cc4773853f0c12 0x22d2014c0290682) (w 0x11e0558059076e 0x1e423885ed08a5 0x672027c0a51f86 0x46c0058e87096a)) (q (w 0x16404e8c6d0132 0x12401f80ab079a 0x69c357882b0596 0x168c35486730076) (w 0x75c5d08007003a 0xfe01d8f8924d6 0xbac01d81730219 0x11c5864049807e))))))) (q (q (q (q (q (q (w 0x1aa4175803b021a 0xfc5d0801d0b46 0xa442f4047800e 0xa642e886510d6) (w 0x20ac1f0845b0001 0x11c01486af0046 0x1aa4412803b0092 0xfc5d0801d0b46)) (q (w 0x20ec00ec06b000e 0x203c1ff82c28047 0x119c23c91871376 0x14283807100ce) (w 0xf3402c80db18da 0x1c01d801f0156 0x43e40d3801d0d52 0x2e8417586af1056))) (q (q (w 0x3e2440f88251f12 0x20ca002c82f106a 0x209414080230b5e 0x20d40038005034e) (w 0x1abc156400580ba 0x229c7638ae6800f 0x22c442e88ab04fe 0x13c40d401d8076)) (q (w 0x1c00240239206 0x140c18824800b 0x131453887ec800b 0x860028020800f) (w 0x6a014c0051045 0x3c159401b937a 0x11e0158cf8807f 0x12605583b30059)))) (q (q (q (w 0x13e08184b31655 0x145c08785ff23f1 0x338c25583b880b7 0x12bc1b5405d813e) (w 0xa41c6811280cf 0x1de01d814280d7 0x22ba03cc38d0051 0x234204cc03b0d4a)) (q (w 0x5340358b5f035e 0x11a04ec0210b4a 0xa0446f88fd0a8a 0x16940a690a90d4a) (w 0x1a9443340478042 0x11c35288e8814b 0x209404c809d014a 0x15dc5ee8c86808f))) (q (q (w 0x65204ec09b19c6 0x10fc31181591ada 0xb2c04e8fe90822 0x1aac41582130136) (w 0x22740358021188a 0x210428382cc814f 0xce400589af13e6 0x1ac01a8525001e)) (q (w 0x482057c03b1126 0x81427f80c38b8e 0xee423386770952 0x1ac671891108c2) (w 0x7cc3d880ca81cf 0x228414080710116 0x32e010803b1126 0x119c23f800d100d))))) (q (q (q (q (w 0x107c065846101ce 0xec44988a10502 0x229444c85450042 0x18240dd80fc801b) (w 0x65c2088459023e 0x141c67186790d92 0xaec4e381030cde 0x340058bb9096a)) (q (w 0x1aac41580af1132 0x226c14080a7114a 0x224c450889d10b6 0x1ac01480350076) (w 0x28a2006c0470042 0x5c63f81ab172a 0x1ac01a841b0426 0x15cc4be8374814f))) (q (q (w 0xb2c04e8fe902b2 0x1ac339803b0136 0x117423387e2813b 0x3a941a086090bee) (w 0xf84598869f018a 0xa0447489370a7e 0x235443090ed0d56 0x69c053809d1056)) (q (w 0x1ac0148035188a 0x27600680470042 0x180c105821b104d 0x4dc273857f1a56) (w 0x12dc0338a9d022a 0x5c41a800b0576 0x8401d800f0836 0x2ca033c06b006a)))) (q (q (q (w 0x30c053cce306ca 0x128433b84a917fa 0x244423083b908ce 0x84140806b19c6) (w 0x180c0d4880e815f 0x28b4057804d0116 0x107c4738cf90eda 0x20ea026c0210502)) (q (w 0x2c033804d0152 0x1ac01a8ce3138e 0x31a026c0210502 0x23cc1a480af0116) (w 0x107c01d804d09a6 0x38fc67189c70016 0x340338021034e 0x2740358029006a))) (q (q (w 0x29c624404d808e 0x67c2e080f300e2 0x134476890711c6 0x840d38e3f00d6) (w 0x34014804700ce 0x3564057404d813a 0x21ac432836310de 0x271c005841f009a)) (q (w 0x1ac01a803b19c6 0x11c03381a71c7e 0x13604e800d0052 0x36e440d81e70c05) (w 0x22e20883b7124a 0x182412f85ad0c81 0x1f6c39886030ea2 0x3e8c0f9895f0416)))))) (q (q (q (q (q (w 0x23f4473808b00e2 0x22e140841110de 0x203c301820b11ad 0x10441db89251b72) (w 0x180c3048d16814f 0x298c500820b0b5a 0x22446f80a700e2 0x24bc3b583490822)) (q (w 0x2261408cf90ed2 0x249428389c71ab1 0x22443183631a3a 0xa0471f80290076) (w 0x2492044c0210116 0x134c4af80c700e2 0x245c044886511ba 0x22c1a48cf90ed2))) (q (q (w 0x840d3803b0502 0x3404e802900ce 0x3122044c04d008e 0x238c2e08071124a) (w 0x22443588ed120e 0x27403381a7009a 0xa40108047001a 0x2f2403780a0801b)) (q (w 0x3c20d801713ba 0x3fa411080fa808f 0x11c05580e10822 0x1ac01480350e42) (w 0x1c82023c00d0042 0xd420d801709ee 0x5e006806b0052 0x104406582210141)))) (q (q (q (w 0x1a9c41580ab01c2 0xd4010885b1136 0x11c006806b0052 0x5b4273404d802e) (w 0x1854079898b0682 0x2840d880090096 0x363411084f70886 0xf3403880ab0822)) (q (w 0xa04353882b01c2 0xa401a80210076 0x5c023800d00d6 0x404415404b834e) (w 0x238c1a485b7193a 0x1ac02588ed120e 0x69c00b8047001a 0xca468e404b809a))) (q (q (w 0x218c437828122be 0x134025886b10ca 0x840238017034e 0x2df472c4017801a) (w 0x2e6c6728b67005e 0x8400680170b42 0x360358029006a 0x3400bc05b11a1)) (q (w 0x842d2814d00d6 0x20246178842805f 0x15b42448812808f 0x24cc5f68349171e) (w 0x1a9428b8baf11fa 0x26411d806b11a2 0x842d2814d005e 0x11a017c0a5001a))))) (q (q (q (q (w 0x1114318404780ea 0x40140a5800b025a 0x145c5db89c706f6 0x3401480351c7e) (w 0x2e2017c02f00d6 0x1ac01480350836 0x1360f587208097 0x634006802f00d6)) (q (w 0x36006802f0096 0x340ee803b24d6 0x6c468400d80d6 0x1ac006800f006a) (w 0xd401f401b8052 0xfe4fa8d52805f 0x168c035802f0051 0x12e418800d005f))) (q (q (w 0x1d8c4a78993011d 0x1f94283817f0222 0xfc00a82a9026a 0x168c0108bf713fa) (w 0x344188a750016 0xec0358029006a 0x40ac13e81b880cf 0x1be0e38a6104b6)) (q (w 0x33c92a89a90fc9 0xec455889301a2 0x35c4d587e48113 0x2240bb92590e5a) (w 0xec455827f1126 0x2d8c20184c28113 0x1f442948b530b0e 0x1d4c4978a071326)))) (q (q (q (w 0xd2c044806f0e9e 0x182c2a2839b069a 0x2c01b80671172 0x22ac355882b14ea) (w 0x22c403b88ad04fe 0xec44988b3115e 0x12c010806b006a 0x19e014800d1062)) (q (w 0x4440a8894f0451 0x5409a850702fe 0xec3398bf7007e 0x2c45085a30042) (w 0x2274355882b14ea 0x161a037c06b006a 0x264c3f8808b85a2 0x1f643e9847708e6))) (q (q (w 0x14a2047c641040a 0x245c4d2816b01a2 0x2760408e032056 0x1e9c3f784350115) (w 0x24bc04e82608117 0x17342e581b90116 0xd4c1a8808f0b5a 0x229430585450322)) (q (w 0x226c44c828100de 0xec44f88a1113a 0x1be010806b0d66 0x23ac40a847902a1) (w 0x22e03580210076 0x117c40780711f45 0xec0a8846708f2 0x22c108806b0042)))))))) (q (q (q (q (q (q (q (w 0x4294409408b8042 0x30a404588df11ea 0x141c0bf8111129e 0x5415d800b026a) (w 0x2fdc4fe803f17e2 0x168c03580350ce6 0x34418804b00de 0x8403382810052)) (q (w 0x11cc4d2840a8117 0x4943b48bcf08ee 0x33e41a484cb006e 0x240c00590b311c2) (w 0x1d6441d403791d6 0xdc10884d70042 0x22c71f8a75006f 0xd4010844d0502))) (q (q (w 0x12c033806f00d6 0x12e014800d1062 0x4d40bf8111129d 0xd45fb803f002a) (w 0x12e025883480cf 0x19c283893902a1 0x2c0078bf1026a 0x27f401f80150576)) (q (w 0xa04437867317ee 0x219443388690eb2 0x12c42d885d10d6 0xd401d85a31062) (w 0x84006806b0052 0x14fc034816e807f 0x3742c383410142 0x134c22380ab0012)))) (q (q (q (w 0x18545a887d71d66 0x5ec08a80f30082 0x1ccc4c9876902f2 0x1c41308753125e) (w 0x39d401685070386 0x1a9c672882b00b2 0x8403580350b4e 0xa4006803f034e)) (q (w 0x16d428f8a0a805b 0x27f46a483b918da 0x12e35681048083 0x19e70a8ed307c1) (w 0x2c15d84b706d9 0x2f2034c035001e 0x164024815f0a0e 0x12c49b406f879a))) (q (q (w 0x494037882b00ce 0xd447588e10016 0x19cc6dd8021001a 0xa40168069007e) (w 0xd04531404b80d6 0x124055807102b2 0x243c2da845c80df 0x27ac55a8a290872)) (q (w 0xdb40e082f918ee 0x1bc0338bf70d5a 0x69c140804b0422 0x19cc6dd88250042) (w 0xa40168069007e 0x2464046404b80d6 0x104187807112aa 0xdb400a84af0ace))))) (q (q (q (q (w 0x12c0048c690576 0x1ac014802100d2 0xb40d3803f001a 0x2864427404b904a) (w 0x1fc4370853f0aa6 0x240c1a48cf90ed6 0x72c531408b91d6 0x206c3ac8810811f)) (q (w 0x23c038807507d2 0x19e433b808b0422 0x2c15d84b70cde 0xa040358035001e) (w 0x1d64302408b8042 0xd42268036811f 0x22c010828100d6 0x69c01688250096))) (q (q (w 0xde014800d007e 0x1df204ec4db11d5 0x150c2a08b1101fe 0xd1449b87070372) (w 0x20403d902b0686 0x38044bc8e5111ce 0x27410884d7011e 0xdc0648c691056)) (q (w 0xa04412804b0116 0xfc010800d0052 0xb641a802d034e 0x119c304921d0ded) (w 0x3a0c6d289470682 0x171c28386c500e2 0x16402481750386 0x169c8af8e751a96)))) (q (q (q (w 0x243c1b940378502 0x27ac55a8c770b6a 0xdb435682f90382 0x19cc6dd806917ee) (w 0x255449d81448097 0x159c020830f00e2 0x19c00482bb095e 0x1bc034804b002a)) (q (w 0xa04108886f006e 0x21ac43288690eb2 0xfc016885b10ba 0x34014806b0076) (w 0x30bc42740098042 0x34035802121de 0x6c00b402d8012 0x1ac026800900d6))) (q (q (w 0x13c46840178012 0xa401a800f0016 0x23f200dc00900d6 0x245c3b486a519f2) (w 0x2cac079912e806f 0x2ba45c784d50912 0x145c5d78bed145e 0xdc468806b0042)) (q (w 0x8ec00d80990502 0x20d400b80090042 0x5e004806b009a 0x270c00a8ab31719) (w 0x19cc39285a317ee 0x31dc5ca85668037 0x61400a806701d2 0x329c00d81eb0096)))))) (q (q (q (q (q (w 0x5c017403780d2 0x139c1cd402f801a 0x2edc802853f00fa 0x9fc3058e3f0a2e) (w 0x22cc45880771172 0xdc010803b1126 0xa40068009002e 0x44e201fc02f00d6)) (q (w 0x3ee4728876b1436 0x19e427385bf0322 0x4014574853f00fa 0xec28b8bb706f6) (w 0x38fc010828100d6 0x340048017006e 0xfc017806b0052 0x1fbc33c83268083))) (q (q (w 0x1d74574853f10a2 0xcb41bd9005045a 0xd2428b8bb7102e 0x238c48388d5214a) (w 0x228486f88ff0fae 0x84017803f0082 0x340048017006e 0x4012017c06b0052)) (q (w 0x286433780ed0cee 0x1ac01482bb096e 0xd40078ae10016 0xfe03580190052) (w 0x1ac0f58c571055 0x11a020c009005e 0x22e445582c702ae 0x84002803b1162)))) (q (q (q (w 0x16a4014800d006e 0xfc03581eb1056 0x1040048017005e 0x139c617881a808f) (w 0x44e44818e51214a 0x8401d860511ce 0x55c016404d80d6 0x20ac006803b11c2)) (q (w 0xbc01f806b03d6 0x1f72016c009002e 0x10bc16283e3099a 0xabc68b85f30dbe) (w 0x182c01e8f1517a6 0x1fc4516802d0422 0x1db448b875d0ff6 0xd2467c87690ed6))) (q (q (w 0xdc3598005009a 0x16a40358029001a 0x2400b802f007e 0x8402382810082) (w 0x2a8c6178850805b 0x238c4838e0102ae 0x11c01690df0fae 0x7ac415803f0082)) (q (w 0xec00b8037005e 0x84006802900d6 0x7ac8af40178012 0x5c004806b014a) (w 0x73c3dc8fba805b 0x7b41f180130b5a 0x345c3f18a631d06 0xdc43787c10692))))) (q (q (q (q (w 0x21a41408211005a 0x5c42d885d10d6 0x1acc002803b0012 0x84006802900d6) (w 0x1ac0ee81c50013 0x73401940098012 0x3603585a50012 0xac0e9825919f1)) (q (w 0x23a446f8545193a 0x2641a486a51266 0x840a6823b001a 0x3782006c5a500d6) (w 0x23440b1847d0ac2 0x1ac004803b0252 0x1c42304013889a 0x287c15882e8802f))) (q (q (w 0x1b1400581c10682 0x17c6708e510d96 0x204c13b864f20d6 0x4294687847d0c52) (w 0x237c10881630a26 0x439c4688933115e 0x4a441280130d4a 0xa401a844d0076)) (q (w 0x3403580090042 0x154095831e8027 0x11f4207846100e2 0x23a4457800b00ba) (w 0x1a94468889d11fa 0xa401a803b001e 0xae009800900d6 0xd242a281d30659)))) (q (q (q (w 0x24cc47488df0422 0x1a94873889d11fa 0x34009802b0132 0x2ea006c06b0042) (w 0x169c74c85bd05fe 0x2b42ea80d9188e 0x11344ca8b3e8027 0x419481286f68057)) (q (w 0x2e6c0e0862b0f6e 0x372c678802b0b4e 0x11340948cfd0026 0x1c82009c0ad0baa) (w 0x1ac004800d015a 0x11340608b3e801b 0xdca015c06b0012 0x27d40bf8bf914e2))) (q (q (w 0x372c01585a317ee 0x113401d812900d2 0x240358029006a 0xb3c1268eae8057) (w 0xb2c671812d14ca 0x3040148e3f005b 0xbe006800900d6 0x1ac004802d0051)) (q (w 0x168c0728006805b 0x12a417e84fe800f 0x338c33b86d106de 0x1c8c2bc40339b1e) (w 0xb3c54c806519a2 0x1143d888730a0e 0x2d5c40384611752 0xedc23e805f0826))))))) (q (q (q (q (q (q (w 0x38fc53a800b0066 0x224c44d88a51132 0x1c61880350076 0xbc00680210056) (w 0xde014800900d6 0x240c852805f1035 0xf645c88e70016 0x41540b48ff90f39)) (q (w 0x17c044880900ea 0x9fc455800b0a8a 0xf421684e5115a 0x38fc53a803308fa) (w 0xac0178007006e 0xa401a8009001a 0xfe01d802100d6 0x203c13b807514c5))) (q (q (w 0x704108805f1532 0x11f41db88e10016 0x2c02f82b68083 0x9dc1048460808b) (w 0x84405a8e0100e2 0x11e1a4847d008a 0x17c0dd83770e45 0x16fc005804100c6)) (q (w 0xd240238115024a 0xcc23e803d007e 0x30c401b8e3f14ea 0xec015802f000e) (w 0x840358029006a 0x49a003c00d0012 0x34ac5f7402f819a 0x19bc33b8d8f14e2)))) (q (q (q (w 0x2c06a82bb096e 0x34ba01bc035001e 0x1134094804b1b96 0x226201ec037015a) (w 0xfe44d88a5099e 0x42142458d8908c1 0xb1c49b90a500e2 0xec45c88f311ce)) (q (w 0xfc04e8021000a 0x22b411f88aa8083 0xa401b882c808f 0x1ac010800d005e) (w 0x298a025c0070012 0x11f413b8d89002e 0x31a00bc5d51fb2 0x12c24581db024a))) (q (q (w 0x11c1a4801717ea 0xfc04e82110082 0x20ac0178037007a 0x1c2d485d5015a) (w 0x84014803b001a 0x1e40f806b0012 0x4c43fa85e31fa9 0x42a006c487089a)) (q (w 0x457417180178162 0x2cf40098d890b4e 0x342ea890d12a2 0x472006c48705b2) (w 0x2b5c7528c6d0162 0x4a4645805b1346 0x2132017c487089a 0x145c04f80a31c0e))))) (q (q (q (q (w 0x1a9446888df11fa 0x121c01a802f0476 0xa40048007001a 0x3601d802100d6) (w 0x457417180172015 0x4c6c48b350b4e 0x17544868951167a 0x84014803b001a)) (q (w 0x24003848700d6 0xf6414b811c801b 0x7043108eaf0ca6 0x2b5c01683ad1392) (w 0x8401480350182 0x4e004848700d6 0x16fc02f84c9100d 0xdec703800b09ce))) (q (q (w 0x38fc28b8a750066 0xa401a803b1126 0x1ac00980ef090e 0x84006802b000e) (w 0x1d7c02240178012 0x139c2df82e304ee 0xdec7038d150fc2 0x145c53a8b8f0066)) (q (w 0x4c07780171c7e 0xa401a803b0056 0x1c243806b0042 0x65a009c00d0012) (w 0x7546dd80a10e86 0x402c0588b6b0636 0x2b5c21d8db90382 0x2cf43df8c2119e2)))) (q (q (q (w 0x243400c814917de 0x3400985d5015a 0x8401480350076 0x24003848700d6) (w 0x7740e28007903e 0x1e03c806b000e 0xa40d38003103d 0x20a2004c0070076)) (q (w 0x3e8444a400d800e 0x3e7c7284013800e 0xec44a908f0026 0x1e40044017800e) (w 0xe3c8348b2e8013 0x247411688128057 0xb60518349109a 0xbe5db80010485))) (q (q (w 0x4601d80111449 0x14fc39684e71435 0x19e45c781790276 0x26c408b88b91632) (w 0x14c58381191496 0x20ac28b84b11abe 0x229c76388af0d56 0x1c01d889310ba)) (q (w 0x11c404840338022 0x216c44a889d100e 0xd601080071142 0x4400380531c7d) (w 0x12c44d88b8e806f 0x13c4293403d8a2e 0xd2467c8c170ed2 0xdc47e403f8d56)))))) (q (q (q (q (q (w 0x23044098471007e 0xf441588d50d56 0x30bc7e38ea9006a 0xcc008803b0ab6) (w 0x1c01080291062 0x24646cf40378012 0x2c1c27380f31f72 0x1c01d851700a6)) (q (w 0x241a01ec0111c7e 0x19ec029872d031e 0x196442888d51d6e 0x24003803b1dee) (w 0xdc00888310042 0x20c4019803d104a 0xdc00480210052 0x15ac42e4033903e))) (q (q (w 0xde003803b1126 0x1d4401780df1011 0x1a9435587311056 0x22cc45388af006e) (w 0x8400380090076 0xf5a01bc0110066 0x1b543c28f3d07de 0x9c447e830f1aa6)) (q (w 0xa0428b802d010e 0x231c44e88df1266 0x1c35290a911a2 0x20aa016c0090042) (w 0x227401a86ab005e 0x440198009000e 0xbc71f4035806e 0xdc0168009000e)))) (q (q (q (w 0x3da01ec0330022 0x23f201fc0071cfa 0x41c499881301ea 0x446783e1007e) (w 0xb401a80090a2e 0x3f1c0198011006e 0x8401e8ea90076 0xd24039403f800e)) (q (w 0xf8446288f7120e 0x145c00088cf007e 0xb401a80070012 0x3f1c0198011006e) (w 0x38fc01d8021007a 0x233c7548106805b 0x1a941408001005e 0x219c42f886b10c2))) (q (q (w 0xcc0088037005a 0xe3401080070012 0x414447040118052 0x1da4108891710d2) (w 0xb61408fb91ca2 0x1f444aa8ae50c89 0x1a9c04b402f8ed2 0x1d2a019c0090076)) (q (w 0x1fec40f877f0026 0x167c1408467005e 0x43a3801d171e 0x1cdc358828f031a) (w 0x14272851700ae 0x1acc00885a9000e 0xcc004802100d6 0x4e041818c8003))))) (q (q (q (q (w 0x207c00ec08718f9 0x1da448b8829104a 0xa3c27381a71f72 0x8401980070076) (w 0xd6004801100d6 0xec1a08b3109cd 0x31540698c0e806f 0x2141088f151ca2)) (q (w 0x740a2886900fe 0x24bc3ae8829104a 0xa047dc8769122e 0x14745708037034e) (w 0x16a40038c2f006a 0x1ac01080290026 0x7601980090022 0x3e9c08a873b198d))) (q (q (w 0x22c4238860f12a6 0x2174453880900ee 0x149400485811126 0x1c754803b1f8e) (w 0x3e424b90dc807b 0xbc48b892f1406 0xec7e380011056 0x7401e80071d52)) (q (w 0x1ac01480330026 0xbe01080090022 0x166c2ca855b0359 0x2401d802f08ce) (w 0x1e4461c402f803a 0xfe7c687fd03e6 0x33e41a08b310045 0x1d443c68769088e)))) (q (q (q (w 0xfc3988917145a 0x1c754800d104a 0x1474570881f0047 0x747e3803d005e) (w 0x4c000882b0076 0x1ac01080290066 0x22c200ec0090022 0x217476388ab058e)) (q (w 0x1c002803b1126 0x139c4df8036805f 0x467c01640378076 0x147400b8037104a) (w 0xbc1408c2f006a 0x1ac0148013003a 0x442d480330012 0x108c04640178042))) (q (q (w 0x1c7548281104a 0xb4036885e805b 0xa04002828f049e 0xa4009801d005e) (w 0x16a4019800900d6 0x8400b8ea90022 0xc744344035800e 0x216c42f88631002)) (q (w 0x12f201bc0071d52 0x34011802d137e 0x3aa401a851d006e 0x740178281002e) (w 0xcc000882b0026 0x2400380210052 0x20d403580110b52 0xec935800180f2))))))))) (q (q (q (q (q (q (w 0x1ac0c3803b0392 0xec63340098002 0x603c80090002 0x1c002803b0085) (w 0x207c71f81bd034e 0x7c00188848013 0x69c00380050076 0x17541d540038012)) (q (w 0x1848948a0e800b 0x6b400586fd0776 0xc5c0e084fd1012 0x119c24c84ab09c6) (w 0x425c5d583ad06ba 0x339c8058b8f1e16 0xa400280510a2e 0x1c45380010006))) (q (q (w 0x1a0c08980090076 0xd9c405400d8076 0x3cc1dd8fc502f6 0x3d041878b2b09fa) (w 0x425c1ae84670932 0x1c0288517171e 0xc01480050042 0x3400081130012)) (q (w 0x13e418640058e42 0x3f9c0fc82030cd2 0xa46108b950382 0x3b5c0a4851719d2) (w 0x143df8c3714b2 0x44c2ea80070006 0xe40f80010012 0x61c1cc819924d5)))) (q (q (q (w 0x401d81130006 0xe192800180f2 0x2002c2b50001 0x19c4000400786be) (w 0x3619f80008013 0x2008c3850001 0xe240004013a436 0x761be8000802f)) (q (w 0x200fc3310001 0x2c9400040218666 0xa60a080008047 0x2016ca810001) (w 0xb94000402fa27a 0xe0018c568067 0x201acd290001 0xaf4000403786b6))) (q (q (w 0xf661f80008077 0x20aa000c0bf0001 0x7fc0b240038006 0x172201fce751a96) (w 0x1c31a40418022 0xbe20f802e800f 0x319c01b85710125 0xaa01bc0410732)) (q (w 0xae4411402b8ce6 0x2882021c013106a 0x21c7df89c505ee 0x1040db82771046) (w 0x20a40218bf30026 0x43ec0aa882724d6 0x440aa8025103e 0x336456b83e0804b))))) (q (q (q (q (w 0x10e020867302b6 0x3c6a012c0170049 0x4d448784f51b1a 0x440c48015096a) (w 0x10404d82130026 0x7c0d1819a808b 0x104008804506da 0x4c0c48966808b)) (q (w 0x9402280410022 0x445bf8e3e808b 0x4ca023c0450082 0x41cc1e28cb101c6) (w 0x168455488ef006a 0x12e02080110026 0x240e083d102a5 0x12c011802f006a))) (q (q (w 0x2592011c0410b42 0xbe0228011008e 0x58c77380211fd5 0x3a22010c0410c3a) (w 0x179c4c080eb002a 0x7c5e240358c3a 0xd42418a7102c2 0x220401180410042)) (q (w 0x940088023005e 0x2ac00081588043 0x1f2c00540018082 0x2e0c0af84630052) (w 0x162c2c384670a7e 0x2554417876f1326 0x4c41a8c75104e 0x27b402c8507079a)))) (q (q (q (w 0x2e02080250022 0x5ec48b894b13ed 0x199c282881f01e6 0x26ec038843b0dda) (w 0x329c2bd8acd02ce 0xf3400089ed0016 0x94008803f00b2 0x10441a80210026)) (q (w 0x151c01e81a08003 0x163459840238a7e 0xa6c0118b030682 0x1464413828106ae) (w 0x5400d81350a0e 0x443398bf71522 0x1f3441a8013004a 0x10401080010b46))) (q (q (w 0x2fca000c001239e 0x940008011015a 0x25b427a8372802b 0x113409483cf17ee) (w 0x6e02087cd14e2 0x2540788c650011 0x6c05b800f0962 0x168c3e6803b14e2)) (q (w 0x940208001002a 0x1a4c62740018042 0x7ec5898e9f1a62 0x94008802b0642) (w 0x222a003c041000e 0x1abc4ea89d706f2 0x10ec1a08db900e2 0xa3c56b8be502b2)))))) (q (q (q (q (w 0x19cc00387250032 0x440008f9b1056 0x9401080130082 0x2204008800112ca) (w 0x32003c0010022 0xb45d380050066 0x2014835848b0642 0x4244138fc50d5e)) (q (w 0x4c415800f0492 0x3f9c18780250022 0xdb2002c0410ce6 0x33c42688b31003e) (w 0x207c0028dcb0a3e 0x8409480430baa 0x113400880011f36 0x259401280070082))) (q (q (w 0x444080110002 0x6cc01b40018022 0x21ca000c00124d6 0x20ec417882d04ca) (w 0x2ac06d81eb0026 0x141c02480710082 0x209c140881f00b2 0x40128013106a)) (q (w 0x2b40aa40018006 0x601280010022 0x6000801121f5 0x17d4018803911e1) (w 0xe020801112ca 0x2c140855d0af5 0x209c00089ed106a 0x4c02080110312)))) (q (q (q (w 0x7a47924005804a 0x118c21d8c7500e2 0x201424589bb168e 0x27b47e280051742) (w 0x4c0c48deb104e 0x104008896500b2 0x1601280010006 0x366c25481390a45)) (q (w 0xc00280f316a2 0x4c4b2818900b2 0x9402080110002 0x440008967103e) (w 0x49ac0da80268003 0x7400b80110002 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h59 h76 h95
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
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
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3897,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1007 82),Z1855,(R Z2749 u119 119)⟩,⟨⟨Z317,Z4039,Z317,Z317⟩,Z1191,Z2042,Z2978⟩,⟨⟨Z551,Z4160,Z551,Z551⟩,(R u95 Z1373 95),(R Z2220 u123 123),Z3323⟩,⟨(R u95 Z756 95),(R u127 (R u95 Z1588 95) 127),Z2435,Z3651⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3922 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1064,Z1898,Z2783⟩,⟨⟨Z347,Z4061,Z347,Z347⟩,Z1229,Z2063,(R u63 (R u59 Z3024 59) 63)⟩,⟨Z632,(R Z1441 u76 76),(R Z2273 u76 76),Z3427⟩,⟨Z812,(R (R Z1631 u31 31) u64 64),Z2525,Z3739⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3945,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1103 82),(R u98 Z1943 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z402,Z4108,Z402,Z402⟩,(R Z1286 u81 81),(R Z2116 u97 97),Z3091⟩,⟨Z663,Z1500,Z2330,Z3498⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1770 u33 33),(R Z2644 u123 123),Z3801⟩⟩,⟨⟨⟨Z281,Z3970,Z281,Z281⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2008 u111 111) u119 119),(R u59 Z2927 59)⟩,⟨⟨(R u65 Z446 65),Z4128,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1329 82),(R u98 Z2161 98),(R (R Z3200 u61 61) u64 64)⟩,⟨Z712,Z1534,Z2363,Z3594⟩,⟨(R Z966 u81 81),(R u34 Z1810 34),Z2691,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3903,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1012 82),(R Z1874 u33 33),Z2753⟩,⟨⟨Z328,Z4045,Z328,Z328⟩,Z1202,Z2046,Z2995⟩,⟨⟨Z558,Z4165,Z558,Z558⟩,Z1381,Z2224,Z3328⟩,⟨Z779,(R u127 (R u95 Z1595 95) 127),(R (R Z2459 u47 47) u64 64),Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3928 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1071 u81 81),(R Z1903 u97 97),Z2793⟩,⟨⟨Z353,Z4068,Z353,Z353⟩,Z1235,Z2093,(R u63 (R u59 Z3031 59) 63)⟩,⟨Z638,(R (R Z1469 u31 31) u61 61),(R (R Z2299 u47 47) u61 61),Z3456⟩,⟨Z819,(R u95 Z1640 95),Z2594,Z3759⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3951,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1113 82),(R u98 Z1950 98),Z2898⟩,⟨⟨Z406,Z4112,Z406,Z406⟩,(R u18 Z1297 18),(R u34 Z2131 34),Z3113⟩,⟨Z667,Z1504,Z2339,Z3519⟩,⟨Z934,Z1780,Z2652,Z3809⟩⟩,⟨⟨⟨Z288,Z3976,Z288,Z288⟩,(R u95 Z1160 95),Z2013,Z2947⟩,⟨⟨(R u65 Z452 65),Z4135,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1337,(R u59 Z2178 59),Z3222⟩,⟨Z719,Z1539,Z2368,Z3614⟩,⟨(R u18 Z972 18),(R u34 Z1815 34),(R Z2699 u114 114),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3909,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1038,Z1881,Z2761⟩,⟨⟨Z335,Z4049,Z335,Z335⟩,Z1218,Z2053,Z3003⟩,⟨(R Z562 u76 76),Z1399,Z2250,Z3341⟩,⟨Z786,(R u95 Z1600 95),Z2476,Z3688⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),(R (R Z3934 u12 12) u76 76),(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R u18 Z1081 18),(R u34 Z1917 34),(R Z2800 u114 114)⟩,⟨⟨Z387,Z4074,Z387,Z387⟩,Z1264,Z2102,(R u59 Z3042 59)⟩,⟨Z647,(R u95 Z1474 95),Z2309,Z3464⟩,⟨(R Z828 u76 76),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2610,Z3764⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3957,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1120 82),(R (R Z1979 u47 47) u55 55),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4118,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1306 18),(R u98 Z2145 98),(R (R Z3120 u123 123) u128 128)⟩,⟨Z679,Z1513,Z2344,Z3540⟩,⟨Z950,Z1791,Z2666,Z3826⟩⟩,⟨⟨⟨Z300,Z4019,Z300,Z300⟩,Z1167,Z2021,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z4139,(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,(R u59 Z1351 59),(R u59 Z2190 59),(R (R Z3226 u125 125) u128 128)⟩,⟨Z723,Z1545,Z2374,Z3619⟩,⟨(R u18 Z983 18),(R u98 Z1829 98),(R (R Z2722 u55 55) u61 61),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3916,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1053,Z1888,(R Z2776 u50 50)⟩,⟨⟨Z342,Z4055,Z342,Z342⟩,Z1225,Z2057,(R Z3016 u114 114)⟩,⟨Z622,Z1427,Z2257,Z3380⟩,⟨Z793,(R Z1627 u31 31),(R (R Z2485 u111 111) u128 128),Z3724⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z3938 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1089 18),(R u98 Z1936 98),(R Z2805 u114 114)⟩,⟨⟨Z398,Z4078,Z398,Z398⟩,Z1274,(R Z2111 u97 97),(R u59 Z3079 59)⟩,⟨Z652,(R u95 Z1484 95),(R (R Z2325 u111 111) u125 125),Z3489⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2630,Z3793⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3964,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1132,Z1985,Z2912⟩,⟨⟨(R u65 Z437 65),Z4122,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1322 82),(R u98 Z2154 98),Z3177⟩,⟨Z700,Z1529,Z2358,Z3560⟩,⟨Z961,(R Z1796 u97 97),Z2680,Z3831⟩⟩,⟨⟨⟨Z310,Z4032,Z310,Z310⟩,Z1184,Z2031,Z2965⟩,⟨⟨Z529,Z4155,Z529,Z529⟩,(R u95 Z1368 95),Z2205,Z3317⟩,⟨(R (R Z748 u31 31) u47 47),Z1549,Z2378,Z3635⟩,⟨(R u82 Z997 82),(R u98 Z1839 98),Z2733,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3900,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1009 82),Z1860,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z318,Z4040,Z318,Z318⟩,Z1192,Z2043,(R Z2989 u50 50)⟩,⟨⟨Z554,Z4161,Z554,Z554⟩,Z1375,(R (R Z2221 u111 111) u123 123),Z3324⟩,⟨(R u95 Z762 95),(R u127 (R u95 Z1589 95) 127),Z2446,Z3661⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3923 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1065,(R Z1899 u97 97),Z2787⟩,⟨⟨Z350,Z4063,Z350,Z350⟩,Z1230,Z2064,(R u63 (R u59 Z3025 59) 63)⟩,⟨Z633,(R Z1446 u76 76),(R Z2275 u76 76),Z3445⟩,⟨Z813,(R u95 Z1634 95),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3741⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3946,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1107 82),(R u98 Z1944 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z403,Z4109,Z403,Z403⟩,Z1288,(R u34 Z2119 34),(R Z3097 u64 64)⟩,⟨Z664,Z1501,Z2331,Z3500⟩,⟨Z917,Z1777,(R (R Z2645 u119 119) u123 123),Z3803⟩⟩,⟨⟨⟨Z282,Z3971,Z282,Z282⟩,Z1156,(R (R Z2009 u111 111) u119 119),(R u59 Z2928 59)⟩,⟨⟨(R u65 Z447 65),Z4129,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1331 82),(R u98 Z2163 98),(R (R Z3201 u61 61) u64 64)⟩,⟨Z713,Z1535,Z2364,Z3595⟩,⟨(R Z967 u81 81),(R u34 Z1811 34),Z2693,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3906,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1023,(R Z1875 u33 33),Z2755⟩,⟨⟨Z330,Z4046,Z330,Z330⟩,Z1212,Z2047,Z2997⟩,⟨⟨(R Z559 u76 76),Z4167,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u95 Z1384 95),Z2228,Z3335⟩,⟨Z780,(R u127 (R u95 Z1597 95) 127),(R (R Z2460 u47 47) u64 64),Z3682⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3929 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1072 u81 81),(R Z1904 u97 97),Z2794⟩,⟨⟨Z377,Z4069,Z377,Z377⟩,Z1236,Z2094,(R u63 (R u59 Z3035 59) 63)⟩,⟨Z639,(R (R Z1470 u31 31) u61 61),(R (R Z2300 u47 47) u61 61),Z3460⟩,⟨Z823,Z1644,(R u59 Z2602 59),Z3761⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3952,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1114 82),Z1955,Z2901⟩,⟨⟨(R u1 Z408 1),Z4113,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1299 18),(R u34 Z2132 34),Z3117⟩,⟨Z668,Z1507,Z2341,Z3525⟩,⟨Z935,Z1781,Z2653,Z3813⟩⟩,⟨⟨⟨Z293,Z3977,Z293,Z293⟩,Z1161,Z2016,Z2948⟩,⟨⟨Z455,Z4136,Z455,Z455⟩,Z1341,(R u59 Z2180 59),Z3223⟩,⟨Z720,Z1540,Z2369,Z3615⟩,⟨(R u18 Z973 18),(R u98 Z1826 98),Z2700,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3912,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1039,Z1882,Z2762⟩,⟨⟨Z336,Z4050,Z336,Z336⟩,Z1222,Z2054,Z3004⟩,⟨(R Z563 u76 76),Z1401,Z2252,Z3351⟩,⟨Z787,Z1606,Z2479,Z3697⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R (R Z3935 u12 12) u76 76),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u18 Z1083 18),(R u34 Z1918 34),(R Z2801 u114 114)⟩,⟨⟨Z392,Z4075,Z392,Z392⟩,Z1265,Z2103,Z3071⟩,⟨Z648,(R u95 Z1475 95),Z2320,Z3465⟩,⟨(R u18 Z890 18),(R u98 Z1735 98),(R u59 Z2614 59),Z3767⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3959,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1121 82),(R (R Z1982 u47 47) u55 55),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4119,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1311,(R u98 Z2148 98),(R Z3121 u123 123)⟩,⟨Z680,Z1515,Z2345,Z3542⟩,⟨Z951,Z1792,(R Z2671 u50 50),Z3827⟩⟩,⟨⟨⟨Z307,Z4022,Z307,Z307⟩,(R u95 Z1172 95),Z2025,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,(R u59 Z1356 59),(R Z2192 u47 47),(R (R Z3227 u125 125) u128 128)⟩,⟨Z724,Z1546,Z2375,Z3620⟩,⟨(R u18 Z984 18),(R u98 Z1836 98),(R (R Z2724 u55 55) u61 61),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3917,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1057,Z1892,(R Z2778 u50 50)⟩,⟨⟨Z344,Z4056,Z344,Z344⟩,Z1226,Z2058,(R Z3017 u114 114)⟩,⟨Z628,Z1429,Z2261,Z3395⟩,⟨Z797,(R (R Z1628 u31 31) u64 64),(R (R Z2486 u111 111) u128 128),Z3733⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z3939 u12 12) u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1093 18),(R u98 Z1937 98),Z2859⟩,⟨⟨Z399,Z4103,Z399,Z399⟩,Z1277,(R Z2112 u97 97),(R u59 Z3080 59)⟩,⟨Z653,(R u95 Z1485 95),(R (R Z2326 u111 111) u125 125),Z3493⟩,⟨(R u82 Z906 82),Z1746,Z2636,Z3794⟩⟩,⟨⟨⟨Z275,Z3965,Z275,Z275⟩,(R (R Z1151 u31 31) u55 55),Z1991,(R u59 Z2915 59)⟩,⟨⟨(R u65 Z440 65),Z4123,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1323 82),(R u98 Z2157 98),Z3197⟩,⟨Z701,Z1530,Z2359,Z3568⟩,⟨Z962,Z1799,Z2681,Z3832⟩⟩,⟨⟨⟨Z314,Z4034,Z314,Z314⟩,Z1187,Z2039,Z2966⟩,⟨⟨Z530,Z4156,Z530,Z530⟩,Z1369,Z2211,Z3318⟩,⟨(R (R Z749 u31 31) u47 47),Z1550,Z2379,Z3639⟩,⟨(R u82 Z998 82),(R u98 Z1841 98),Z2736,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3901,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1010 82),Z1866,(R Z2751 u125 125)⟩,⟨⟨Z319,Z4041,Z319,Z319⟩,Z1197,Z2044,Z2992⟩,⟨⟨Z556,Z4163,Z556,Z556⟩,(R u95 Z1378 95),(R (R Z2222 u111 111) u123 123),Z3325⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1592 95) 127),(R (R Z2456 u47 47) u64 64),Z3663⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3924 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1069,(R Z1900 u97 97),Z2788⟩,⟨⟨Z351,Z4064,Z351,Z351⟩,Z1232,(R Z2088 u33 33),(R u63 (R u59 Z3029 59) 63)⟩,⟨Z634,Z1447,Z2276,Z3451⟩,⟨Z817,(R u95 Z1635 95),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3756⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3949,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1108 82),(R u98 Z1948 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z404,Z4110,Z404,Z404⟩,(R u18 Z1290 18),(R u34 Z2125 34),Z3111⟩,⟨Z665,Z1502,Z2332,Z3505⟩,⟨Z922,Z1778,(R (R Z2646 u119 119) u123 123),Z3806⟩⟩,⟨⟨⟨Z283,Z3972,Z283,Z283⟩,(R u95 Z1157 95),(R (R Z2010 u111 111) u119 119),Z2932⟩,⟨⟨(R u65 Z449 65),Z4131,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1332 82),Z2170,Z3220⟩,⟨Z717,Z1536,Z2365,Z3596⟩,⟨Z970,(R u34 Z1813 34),(R Z2696 u114 114),Z3857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3907,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1025,(R Z1877 u33 33),Z2756⟩,⟨⟨Z331,Z4047,Z331,Z331⟩,Z1215,Z2051,Z2998⟩,⟨(R Z560 u76 76),(R Z1391 u123 123),Z2229,Z3337⟩,⟨Z781,(R u127 (R u95 Z1598 95) 127),(R Z2461 u64 64),Z3684⟩⟩,⟨⟨⟨Z139,(R (R Z3930 u12 12) u76 76),Z139,Z139⟩,(R Z1075 u81 81),Z1905,Z2795⟩,⟨⟨Z378,Z4070,Z378,Z378⟩,Z1254,Z2096,(R u63 (R u59 Z3036 59) 63)⟩,⟨Z645,(R (R Z1471 u31 31) u61 61),(R (R Z2302 u47 47) u61 61),Z3462⟩,⟨(R Z824 u76 76),Z1649,(R u59 Z2603 59),Z3762⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3955,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1115 82),Z1958,Z2904⟩,⟨⟨(R u1 Z417 1),Z4114,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1302 18),(R u34 Z2134 34),(R (R Z3118 u123 123) u128 128)⟩,⟨Z670,Z1509,Z2342,Z3536⟩,⟨Z936,Z1789,Z2654,Z3816⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3979,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u95 Z1163 95),Z2019,Z2958⟩,⟨⟨Z491,Z4137,Z491,Z491⟩,(R u59 Z1345 59),(R u59 Z2184 59),(R (R Z3224 u125 125) u128 128)⟩,⟨Z721,Z1541,Z2370,Z3617⟩,⟨(R u18 Z974 18),(R u98 Z1827 98),Z2710,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3913,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1044 u17 17),Z1886,Z2767⟩,⟨⟨Z340,Z4053,Z340,Z340⟩,Z1223,Z2055,(R Z3013 u114 114)⟩,⟨Z618,Z1412,Z2254,Z3352⟩,⟨Z791,Z1617,(R (R Z2482 u111 111) u128 128),Z3703⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),(R (R Z3936 u12 12) u76 76),(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,(R u18 Z1087 18),(R u34 Z1922 34),(R Z2802 u114 114)⟩,⟨⟨Z395,Z4076,Z395,Z395⟩,Z1268,Z2106,(R u59 Z3074 59)⟩,⟨Z650,Z1478,(R (R Z2323 u111 111) u125 125),Z3467⟩,⟨(R u18 Z891 18),(R u98 Z1736 98),Z2623,Z3773⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3960,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1126,(R (R Z1983 u47 47) u55 55),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4120,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1316 82),(R u98 Z2151 98),(R (R Z3122 u123 123) u128 128)⟩,⟨Z694,Z1516,Z2356,Z3543⟩,⟨Z952,(R Z1794 u97 97),Z2678,Z3829⟩⟩,⟨⟨⟨Z308,Z4025,Z308,Z308⟩,(R Z1178 u119 119),Z2026,(R Z2962 u123 123)⟩,⟨⟨Z524,Z4153,Z524,Z524⟩,(R u59 Z1357 59),Z2198,(R Z3228 u125 125)⟩,⟨(R Z746 u47 47),Z1547,Z2376,Z3632⟩,⟨(R u18 Z985 18),(R u98 Z1837 98),(R (R Z2726 u55 55) u61 61),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z3918 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1058,Z1893,Z2781⟩,⟨⟨Z345,Z4059,Z345,Z345⟩,Z1227,Z2059,(R u63 (R u59 Z3019 59) 63)⟩,⟨Z630,Z1433,Z2266,Z3397⟩,⟨Z805,(R (R Z1629 u31 31) u64 64),Z2488,Z3735⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3940,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1094 18),(R u98 Z1938 98),Z2875⟩,⟨⟨Z400,Z4104,Z400,Z400⟩,Z1280,(R Z2114 u97 97),(R u59 Z3081 59)⟩,⟨Z657,(R u95 Z1487 95),(R (R Z2328 u111 111) u125 125),Z3495⟩,⟨(R u82 Z907 82),Z1764,(R (R Z2641 u119 119) u123 123),Z3799⟩⟩,⟨⟨⟨Z276,Z3966,Z276,Z276⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2005 u111 111) u119 119),(R u59 Z2916 59)⟩,⟨⟨(R u65 Z441 65),Z4124,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1325 82),(R u98 Z2158 98),(R (R Z3198 u61 61) u64 64)⟩,⟨Z706,Z1532,Z2361,Z3589⟩,⟨Z963,(R u34 Z1801 34),Z2682,Z3848⟩⟩,⟨⟨⟨Z315,Z4035,Z315,Z315⟩,Z1189,Z2040,Z2972⟩,⟨⟨Z531,Z4157,Z531,Z531⟩,Z1370,(R (R Z2217 u111 111) u123 123),Z3319⟩,⟨(R (R Z750 u31 31) u47 47),(R u127 (R u95 Z1583 95) 127),Z2380,Z3641⟩,⟨(R u82 Z999 82),Z1850,(R (R Z2747 u119 119) u125 125),(R (R Z3895 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3902,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1011 82),Z1872,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z320,Z4044,Z320,Z320⟩,Z1200,Z2045,Z2994⟩,⟨⟨Z557,Z4164,Z557,Z557⟩,(R u95 Z1379 95),Z2223,Z3327⟩,⟨Z777,(R u127 (R u95 Z1594 95) 127),(R (R Z2458 u47 47) u64 64),Z3665⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3925 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1070 u81 81),(R Z1901 u97 97),Z2789⟩,⟨⟨Z352,Z4067,Z352,Z352⟩,Z1233,Z2091,(R u63 (R u59 Z3030 59) 63)⟩,⟨Z637,Z1455,(R (R Z2297 u47 47) u61 61),Z3452⟩,⟨Z818,(R u95 Z1638 95),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3758⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3950,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1109 82),(R u98 Z1949 98),Z2897⟩,⟨⟨Z405,Z4111,Z405,Z405⟩,(R u18 Z1293 18),(R u34 Z2128 34),Z3112⟩,⟨Z666,Z1503,Z2333,Z3517⟩,⟨Z924,Z1779,Z2647,Z3808⟩⟩,⟨⟨⟨Z287,Z3975,Z287,Z287⟩,Z1158,Z2011,Z2946⟩,⟨⟨(R u65 Z450 65),Z4132,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1334 82),(R u59 Z2173 59),Z3221⟩,⟨Z718,Z1538,Z2367,Z3613⟩,⟨(R u18 Z971 18),(R u34 Z1814 34),(R Z2697 u114 114),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3908,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1032,Z1880,Z2757⟩,⟨⟨Z333,Z4048,Z333,Z333⟩,Z1217,Z2052,Z3001⟩,⟨(R Z561 u76 76),Z1394,Z2240,Z3339⟩,⟨Z785,(R u127 (R u95 Z1599 95) 127),Z2472,Z3686⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),(R (R Z3931 u12 12) u76 76),(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,(R u18 Z1077 18),(R u34 Z1910 34),Z2799⟩,⟨⟨Z384,Z4073,Z384,Z384⟩,(R Z1259 u17 17),Z2100,(R u63 (R u59 Z3037 59) 63)⟩,⟨Z646,(R (R Z1473 u31 31) u61 61),Z2307,Z3463⟩,⟨(R Z826 u76 76),(R Z1658 u128 128),(R u59 Z2608 59),Z3763⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3956,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1119 82),Z1962,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4115,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1303 18),(R u34 Z2137 34),(R (R Z3119 u123 123) u128 128)⟩,⟨Z671,Z1510,Z2343,Z3538⟩,⟨(R Z941 u17 17),Z1790,Z2665,Z3823⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3980,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u95 Z1166 95),Z2020,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4138,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,(R u59 Z1350 59),(R u59 Z2186 59),(R (R Z3225 u125 125) u128 128)⟩,⟨Z722,Z1542,Z2371,Z3618⟩,⟨(R u18 Z981 18),(R u98 Z1828 98),(R (R Z2721 u55 55) u61 61),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3914,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1048 u17 17),Z1887,Z2768⟩,⟨⟨Z341,Z4054,Z341,Z341⟩,Z1224,Z2056,(R Z3015 u114 114)⟩,⟨Z621,Z1424,Z2255,Z3372⟩,⟨Z792,Z1620,(R (R Z2484 u111 111) u128 128),Z3706⟩⟩,⟨⟨⟨Z194,(R (R Z3937 u12 12) u76 76),Z194,Z194⟩,(R u18 Z1088 18),(R u98 Z1932 98),(R Z2804 u114 114)⟩,⟨⟨Z396,Z4077,Z396,Z396⟩,Z1271,Z2109,(R u59 Z3075 59)⟩,⟨Z651,Z1479,(R Z2324 u111 111),Z3488⟩,⟨(R u18 Z894 18),(R u98 Z1739 98),Z2624,Z3774⟩⟩,⟨⟨⟨Z244,Z3963,Z244,Z244⟩,Z1129,(R (R Z1984 u47 47) u55 55),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z426 1),Z4121,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1319 82),(R u98 Z2152 98),(R Z3123 u128 128)⟩,⟨Z695,Z1528,Z2357,Z3553⟩,⟨Z953,(R Z1795 u97 97),Z2679,Z3830⟩⟩,⟨⟨⟨Z309,Z4030,Z309,Z309⟩,Z1182,Z2028,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z525,Z4154,Z525,Z525⟩,(R u59 Z1361 59),Z2200,(R Z3229 u128 128)⟩,⟨(R (R Z747 u31 31) u47 47),Z1548,Z2377,Z3633⟩,⟨(R u18 Z986 18),(R u98 Z1838 98),Z2732,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z3919 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1059,Z1894,Z2782⟩,⟨⟨Z346,Z4060,Z346,Z346⟩,Z1228,Z2060,(R u63 (R u59 Z3023 59) 63)⟩,⟨Z631,Z1438,(R Z2271 u76 76),Z3399⟩,⟨Z807,(R (R Z1630 u31 31) u64 64),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3738⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3944,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1095 18),(R u98 Z1942 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z401,Z4105,Z401,Z401⟩,(R Z1282 u81 81),(R Z2115 u97 97),Z3085⟩,⟨Z659,(R Z1498 u125 125),Z2329,Z3496⟩,⟨(R u82 Z910 82),Z1765,(R (R Z2642 u119 119) u123 123),Z3800⟩⟩,⟨⟨⟨Z277,Z3969,Z277,Z277⟩,(R (R Z1154 u31 31) u55 55),(R Z2006 u111 111),Z2922⟩,⟨⟨(R u65 Z443 65),Z4127,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1328 82),(R u98 Z2160 98),(R (R Z3199 u61 61) u64 64)⟩,⟨Z711,Z1533,Z2362,Z3591⟩,⟨(R Z964 u81 81),(R u34 Z1802 34),Z2690,Z3849⟩⟩,⟨⟨⟨Z316,Z4038,Z316,Z316⟩,Z1190,Z2041,Z2977⟩,⟨⟨(R Z536 u12 12),Z4158,(R Z536 u12 12),(R Z536 u12 12)⟩,(R u95 Z1372 95),(R (R Z2219 u111 111) u123 123),Z3321⟩,⟨Z755,(R u127 (R u95 Z1586 95) 127),Z2381,Z3644⟩,⟨(R u82 Z1000 82),Z1852,(R (R Z2748 u119 119) u125 125),Z3896⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
