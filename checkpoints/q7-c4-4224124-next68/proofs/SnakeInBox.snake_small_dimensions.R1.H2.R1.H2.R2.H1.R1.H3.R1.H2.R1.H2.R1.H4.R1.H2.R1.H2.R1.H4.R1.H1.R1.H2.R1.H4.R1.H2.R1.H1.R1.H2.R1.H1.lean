import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2570514 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 4094107701) (lf 1974505) (lf 131953610063926)) (node (lf 114910844559497) (lf 139100906021037) (lf 111830139851395168316571698) (lf 114910844559497)) (node (lf 18143888220177) (lf 128656552321162) (lf 8657838145) (lf 18143888220177)) (node (lf 129205167022219) (lf 16443482325) (lf 3457387) (lf 129205167022219))) (node (node (lf 13356032135) (lf 12416639143) (lf 129207851638955) (lf 131955220676686)) (node (lf 14161436819) (lf 1532079) (lf 139104664576181) (lf 14161436819)) (node (lf 106113677861009) (lf 100949364644900102929432590) (lf 3162411) (lf 106113677861009)) (node (lf 1433647) (lf 6510321749) (lf 3375485) (lf 1433647))) (node (node (lf 13624254603) (lf 12416639129) (lf 139104396091597) (lf 13624254603)) (node (lf 48930482233367) (lf 178126521466952) (lf 1024123) (lf 48930482233367)) (node (lf 11745419399) (lf 132505178595533) (lf 3408193) (lf 11745419399)) (node (lf 97318524526737) (lf 1008927826794610844) (lf 123154966773776) (lf 97318524526737))) (node (node (lf 1171471) (lf 846779546229620890) (lf 111225898279995991999184944) (lf 1171471)) (node (lf 102265051635858) (lf 7047159881) (lf 139104597410012) (lf 102265051635858)) (node (lf 15637881001) (lf 8855378520966094717072) (lf 3359067) (lf 15637881001)) (node (lf 1466419) (lf 1859683) (lf 1425454) (lf 1466419)))) (node (node (node (lf 9799024774) (lf 16443187381) (lf 1908905) (lf 123157785346106)) (node (lf 7674638256168252850312) (lf 106115557073053) (lf 133605898215603) (lf 7674638256168252850312)) (node (lf 53328528777233) (lf 15906480331) (lf 3350935) (lf 53328528777233)) (node (lf 3288703019) (lf 1720518) (lf 3408241) (lf 3288703019))) (node (node (lf 92919001391241) (lf 12282290327) (lf 129758144315562) (lf 138553498501216)) (node (lf 99516339658901) (lf 35738222010417) (lf 1135041812513849524) (lf 99516339658901)) (node (lf 160532187676712) (lf 114363102478478) (lf 3457327) (lf 160532187676712)) (node (lf 11142328842871013425166) (lf 8389369885) (lf 3359103) (lf 11142328842871013425166))) (node (node (lf 11476885643) (lf 106115288604825) (lf 1135039063399415980) (lf 11476885643)) (node (lf 101715094462601) (lf 14228750536) (lf 8255332411) (lf 101715094462601)) (node (lf 7046766631) (lf 114912858284177) (lf 3547567) (lf 7046766631)) (node (lf 106114751783057) (lf 794719) (lf 85772107743256) (lf 106114751783057))) (node (node (lf 113809185431691) (lf 35738222026781) (lf 132506990739664) (lf 113809185431691)) (node (lf 121506840682651) (lf 15638077641) (lf 1056887) (lf 121506840682651)) (node (lf 58827026571307) (lf 1728595) (lf 3375457) (lf 58827026571307)) (node (lf 133602945179827) (lf 16242262243) (lf 1687630) (lf 133602945179827)))) (node (node (node (lf 2617434119) (lf 31339772796967) (lf 1925227) (lf 138550948364346)) (node (lf 10134659219) (lf 139100905906333) (lf 133605831098546) (lf 10134659219)) (node (lf 53330676293657) (lf 14027432077) (lf 3383707) (lf 53330676293657)) (node (lf 12684992683) (lf 53332287234073) (lf 3391859) (lf 12684992683))) (node (node (lf 900812294652502150) (lf 35737953558569) (lf 62129722712141) (lf 138554572243056)) (node (lf 1237015) (lf 11806492703664571351072) (lf 1999080) (lf 1237015)) (node (lf 12081004712) (lf 53331750412365) (lf 3522871) (lf 12081004712)) (node (lf 35737416622121) (lf 139103322218709) (lf 3473791) (lf 35737416622121))) (node (node (lf 86321394720907) (lf 7084382990303170461848) (lf 7584211051) (lf 86321394720907)) (node (lf 828750302635278484) (lf 13893181639) (lf 2072701) (lf 828750302635278484)) (node (lf 7046897705) (lf 132506252353741) (lf 3342661) (lf 7046897705)) (node (lf 132503030833297) (lf 53332555800657) (lf 131951596797976) (lf 132503030833297))) (node (node (lf 113811198697607) (lf 68723570860061) (lf 1990771) (lf 113811198697607)) (node (lf 121508719730829) (lf 1663051) (lf 974959) (lf 121508719730829)) (node (lf 10994736874783114616842) (lf 16309182611) (lf 3539297) (lf 10994736874783114616842)) (node (lf 133603213598867) (lf 15235342503) (lf 1982578) (lf 133603213598867)))) (node (node (node (lf 10134610055) (lf 11437512780695877238806) (lf 109412288176133265261412394) (lf 131954281152576)) (node (lf 12013723795) (lf 1581243) (lf 16980549875) (lf 12013723795)) (node (lf 123705863938201) (lf 8707854109071898132620) (lf 3227941) (lf 123705863938201)) (node (lf 15906250925) (lf 12765696389844770111514) (lf 3252619) (lf 15906250925))) (node (node (lf 2885902347) (lf 12416639157) (lf 132507057873101) (lf 2885902347)) (node (lf 12282159251) (lf 12953559201) (lf 1900728) (lf 12282159251)) (node (lf 1324083581899038726) (lf 62127843434513) (lf 3506491) (lf 1324083581899038726)) (node (lf 62126769446957) (lf 139103322218653) (lf 1179664) (lf 62126769446957))) (node (node (lf 95118293082253) (lf 11585104750433446281258) (lf 7449960495) (lf 95118293082253)) (node (lf 3959660571) (lf 1630343) (lf 114852675792889672658288700) (lf 3959660571)) (node (lf 12416589993) (lf 123709085524113) (lf 3490127) (lf 12416589993)) (node (lf 132504104607889) (lf 106390194929471083827036192) (lf 123155772080156) (lf 132504104607889))) (node (node (lf 927837190347636870) (lf 106115557187757) (lf 64329148424243) (lf 927837190347636870)) (node (lf 8117414157133615939724) (lf 129206375243915) (lf 8658067553) (lf 8117414157133615939724)) (node (lf 129205167038635) (lf 7852466261) (lf 3309929) (lf 129205167038635)) (node (lf 1089973376620322962) (lf 15570878630) (lf 128654538260526) (lf 1089973376620322962))))) (node (node (node (node (lf 1138823) (lf 12416622771) (lf 16175145161) (lf 138550679928886)) (node (lf 6493974569610265067656) (lf 139100906021021) (lf 134706483716307) (lf 6493974569610265067656)) (node (lf 35736342732825) (lf 5436448843) (lf 3162371) (lf 35736342732825)) (node (lf 837765199746654346) (lf 16443416725) (lf 3506539) (lf 837765199746654346))) (node (node (lf 7305658333200028598407) (lf 12416639127) (lf 129758144512202) (lf 138552290541646)) (node (lf 7748434236364146507923) (lf 1499311) (lf 16980549845) (lf 7748434236364146507923)) (node (lf 123705863905425) (lf 100949364644899552838074382) (lf 3244331) (lf 123705863905425)) (node (lf 26941189349415) (lf 6510321741) (lf 3391869) (lf 26941189349415))) (node (node (lf 10403045515) (lf 106115288703129) (lf 139104396091565) (lf 10403045515)) (node (lf 84122774184073) (lf 1679561) (lf 8389615675) (lf 84122774184073)) (node (lf 819750800968704134) (lf 114912858316945) (lf 3473729) (lf 819750800968704134)) (node (lf 132503030849709) (lf 1135030266232471708) (lf 128652524994576) (lf 132503030849709))) (node (node (lf 43431850270727) (lf 1548349) (lf 111225898279995991998988336) (lf 43431850270727)) (node (lf 102265051635850) (lf 14027399367) (lf 139104597409980) (lf 102265051635850)) (node (lf 15637749897) (lf 8855446076609906966672) (lf 3391835) (lf 15637749897)) (node (lf 32439284441139) (lf 23757406307) (lf 1490998) (lf 32439284441139)))) (node (node (node (lf 4764803079) (lf 16443220149) (lf 16175145161) (lf 128655343566906)) (node (lf 7674638256168252833928) (lf 139101174472877) (lf 134156727894226) (lf 7674638256168252833928)) (node (lf 53330676293661) (lf 13758980237) (lf 3482023) (lf 53330676293661)) (node (lf 4094009387) (lf 1720470) (lf 3457393) (lf 4094009387))) (node (node (lf 110511187435657) (lf 828762948696850582) (lf 129207784521898) (lf 131957099724906)) (node (lf 117108525703317) (lf 35738222010401) (lf 7986896951) (lf 117108525703317)) (node (lf 1417385) (lf 114363102445710) (lf 3506479) (lf 1417385)) (node (lf 792729753094504590) (lf 68725987057749) (lf 3383707) (lf 792729753094504590))) (node (node (lf 13624369291) (lf 12953526441) (lf 1080994218401956012) (lf 13624369291)) (node (lf 101715631349897) (lf 1630279) (lf 1007723) (lf 101715631349897)) (node (lf 3825606697) (lf 132506252353743) (lf 3178821) (lf 3825606697)) (node (lf 132503030849681) (lf 6510338127) (lf 1245208) (lf 132503030849681))) (node (node (lf 96216999387271) (lf 68723839311931) (lf 132506990739632) (lf 96216999387271)) (node (lf 103914386186389) (lf 14027399305) (lf 1056863) (lf 103914386186389)) (node (lf 32438747488267) (lf 1522279351851835410) (lf 3408225) (lf 32438747488267)) (node (lf 102816485367955) (lf 15638225095) (lf 1835104) (lf 102816485367955)))) (node (node (node (lf 9597689991) (lf 11437512781245968695334) (lf 59930565173291) (lf 113262583201856)) (node (lf 10403094675) (lf 7084401006900703232156) (lf 2007157) (lf 10403094675)) (node (lf 53330676293649) (lf 15906611405) (lf 3490065) (lf 53330676293649)) (node (lf 15906218155) (lf 1549287205720621080) (lf 3424627) (lf 15906218155))) (node (node (lf 1138699) (lf 35737953558553) (lf 68727060930637) (lf 1138699)) (node (lf 10268893331) (lf 11806492703664571285536) (lf 16376463544) (lf 10268893331)) (node (lf 1368103) (lf 53331750412361) (lf 3359035) (lf 1368103)) (node (lf 35737416622097) (lf 123709890928797) (lf 3506559) (lf 35737416622097))) (node (node (lf 95117487743115) (lf 1531963) (lf 7584211023) (lf 95117487743115)) (node (lf 828750302635278472) (lf 1646791) (lf 68727329366077) (lf 828750302635278472)) (node (lf 11879653543) (lf 123709085556881) (lf 3162439) (lf 11879653543)) (node (lf 106114751733905) (lf 106390194929471084095537232) (lf 1277980) (lf 106114751733905))) (node (node (lf 927820697673220230) (lf 68723839311925) (lf 65428794531923) (lf 927820697673220230)) (node (lf 6936696433977169445004) (lf 7181295691) (lf 909407) (lf 6936696433977169445004)) (node (lf 10994736881380184383498) (lf 133055135768722) (lf 3162467) (lf 10994736881380184383498)) (node (lf 837769598330101906) (lf 15571108038) (lf 2064508) (lf 837769598330101906)))) (node (node (node (lf 13355835527) (lf 12416639155) (lf 109412288176132714901618730) (lf 138551351017536)) (node (lf 14161207443) (lf 1581239) (lf 16443662549) (lf 14161207443)) (node (lf 106113677893777) (lf 1695823) (lf 3326245) (lf 106113677893777)) (node (lf 15906349229) (lf 12765696389844770045978) (lf 3449251) (lf 15906349229))) (node (node (lf 9597722763) (lf 12953526455) (lf 132507057873069) (lf 9597722763)) (node (lf 12282159239) (lf 12953526449) (lf 16376463544) (lf 12282159239)) (node (lf 1324087979945549830) (lf 62128917192777) (lf 3522875) (lf 1324087979945549830)) (node (lf 62126769446953) (lf 139103053717661) (lf 95667175669776) (lf 62126769446953))) (node (node (lf 112710479126669) (lf 11585104750433446281242) (lf 7449731119) (lf 112710479126669)) (node (lf 10404224881745549475850) (lf 1646665) (lf 114852675792889672121417788) (lf 10404224881745549475850)) (node (lf 11879653513) (lf 132505178546321) (lf 3539279) (lf 11879653513)) (node (lf 8855301943827497320616) (lf 15101296848) (lf 128653330300956) (lf 8855301943827497320616))) (node (node (lf 1187857) (lf 103916399665309) (lf 65428660052019) (lf 1187857)) (node (lf 8117414155484147122316) (lf 129206509461643) (lf 8658067521) (lf 8117414155484147122316)) (node (lf 129204227498123) (lf 14832804051) (lf 3342697) (lf 129204227498123)) (node (lf 1482805) (lf 15168225446) (lf 131953073193006) (lf 1482805))))) (node (node (node (node (lf 1204359) (lf 16443154611) (lf 16175145129) (lf 105565599039546)) (node (lf 7674566190327676371080) (lf 106115557138589) (lf 134706483716275) (lf 7674566190327676371080)) (node (lf 53328528777241) (lf 14027432139) (lf 3187075) (lf 53328528777241)) (node (lf 1053937981860438154) (lf 1098999269653364884) (lf 3244397) (lf 1053937981860438154))) (node (node (lf 84122371432583) (lf 101717107859607) (lf 129758144512170) (lf 128657893703776)) (node (lf 86321931657363) (lf 105565600006318) (lf 16980549813) (lf 86321931657363)) (node (lf 123708011454609) (lf 114363102478534) (lf 3326251) (lf 123708011454609)) (node (lf 11142328842871013457958) (lf 8389402717) (lf 3416479) (lf 11142328842871013457958))) (node (node (lf 11476787339) (lf 12953526453) (lf 132507057627309) (lf 11476787339)) (node (lf 101715094462613) (lf 1745097) (lf 8255332459) (lf 101715094462613)) (node (lf 3288670247) (lf 123709085573321) (lf 3506497) (lf 3288670247)) (node (lf 97318524493969) (lf 1135030266232406172) (lf 131951059927056) (lf 97318524493969))) (node (node (lf 43433863553039) (lf 35738222026805) (lf 111225898279995991730552880) (lf 43433863553039)) (node (lf 102264984453258) (lf 15638012103) (lf 139104597278908) (lf 102264984453258)) (node (lf 1400875) (lf 8855446076609906933904) (lf 3490139) (lf 1400875)) (node (lf 32439284424723) (lf 23757471843) (lf 1523770) (lf 32439284424723)))) (node (node (node (lf 2617368583) (lf 9002857885867424759956) (lf 16175145129) (lf 131953878499386)) (node (lf 1204243) (lf 139101174472861) (lf 134156727894194) (lf 1204243)) (node (lf 35736342700049) (lf 14832771277) (lf 3514795) (lf 35736342700049)) (node (lf 7315234859) (lf 1622166) (lf 3482023) (lf 7315234859))) (node (node (lf 756688309946753158) (lf 1515577) (lf 1941613) (lf 133056611369066)) (node (lf 954862087250813074) (lf 35738221944865) (lf 205616661282870) (lf 954862087250813074)) (node (lf 1482921) (lf 113813011087502) (lf 3522863) (lf 1482921)) (node (lf 1450033) (lf 68725987057741) (lf 3408255) (lf 1450033))) (node (node (lf 13624500363) (lf 12953526425) (lf 1135037413930401964) (lf 13624500363)) (node (lf 6789122479188201341064) (lf 179225227747334) (lf 8255266875) (lf 6789122479188201341064)) (node (lf 7046832169) (lf 123709085573265) (lf 3195205) (lf 7046832169)) (node (lf 106114751766673) (lf 778319) (lf 105563317338136) (lf 106114751766673))) (node (node (lf 113809185431687) (lf 68723570860085) (lf 132506990543024) (lf 113809185431687)) (node (lf 121506572230805) (lf 15638012041) (lf 1007735) (lf 121506572230805)) (node (lf 58827831894059) (lf 16309199059) (lf 3490145) (lf 58827831894059)) (node (lf 133603213615283) (lf 15638225063) (lf 1917034) (lf 133603213615283)))) (node (node (node (lf 10134560903) (lf 11437512781245968695318) (lf 59930564976683) (lf 123158187999296)) (node (lf 12013707411) (lf 9298023808194401697964) (lf 68727329415221) (lf 12013707411)) (node (lf 88521223381137) (lf 14832738445) (lf 3244315) (lf 88521223381137)) (node (lf 12685025453) (lf 6241804315) (lf 3342709) (lf 12685025453))) (node (node (lf 1812062219) (lf 35737953542169) (lf 13429734148749316948012) (lf 1812062219)) (node (lf 10268893319) (lf 11806492703664302850080) (lf 1999032) (lf 10268893319)) (node (lf 30239724216359) (lf 62128917192783) (lf 3391803) (lf 30239724216359)) (node (lf 62126769446959) (lf 139103322218701) (lf 3539327) (lf 62126769446959))) (node (node (lf 95118293049483) (lf 33539064487979) (lf 7584210991) (lf 95118293049483)) (node (lf 828750302635262088) (lf 1695943) (lf 114852675792889672658419804) (lf 828750302635262088)) (node (lf 12416524455) (lf 132505178579089) (lf 3359055) (lf 12416524455)) (node (lf 132504104607913) (lf 106390194929471084095537184) (lf 102265050841116) (lf 132504104607913))) (node (node (lf 927837190414786698) (lf 68723839311917) (lf 65428794531891) (lf 927837190414786698)) (node (lf 8117288054694580748428) (lf 129206509478091) (lf 14093889000144529899614) (lf 8117288054694580748428)) (node (lf 129204361732267) (lf 5973385299) (lf 3195235) (lf 129204361732267)) (node (lf 1089971177462849682) (lf 15571108006) (lf 105564793733166) (lf 1089971177462849682)))) (node (node (node (lf 11208417415) (lf 101717107957927) (lf 130307900334283) (lf 123159127523406)) (node (lf 12013756563) (lf 1581231) (lf 16443662517) (lf 12013756563)) (node (lf 123705863938193) (lf 100949364644900102929465414) (lf 3162407) (lf 123705863938193)) (node (lf 15906218125) (lf 12765696389844098957338) (lf 3187075) (lf 15906218125))) (node (node (lf 10403029131) (lf 101717107875993) (lf 139104127639757) (lf 10403029131)) (node (lf 819738705199775878) (lf 12953526433) (lf 8389615731) (lf 819738705199775878)) (node (lf 11745435815) (lf 62128917192721) (lf 3350935) (lf 11745435815)) (node (lf 62126769446929) (lf 139103053652125) (lf 105562780467216) (lf 62126769446929))) (node (node (lf 918828891648401546) (lf 11585104750433446215706) (lf 1974385) (lf 918828891648401546)) (node (lf 102814874558611) (lf 5973286983) (lf 139104664527069) (lf 102814874558611)) (node (lf 15637815465) (lf 132506252353681) (lf 3162451) (lf 15637815465)) (node (lf 8855234388183685070992) (lf 15101296800) (lf 131951865233436) (lf 8855234388183685070992))) (node (node (lf 82209907429036952849072136) (lf 139100906021045) (lf 111830139851395719213367346) (lf 82209907429036952849072136)) (node (lf 8117414157133615890572) (lf 128656686547147) (lf 8657969249) (lf 8117414157133615890572)) (node (lf 129205167055019) (lf 16443416787) (lf 3359083) (lf 129205167055019)) (node (lf 3825639475) (lf 1908841) (lf 102266795671606) (lf 3825639475))))) (node (node (node (node (lf 1204363) (lf 12685090997) (lf 1908937) (lf 113262180548666)) (node (lf 7674638256168252850316) (lf 139101174472885) (lf 134706483585203) (lf 7674638256168252850316)) (node (lf 35736342732817) (lf 14832738507) (lf 3227907) (lf 35736342732817)) (node (lf 1417261) (lf 14161600663) (lf 3375473) (lf 1417261))) (node (node (lf 92919001325703) (lf 12282388631) (lf 1062978719843958954) (lf 131956428636256)) (node (lf 117108257235091) (lf 1581121) (lf 16443416757) (lf 117108257235091)) (node (lf 864779649611399312) (lf 936862535504150670) (lf 3359023) (lf 864779649611399312)) (node (lf 11142328842871013457934) (lf 6510321693) (lf 3473789) (lf 11142328842871013457934))) (node (node (lf 13624270987) (lf 12416622745) (lf 1135039063399416012) (lf 13624270987)) (node (lf 101715631349911) (lf 1745101) (lf 1007731) (lf 101715631349911)) (node (lf 3825541159) (lf 132505178595529) (lf 3522881) (lf 3825541159)) (node (lf 132503030849705) (lf 1135028616360984732) (lf 138548129792016) (lf 132503030849705))) (node (node (lf 96216999387275) (lf 35738222026797) (lf 132507057856721) (lf 96216999387275)) (node (lf 1286173) (lf 13490512009) (lf 139104060407996) (lf 1286173)) (node (lf 32438747504683) (lf 8855446076609772716176) (lf 3318163) (lf 32438747504683)) (node (lf 63225878470707) (lf 16309379299) (lf 1572928) (lf 63225878470707)))) (node (node (node (lf 4764852231) (lf 1499191) (lf 15638012073) (lf 133053390143546)) (node (lf 5570256915) (lf 139100905971869) (lf 134156727763122) (lf 5570256915)) (node (lf 53328528744465) (lf 15906513101) (lf 3547567) (lf 53328528744465)) (node (lf 11879686315) (lf 53332287332377) (lf 3506545) (lf 11879686315))) (node (node (lf 900812294115631238) (lf 35737953558581) (lf 68727060930667) (lf 138554169589866)) (node (lf 954862087519248530) (lf 11806492703664571351088) (lf 16443580601) (lf 954862087519248530)) (node (lf 1482925) (lf 1712209) (lf 3359031) (lf 1482925)) (node (lf 35737416622125) (lf 68725987057693) (lf 3441023) (lf 35737416622125))) (node (node (lf 7453250302387237781643) (lf 12416524441) (lf 1135039063399170220) (lf 7453250302387237781643)) (node (lf 720660063086346376) (lf 13893181639) (lf 1007675) (lf 720660063086346376)) (node (lf 3825541129) (lf 132505178595473) (lf 3293509) (lf 3825541129)) (node (lf 132504104607917) (lf 1843297) (lf 123155503644696) (lf 132504104607917))) (node (node (lf 113811198697611) (lf 68723570860077) (lf 132506722107568) (lf 113811198697611)) (node (lf 121508719763613) (lf 1044949476249747592) (lf 1007727) (lf 121508719763613)) (node (lf 10994520702001000833034) (lf 14295916691) (lf 3514795) (lf 10994520702001000833034)) (node (lf 133602945163411) (lf 15637995687) (lf 1966192) (lf 133602945163411)))) (node (node (node (lf 13355786375) (lf 11437512781245968597014) (lf 109412288176133265261609034) (lf 128655746220096)) (node (lf 10403111059) (lf 9298010295745849426076) (lf 1675407238955171892) (lf 10403111059)) (node (lf 106113677893785) (lf 15906480269) (lf 3178789) (lf 106113677893785)) (node (lf 11879686285) (lf 12765696389844770111562) (lf 3211639) (lf 11879686285))) (node (node (lf 2885804043) (lf 35737953443865) (lf 139104396091627) (lf 2885804043)) (node (lf 12282175639) (lf 12953559217) (lf 16376463544) (lf 12282175639)) (node (lf 30239724199943) (lf 53331750412305) (lf 3473723) (lf 30239724199943)) (node (lf 62125695688721) (lf 123709890863261) (lf 85771570872336) (lf 62125695688721))) (node (node (lf 112710479093899) (lf 33539064422427) (lf 7449960527) (lf 112710479093899)) (node (lf 1269787) (lf 13893165191) (lf 114852675792889672658419772) (lf 1269787)) (node (lf 15637749927) (lf 132506252353737) (lf 3408207) (lf 15637749927)) (node (lf 132503030800529) (lf 106390194929471084095471648) (lf 105563585773596) (lf 132503030800529))) (node (node (lf 927837190414786694) (lf 68723839311901) (lf 64329148555347) (lf 927837190414786694)) (node (lf 8117414157133615939732) (lf 113813212455051) (lf 8658067569) (lf 8117414157133615939732)) (node (lf 102815948431499) (lf 7852433491) (lf 3342691) (lf 102815948431499)) (node (lf 1089973376486105234) (lf 127558517047462) (lf 113261375242286) (lf 1089973376486105234)))) (node (node (node (lf 13355901063) (lf 101717107957911) (lf 130307900334251) (lf 128656685744206)) (node (lf 14161240211) (lf 1532087) (lf 139104664576213) (lf 14161240211)) (node (lf 123708011454621) (lf 100949364644900102929465358) (lf 3326247) (lf 123708011454621)) (node (lf 8707709976289488486540) (lf 1810525) (lf 3219847) (lf 8707709976289488486540))) (node (node (lf 11476770955) (lf 12416639145) (lf 139104127639725) (lf 11476770955)) (node (lf 1253401) (lf 869298094524989600) (lf 8389615723) (lf 1253401)) (node (lf 12282306727) (lf 123709085573325) (lf 3375425) (lf 12282306727)) (node (lf 106114751783085) (lf 1135030266232471756) (lf 113259361976336) (lf 106114751783085))) (node (node (lf 918828892453707914) (lf 12685107371) (lf 111225898279995991999184976) (lf 918828892453707914)) (node (lf 102814874558603) (lf 7047094345) (lf 139104664395965) (lf 102814874558603)) (node (lf 12416524425) (lf 8855446076609906966728) (lf 3211609) (lf 12416524425)) (node (lf 8855301943827363070096) (lf 15101198496) (lf 138548935098396) (lf 8855301943827363070096))) (node (node (lf 88520417992841) (lf 103916399599773) (lf 111830139851395719213236274) (lf 88520417992841)) (node (lf 1318945) (lf 113263389532298) (lf 8657969217) (lf 1318945)) (node (lf 129204361715851) (lf 14295916693) (lf 3391851) (lf 129204361715851)) (node (lf 4094074931) (lf 197919140020264) (lf 105565330604086) (lf 4094074931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17d60db81bd0be9 0x17d42dd81b50b79 0x114c1e5831c8b77 0x16ac29f45bd866a) (w 0x151e28785468beb 0x149a319c3e707e5 0x16a427a46358b56 0x16ac2d446378a22)) (q (w 0xf6431cc4f50ad2 0x14ce2d585328c77 0x18f62f7833d0b71 0xcaa293c5f50a4d) (w 0x16ac2c3463f8032 0xb22321c5a90c83 0xb221a1c3430692 0x15bc28943498632))) (q (q (w 0x191631a85868a27 0x13d2323c1b50569 0x9a42ee45b38b66 0x192e1e485ea8c93) (w 0x22326c16d034d 0x9ac15741f183e2 0x194610181f28c9f 0x194e0c8819309c5)) (q (w 0x11a232ac5330a7d 0xd2c1ef4657886e 0x196e20584b08cb3 0x17ca32ec29d0bc1) (w 0x15b232fc5e7051a 0xf5c2a286618ade 0x17ac28085e68cc7 0x15662b785588ccb)))) (q (q (q (w 0x16942a046678a56 0x16ac2b046698b46 0x14e2336c5690cd7 0x169429a45398a1a) (w 0x14e629c85648a6b 0x1682337c4fb0c51 0x198c15946718cd6 0xec41a282c88ce7)) (q (w 0x19d61ee83df076a 0x13d233bc2d50649 0xec416445af8b5e 0x142c2944679876a) (w 0x38c00380e08a53 0x38e19f82c881c3 0x14b2297c5ab0a5d 0x16942d1452d8a1e))) (q (q (w 0x14342b683d68cf7 0x19f625e84d88a1b 0x17a233fc54b0581 0x184a340c5ef08a6) (w 0x146a341c61908a6 0x12d2284c1290a12 0x5f4214451b8932 0x1a161f3842482fb)) (q (w 0x158a343c5ab0aa9 0x126425845638b4a 0x132c267860a8d13 0x17bc22885ec8d17) (w 0x17a422b85ec8d1b 0x9ac13485de8d1f 0xacc2fa85a88bbf 0xdbc1c545a989ea))))) (q (q (q (q (w 0x1a46285858a8beb 0x1a4e31584590bf5 0x1a4c22a84510bf1 0x12c21483e88bf3) (w 0x6440cd84288d27 0xb1416383668d2b 0x16ae2d5857c8d2f 0x164a34cc1b30569)) (q (w 0x11404145938b36 0x19042be403f807e 0x166e2d585a08afb 0x140a297c52f0b41) (w 0x4a400085170b3a 0x16462d285908d37 0x149e0d385270565 0x140e28285030001))) (q (q (w 0xcaa282c67b0b11 0x195412e469d803e 0xd1e1a382c88cab 0x1682287c50f0a75) (w 0x12c215453b8a66 0x19042aa469f8092 0x162c28585428aab 0x162e21b84e08a17)) (q (w 0x14dc2c0c58d0b01 0x16360b684188a6f 0x97620c853704b9 0x96229bc5a50afd) (w 0x100c234457f8a1e 0x191632281a68c83 0x152e2a5859d0ab9 0x17122aec34b07b5)))) (q (q (q (w 0x6d42fdc5fb0366 0x16ec2fd46a18342 0x1a8e21784da8bf7 0xcb2352c42f08c5) (w 0xb3c16446a785aa 0x1aae13885d68d53 0xb220efc12f03bd 0x82425446ad86f6)) (q (w 0x12e2357c4b10972 0x1062358c22d07fa 0xd1407146b38b02 0x14442d084da81c7) (w 0x78c0f2869a8a23 0x15414480f283c7 0xe2c1bd83dc83cb 0x1ad61ab82c88d37))) (q (q (w 0x1ade1ef830d07b9 0x1ae627c85010c35 0xf0e1e182c70789 0x122a1e2c56f0b1d) (w 0x58425a458f8702 0x18e41ea41618962 0xe5c2b185ac8c73 0x13e41d286bb89ea)) (q (w 0xb8c1fc46bd8792 0x9dc15846bf85d2 0x4741b046c189f6 0xb1c16283db07ba) (w 0x1b16189844c8d87 0x14461cb85110ac1 0x105a2b0c3870709 0x1b1e25f8451085e)))))) (q (q (q (q (q (w 0x1ad2364c40108dd 0x664362435186a2 0xc235ac46f08d2 0x1b1604580870026) (w 0x1b2e26083a50735 0x117a1e2c3c50ad9 0x144027456d866a 0x1b3e2d684f48d9b)) (q (w 0x16b2368c49b0915 0x135427a85a30b4a 0x15462a882c08b47 0x135a2d2c0250199) (w 0x19a426d45ad8b42 0x1b4e23384b08cd3 0x16d236ac18103e1 0x152429846d78a1e))) (q (q (w 0x13d410a85b50a63 0xe2400f838a8a93 0x1b6e138825a8db3 0xf6a36ec33508c5) (w 0xf6a36fc313061e 0x190c27a46d38da6 0xfd40aa84b88c87 0x86c24646e18812)) (q (w 0x102409f83f48dc7 0x12740f4848c8dcb 0x117c28284d48dcf 0x1ba620084b089ab) (w 0xb02375c49909c1 0x152c160454f8a9e 0x15962b785648a97 0xe122b7c6d709e9)))) (q (q (q (w 0x13417f46d78156 0x96a376c4250846 0xc141ed456f8ade 0xb541c446ef860e) (w 0x1bce20084688de3 0x12d237ac2330569 0xa9c2fd423b8476 0x1bde05985f48bf7)) (q (w 0x1af2365c3c90d95 0xecc36146bd8982 0x144626085108d87 0x4a2000c5070001) (w 0x146409445078a2e 0xb062a682c08253 0x13d2256c5970959 0x16c427a45178b6a))) (q (q (w 0x14662ce857289eb 0x14722a6c59d0aa5 0x1674290451d8b3a 0x154e2cf85748a43) (w 0x2160c59f0581 0x166409440018b32 0x153e2b3854e8253 0x149228fc53d0a3d)) (q (w 0x13ec32745258a7a 0x159e02486928a7b 0x1b6a2b9c30707b5 0x87c328457581b2) (w 0x165e31b853e843f 0x118a2ccc2570831 0xdec2c7459d8a16 0x12341be84908b1f))))) (q (q (q (q (w 0xc9402383008b3f 0xfac25845b18656 0xe042c785b58712 0x664226464f86f6) (w 0x112a349c46908de 0x1422225c4e50336 0x19c41cd46db84ea 0x9c41d480d909b6)) (q (w 0x1bee24d86e88df3 0x1bf6135850b0565 0xaca37fc36d0de1 0x167415946698cd2) (w 0x1c062cb82b48b3b 0x784381c369091d 0x1ad620086b48e0b 0x11bc21681ad0cd1))) (q (q (w 0x1362334c40108d2 0x151c15847078cf6 0x19c633883988e13 0x1442385c5a109b1) (w 0x4c2288c42f05e6 0x19f2386c2450496 0x131c13880d90ce2 0x15d423c83988ce3)) (q (w 0x64c227470f89b2 0x153e2a785788e23 0x19c22bcc0470011 0x190c22f46718752) (w 0x117e217845e8c87 0x11cc2ba853b0cf9 0x11ce1d484c708f6 0x4c2389c50f0ae9)))) (q (q (q (w 0x112c2704715840e 0x364387444b8946 0x142c232470f8752 0x24c0564717856a) (w 0xdaa056c0fd01f2 0xbcc35d436b8a96 0x3c166454b88ae 0xeec1de82c8801f)) (q (w 0x127c1b686d68d77 0xb2c1b48388893f 0xdca36bc5bd072e 0x1c661c683890136) (w 0xfca21ac5850869 0xfca2c2c2d30806 0xf9c2c2471b85a6 0x11b4174846a8e3b))) (q (q (w 0xc7c007831c8e3f 0x1c861f38422801f 0x4c2391c0b70719 0xa140984725851e) (w 0x1ca60ec82be8e4f 0xe222bdc5090af5 0xb941fa472b85a6 0xc1c37642e587f6)) (q (w 0xe32396c3e70e42 0x14fc15a472f85b2 0x1cce13585a88e63 0x1cd616282e30e31) (w 0x1cde16282d30e31 0x1ce616184030d25 0x34c06a8091015d 0x10ac1898710815f))))))) (q (q (q (q (q (q (w 0x124c25947118846 0x19ec15884d9045a 0xf5c2b8856b0a8e 0x5c22b8c669065e) (w 0x15c20b8c1290a46 0x14342d945238802 0x153e2a783fe8a1b 0x50a2b8c1d908d9)) (q (w 0x19a61fa83f30042 0x19a239dc2d30719 0xfd437084b90442 0x1cf620582c88443) (w 0x1cba38dc4070e35 0xe04357473f8176 0x1d0e20086e90e83 0x1d16162840b0d5d))) (q (q (w 0x139a3a3c43908d1 0xb2234ac43f0d2a 0x12e23a4c4e7087a 0x9ac158474b849a) (w 0x1d3e13582b28e9b 0x1d4625282390965 0x1d4e16282e90d5d 0x12a23aac3fd07e5)) (q (w 0x1b8409847578416 0x10fc14884e68eb3 0x102411f84b88eb7 0x11ac0ac84b8847f) (w 0x34a3aec437081a 0x1bf4232475f8052 0x1d861f084248dfb 0xa3e14782910261)))) (q (q (q (w 0x1d1a36bc66b0dad 0x1b84334474786a2 0x1d9613585228ec7 0x1b5a3b3c19b09c9) (w 0x19842c146d78d0e 0x117e19a845e8ed3 0x1dae24e81ed091d 0x8823b6c3e70e35)) (q (w 0x101c258476f87ce 0x9c438747718932 0x1dce16a83f28e1f 0x12d23bac1930305) (w 0x18fc1c64777894e 0x1a4196463f85ae 0x1dee03480088ef3 0x10fc271477d80da))) (q (q (w 0x112e22582c88eff 0x19dc31f85790655 0x26c1c6457985aa 0x15e637882d50af2) (w 0x1e0616282cf0e31 0x4c2053c0a70145 0xf023c1c28b050e 0x6ec2844785858a)) (q (w 0xbec19441b98372 0x1b461b686d08f0f 0x1dba1a0c341068d 0xb542d843478802) (w 0x1ab618386ac8b63 0x1dca3b7c3c507b1 0x26c37847898802 0xfe23c5c2d5071a))))) (q (q (q (q (w 0x89425a478d82a6 0x102412784b8844b 0x1e4625284b48f1f 0x19e23c9c3810591) (w 0xaf425c4795880e 0x128625084e28f2f 0x12e23ccc4a30dd1 0x3641cc479b8496)) (q (w 0x7404d80088f3b 0x1e8616b838c8f3f 0x198e1d286630e9d 0x1a923d1c3e70855) (w 0x12fc35146a588a2 0x1e9628586a48d47 0x1e9e1db83b30591 0xcb23aac3e10ea9))) (q (q (w 0x4f41fa47a980de 0x1cce26187328f57 0x3f2393c2890e4d 0x1232049c0f90126) (w 0x174a0f6c1ed093a 0x6b40d547ad8212 0xb5c036832a8f5f 0xb5e3a084b080db)) (q (w 0x1d061c4879f0719 0x1916352816d0c89 0x7ca32ac6550565 0x124424587b1840a) (w 0x6f43d2874e8f67 0xfec0ab81428e9f 0xc4c22747a587e6 0x10ac3ba8422889f)))) (q (q (q (w 0x1ed616a83fa8eeb 0x1e923dbc2d30591 0xc4c1e047b985aa 0x11923ddc4e509c6) (w 0x148428347bd8a0a 0x11fe2c8847e8a43 0x84a3dfc52d0349 0x6d437a47c183ce)) (q (w 0x1f0e16a838c8deb 0x38a26fc4df0ead 0x138a3abc3df0766 0x80c098843f0502) (w 0x28425a81610ca2 0x1f1624c848d0916 0x1f1e21283090855 0x1f262f480650b71))) (q (q (w 0xb223e5c33908c9 0x5e43e386d18da2 0x12d410181310ca2 0x123424580a102c2) (w 0xc7a101c4b1080e 0x13f42b64651866a 0x15fe2bf85168adb 0xdca3e6c4c304d6)) (q (w 0x155418f47cf86f6 0x1136187844c8fa3 0xfea3e9c46b08de 0x10fc21247d587ce) (w 0xcf431047d782ea 0xd44237433d866e 0x1f6e343831e8fb3 0xc723eec43708d5)))))) (q (q (q (q (q (w 0x1adc1e3431d85e6 0x126427147df87ba 0x224188805e8fc3 0x124c381405f8106) (w 0xb0c16283c68113 0x1f8e21785ec8e07 0x1f961c586d90179 0xd4e1a983590591)) (q (w 0xc3c174846706bd 0xc3433c83c088cf 0x11921e0c3810d76 0xb0c1b247e788aa) (w 0xcd41eb436386c6 0x19e426085f286cb 0x1fae0eb81308fd3 0xac06747ed83a2))) (q (q (w 0x1fc626385f08fdf 0x1ce23f9c4070441 0x4c239cc2c506a2 0x11a4237844302a6) (w 0x5540a982be8feb 0x110c0e7871e8fef 0x179c32f87f70262 0x3fc08481130ba6)) (q (w 0x1534283410989a2 0x53c00582cd0402 0x1f419082b50566 0x18d428985590a7e) (w 0x140422d81a90a56 0x192c2f585e90f92 0x1fd419783510682 0x4cc16282db0806)))) (q (q (q (w 0x110c320400b8b72 0x178400585e680fb 0x4240d681c3039e 0xd6c2dc83f90e3e) (w 0x4bc03e82e905c6 0x139a005c443030e 0x11aa084c4e30782 0x61e0ca814f8802)) (q (w 0x110c37984430212 0x2c1a885ea859b 0x2e16682c500fa 0xf6a03ec4cf0f39) (w 0xa642f342cd86a2 0x5541f483f485b7 0x1264206875d0972 0x128c0b043c182c2))) (q (q (w 0x4c425286e88807 0xe6a295c3c10a27 0xd6c164465f85e6 0x13dc21786428e3f) (w 0x123410d84b48c87 0x80a10dc41d0406 0x1362371c3e70dc6 0x17ac1d283350f7a)) (q (w 0xbd418285e907b6 0x17840da84550e42 0xff42f784ff0546 0x130c14d85e704d6) (w 0x1dd23aec29f0bca 0x4fc09e81f3000e 0x124424e86d50262 0xfd209fc3e70916))))) (q (q (q (q (w 0xdc400447758812 0x13d23dec2d90f3b 0x8409f47f58986 0x64c098840907ea) (w 0x60a09fc3e70e42 0xfd4010813d0daa 0x64e1f381310812 0x19a401081ef0011)) (q (w 0x1c4c2ad402187ea 0x17ac07d85bd0ba6 0x241ed809d012a 0x13040f085e90596) (w 0x143ae81f2812b 0x5d42f28021012a 0x64c095819102f2 0xc2418586f30bde))) (q (q (w 0x4fc1788305060e 0x124c16a82c90f8e 0xf9c248849d0936 0x862f987bd05a6) (w 0xf9c01087bd0915 0x10fc32986848043 0x12340f486e50262 0x2561f384990f8a)) (q (w 0x5ec212821b0855 0x2761f380950042 0x101c172821d0971 0x1f1c04e849b0592) (w 0x7a4372813102f6 0x2761f380950042 0xb2420382a10ec5 0x12740f986d50f8e)))) (q (q (q (w 0x1c00183e70936 0x80c04e80950042 0x1eda04ec3e7013a 0xf9c04e859f0f8e) (w 0x64e1ed864a827f 0x127409f817b0eb1 0x254010809d091a 0x1b9c098402187ce)) (q (w 0xc0bf817b0f4a 0x18cc1f383fb02ae 0xf9c1fd87410042 0xe7c27340958042) (w 0x18cc20386d0813b 0xf9c04a87c70042 0x25620382c88043 0x17ca09fc04b01c9))) (q (q (w 0x18520abc5e50986 0x1c020bdc6b90cde 0x7a608885010466 0x81424380a103ed) (w 0xb1416383608143 0xf418b805c83df 0x7de07b80fd09ce 0x754101c1cf0261)) (q (w 0xd2c1ae87c8840b 0x26411387b08437 0x167c1b6838b0916 0x89e1228130843b) (w 0x1f4a184c0210be1 0x5242a7430b881a 0xc5e14f85e48293 0x10ae2dc81130bd5)))))))) (q (q (q (q (q (q (q (w 0x10a2243c43d09cd 0x54017454f861e 0x167e05480d48ab7 0x19322dec4930419) (w 0xe041ee463388b2 0x42c339464d896a 0xe0426f465384d2 0x19be14d85e289bf)) (q (w 0x1a92215c42b0bcd 0x114c2b6467389ee 0x1a8e27b86a28adb 0x19422bac4c10ae9) (w 0x13f41b2465188a6 0x1a9622987ca86cb 0x117a35cc4c30df1 0x13fc3a7445f89fa))) (q (q (w 0x1b56095830a8da3 0x152a26ac4f709a9 0x13a4239454b8996 0x13a627b86fc88e7) (w 0x190a331c3c90cc5 0x1164322464388a2 0x1b96263870e8c8b 0x1d603a800300ed)) (q (w 0x194203bc3bb093d 0xf2c1b2449f8796 0xf2e22b845e86cb 0x152a22fc4ff0de9) (w 0x9c4239454b879a 0x1946280866288e7 0x1f32331c4fb0e65 0x12fc32146e789f6)))) (q (q (q (w 0x191627b86448c87 0x148a37ac5010ec9 0x9a42d445238a02 0x1bf617986b88df3) (w 0x12e217fc30505fd 0x100425947018802 0x15ac33d86a28e1f 0x17ac09285b88ad7)) (q (w 0x108c02681828e27 0x15ec1ff404d884a 0x170419c861c87ff 0x1c403780088af7) (w 0x1c6179841a80df 0xd9220dc37d0951 0x113c214456b8ad6 0x1a8c2828672889f))) (q (q (w 0x17060dc85508a0b 0x12e2352c3fd0d49 0x6dc2dc472185d2 0x1d3e04b80088e67) (w 0x16841cc808909b1 0x13042d986370aca 0x130431b870a8113 0x1c2e01085ec8733)) (q (w 0x102425c475d8be2 0x92c25947638496 0x12d2113c4b3044e 0x103425c476584a2) (w 0x1ede20086688f63 0x116412e47bd8342 0x4c212ec4cd02da 0x92c12287c58886))))) (q (q (q (q (w 0x684334424b8e02 0x1f1e38687008cd3 0x182a257c4af08d5 0x138a262c4c9098a) (w 0x73c257c701095e 0x92e12587c70516 0x3f407b803d00b9 0x1f1e06c85d289c7)) (q (w 0xc723e5c3cd0bd1 0x199c18f431d88ae 0x1efc28b4667834e 0x1f361a7846e8f7f) (w 0xaca3fac4f70fe9 0x2d400447f7836a 0x91c11c80bc8ff3 0x18623fdc0070006))) (q (q (w 0x187a350c6a10b76 0x76a3fec45b08b2 0x66404341db82b2 0xe7c07c419d833a) (w 0x1b6e13986da8fff 0x154201bc03702e5 0x6a20b9c3ad0756 0x4ea01bc1a5006e)) (q (w 0x360d281a7001a 0x1a8a008c0110271 0x150433d8139874a 0x1474006413b8566) (w 0x37c00443ab8a0e 0x1dd609e87749003 0x10a2094c1290869 0xf7a21ac43905ea)))) (q (q (q (w 0xecc1a94439869a 0xd42401c3df07ba 0x91425a48058df6 0xd4c1ef4807893a) (w 0x101620287dc9013 0x125a405c3a700f9 0x1474283437786ee 0x147624c84e4892f)) (q (w 0x203626783a70a19 0x1f32407c3130591 0x4d40f147cd83b2 0x78e0b3816b026e) (w 0x15fe22c816d0afd 0x2046058822d0429 0xf8c23e83770901 0x141c28485190b2a))) (q (q (w 0x146635f864086ef 0xb06160855f0725 0xe4e0c781990851 0x140413581b50275) (w 0x11bc222873c8277 0xd5438f444588da 0x198a222c44508db 0xf6a2afc455036a)) (q (w 0xbcc2c645958e42 0x19e22c6c45b099e 0x48c1ee464186b2 0x1cf616583f88e3f) (w 0x1c1a010c0210d1d 0x66c0c347078926 0x115c2288620830f 0xbb6176802e9027)))))) (q (q (q (q (q (w 0xcf42df83350b89 0x171620483f8867b 0x16a21ccc3a50731 0x91c25a45a9836a) (w 0x132c3164815894a 0x9f4098462d898e 0x194293427d8502 0x115431045278366)) (q (w 0x6d436e481788b6 0x1b741e283648dbb 0x20660da85e6878b 0x15ba40dc3a50be5) (w 0xc0c1cd41e183c2 0xe8c367850d0ac6 0x207602c80f88607 0x207e001800501c9))) (q (q (w 0x3d20cfc263033d 0x128c25a482180b6 0x2076148881c9047 0x24e18c8093027d) (w 0x1d7a09fc24f0f61 0x374004423d847a 0x13fc2d4475f81be 0x209620386ba8b53)) (q (w 0x15ba049c09301f1 0x36a413c4ab03ce 0x604780010a2a 0xff420083cb0bdd) (w 0x1456255830881b7 0x20a6123849d0969 0x20ae26084cb0c5d 0x20b630f842f0c41)))) (q (q (q (w 0x17a2417c0ab01a9 0x42c37c483188b6 0x127438746f98a02 0x20d624e84b29067) (w 0x17c441bc4ab0bc5 0x20ee20487829073 0x182a399c7330bdd 0x12fc308483d8986)) (q (w 0x36c2f9483f899a 0x1eb42dc48418bda 0x17cc32285ee8f5b 0x82c25a48438bca) (w 0x209e2648826908b 0x1792423c5150bc5 0x133c3074849899e 0x4442e544c7898e))) (q (q (w 0x172c08285d28c1f 0x197e265865e820b 0x172a425c2390f21 0x136a087c5b9021e) (w 0xafa416c623105a 0x20f2426c11b039a 0x20f641f862f107e 0x13a41fc3350c75)) (q (w 0xa24426484f860e 0x1de617d8778909b 0x1f6e2b483370fb5 0xb54378837d0e31) (w 0x1dfe145877e90a3 0x75609581d50615 0xafa185c19903b9 0xafa429c1170e4e))))) (q (q (q (q (w 0x10bc2d14855835a 0x111c187819c8b47 0xbac018419d8892 0x1a82018c083010e) (w 0x12ac3e044478342 0xc761e6831c8d43 0x191a3e0c3c91015 0x13342bf464789fe)) (q (w 0x1b7622d86dc8aff 0x194a293c45b0a4d 0x116c33346538a02 0xe6627c83988ccf) (w 0x1bd21e2c4530789 0xf3432f46f58986 0x197e27f86dc879b 0xe62222c1d10889))) (q (q (w 0x13fc1e243998792 0xf2619c8644878b 0x1f236ec7ad0bd5 0x14cc335825b0e0a) (w 0xf260db83c88e0b 0x16e42f483391085 0x202e3e485ed0e66 0x17ba34dc69b06a5)) (q (w 0x1cac164480b9016 0x174c08085b88e57 0x133431241018b96 0x19b41e644cd8c12) (w 0x215e06c83a706ca 0x179a42ac22d10a9 0x20640d248598c1e 0x1dbe3b787e69033)))) (q (q (q (w 0x191a3c3c0690f0d 0x454066485b8a16 0x1c9407b485d814a 0xa401586bb103a) (w 0x42c2e94725814a 0xac042481d8bce 0xdd40fe85c090bf 0x18e4181856f0676)) (q (w 0x36440687c10562 0x14fc13483a70df2 0x7f62d985650c6e 0xc92181c5970d31) (w 0xf342f443258682 0xd3c3c3433b8bda 0x17062c783be8b2f 0x2237cc0470655))) (q (q (w 0xcac02387c18f16 0x1cfc33b82d510c3 0xd2c3e5473f8f96 0x13a2431c73f0c96) (w 0x3fc2f383f907fa 0xa6c18b82290b76 0x17cc1c682a307ba 0xcbc27982d50bde)) (q (w 0x1cfc3e5834d10c6 0x1f3c37842298c96 0x1f3e3e584e98f16 0x10b4131859d0bcd) (w 0x1384272829b0b76 0x19d442880ff0546 0xcbc27984eb0bde 0x1cfc3e5834d10c6))))))) (q (q (q (q (q (q (w 0x8a632587cf0452 0x1f2c2cec6ff01c5 0x8a6114864b0e7e 0x12d400e80c70179) (w 0x21443c587b5071a 0x16ee3e5822905aa 0x1ebc2fd473f87d2 0x108415e85e70e2e)) (q (w 0xfb405e80190d4e 0x12c411680c707fa 0x1e2c2dd838d096a 0x13cc27582d510a2) (w 0x1f2c2f780ff0452 0x1574197834d0e7e 0x1f2c32583db07ba 0x16c417b87c08453))) (q (q (w 0x16740c944eb8cee 0x64e11487cb0c96 0x18fc33b82fb0f81 0x1f2c31f84ea8453) (w 0x1bc2114c7cb0452 0x13ce07184eb86f6 0x192c0c987cb0452 0x8a603283c88327)) (q (w 0x11bc177815b0059 0xfd40a986d482b7 0x12e20a9c7b70802 0x1b8420084a704a2) (w 0x10dc37643c98dd2 0x11be18382fc87eb 0x167640984530c55 0x16c600d80190719)))) (q (q (q (w 0x17bc21784f70df9 0x64c2f485ed0ba6 0x17a42a585ec8b77 0x192e39c87a68bf7) (w 0x1b5619c87d10ce5 0x16fa087c10f0bd5 0x1bf630e86130226 0x1a8a39cc66b0799)) (q (w 0x168420c83cd04ae 0x16cc31b85810aca 0x64c21784f70fea 0xbcc2cc83cc84af) (w 0x2222c0c5ab0cd6 0xf1a044c19303c2 0x1cb41f383130b1e 0x1bec1a886b483c3))) (q (q (w 0x1e9a2ccc1e1078f 0x16662cc864b0e3a 0x192e16182c5077d 0xcdc03287db07ad) (w 0x1274374471d8326 0x184c22b86168e7f 0xc3437d83be8f17 0x170235ac5990d6a)) (q (w 0x170639683e70626 0x20b22ccc5990d6a 0x95a396c61304d6 0x64c288425785e6) (w 0x204c2ce861e8a23 0x1a1c165831c8b3b 0x1a8c1b485a10712 0x22230fc3350a22))))) (q (q (q (q (w 0x17ba044c27101b2 0xdc40f9425784ae 0xedc04a84b083e7 0x95c2f647af8766) (w 0x1674367867b0e5a 0x16641298157073e 0x1e9c2e042578326 0x95c396c76d03c2)) (q (w 0x16640f085ba84af 0xb4c24183f28b77 0x1ebc3d3872b080e 0x16ec1d9c3b3076e) (w 0x53417083fe876f 0x161c33983d30796 0x10bc2c083350ad2 0x184c30c86170c2a))) (q (q (w 0x64c135826d04de 0x9b630f85ee829b 0x105c1e582cb0ea9 0x1a1c2d58691063a) (w 0x10bc19a85a10b4e 0x17b2137c2f30d46 0x5342f585e904da 0x55c1cf83b70b82)) (q (w 0x95c278859904a6 0x26604c821e829b 0x87e27b84fb0c31 0x202a0a6c599029a) (w 0xfac24542578236 0x95c2f0426d8962 0x36a12bc253053a 0x17b4217858d0afa)))) (q (q (q (w 0x17a406dc5ef0bd6 0x1d2c36243cb8962 0x202c09880db039a 0xc3418a85e904a6) (w 0xf2c1c0849d077e 0x1d8c14e85e104ae 0x17ba06dc64b0786 0x170406d42578fc6)) (q (w 0x36e0a68599076e 0x122c246824503e5 0xe220a6c23b096a 0x64c36b41f384da) (w 0x36e06d85f28477 0x1b1a136c42f0b19 0xd641ef43b785e6 0xd6409183de8797))) (q (q (w 0x105e40e85ea86b3 0x122e30e84570c49 0x123605280b3019d 0x17ba161c2c30f09) (w 0x222bec5e9066a 0x13fc158458180ce 0x14fc2008627082e 0x176406c82690e0a)) (q (w 0x94c34584990c2a 0x1e5425845998326 0x17ba2ddc4990b4f 0x17a42e985ed10ae) (w 0x146c11685990802 0x16ec1cf84990962 0x36c2dd841701b6 0x36c24c84b1104a)))))) (q (q (q (q (q (w 0x166424c86e28b33 0xf2a2ccc0db0a36 0xdec1c445c1824a 0xc4c20383eb0592) (w 0x5840a687830fc2 0x94c2cc84990962 0x192430c40db81b6 0x16662048226829b)) (q (w 0x179c2e581030ba5 0x176617985ec8207 0x187e0c983970bd2 0x17921e3c3c70785) (w 0x1a9425846498542 0xbcc24985c30c56 0x19ec348839709b2 0x14fc2a085430cd6))) (q (q (w 0x150e0c982770566 0xacc0f987070a81 0x150e2a1827706d2 0x17742db82f30da9) (w 0x179a2dbc1930bb6 0x1f242f485b70a86 0x17cc10f859d088e 0x174411986008a87)) (q (w 0x16de13b87f70d82 0x13641b4849303e5 0x1504335867b0c3e 0x174c13b85b70a7e) (w 0xa7c2f9821f0bce 0x17842f285430246 0x20ac06d839f0c92 0x87e1e180ff078e)))) (q (q (q (w 0x87c1e3c2990bc9 0xf0c06d864f0fbe 0x2d439741e183c2 0xd40318000843f) (w 0x19ac18f8397079a 0xcdc1eb85690d0e 0x60c982f308ae 0x18aa01ac5ed0b72)) (q (w 0xab43394063866a 0x16ac330858706ca 0x161a156c3350b06 0x5bc33980390e72) (w 0xf942bb85250372 0x9cc15686c70832 0x9bc217833504ea 0x1814306860905e6))) (q (q (w 0x1674303860b0c22 0x166c351416f8342 0x18a43128627076e 0x4f609e85c48373) (w 0x9be24886d903e1 0x9ce16c814107f5 0x11c41cf82a102dd 0xecc35a882b01b6)) (q (w 0xab4282416f83c2 0x17841db81b5066a 0x1844302860d0c12 0x982156c6070c16) (w 0x1f9400380dd030a 0x3ca19bc1310f1e 0x31c06280b31002 0xc5419b812b04a2))))) (q (q (q (q (w 0x12e41c08485077e 0xe2414f83eb03e6 0xab43b5838b0db2 0x7841d9816f07c2) (w 0xcde1cf80db0d6a 0xc8c19082f300c5 0x1fec1c640638326 0x58425a83eb0262)) (q (w 0x2413081770962 0xd42f543238ebe 0xe7c07480850856 0x4bc12840e981ce) (w 0x9840c28161096a 0x2d400a85e901d2 0xc0bd872f0b62 0xc3418a8323053e))) (q (q (w 0xdec2448483077e 0xab4415833706e2 0x7841d9816f07c2 0x3a61cf80db0d6a) (w 0xefc186808b0069 0x12e41c081db02be 0x20ac06d885902c2 0xe7c1f081b902f6)) (q (w 0x17a420480e70f1e 0x4c407780f104c6 0xab4074827f04f6 0x1ad40f083b307c2) (w 0xd60b7839f01b6 0xcd4339823b0b0d 0x18242f082f3036a 0x182c30886050c1a)))) (q (q (q (w 0x1e7413740e78c0e 0x1a1c2c3884081d3 0x5dc027806100c6 0xb2c3af80e90262) (w 0x17ac11087a50dc2 0x17a40f683150b3a 0x18e1cf83b301ce 0xc16c874107f5)) (q (w 0xecc073829f00c6 0xd42c783bf073e 0x78406d83b302de 0xf1c35a846f1056) (w 0x5843b2403581b6 0x18e1bd83810ed6 0x179201ac72d0069 0x41c2dc40db81b6))) (q (q (w 0x12640b040e78ba6 0x18c3dd827d01d3 0xd42dd849901b6 0x1eec140813080c7) (w 0x58412381f306f6 0x36c2dd80630a36 0x36c14c80350932 0x18c3b886ba80c7)) (q (w 0xa7c06d4063806a 0x115c317406380c6 0x1cdc3d340db8c46 0x3c60c983d881df) (w 0xe6a083c19307a9 0x64c1cb416f8326 0x6160c983d682f7 0xe720dcc19307a5))))))))) (q (q (q (q (q (q (q (q (w 0x64c18f41e18326 0x7ce0c9832083db 0x1522110c1930c71 0x64c31b423b8326) (w 0x9f60c9867084df 0x16ba140c1930a2d 0x64c36742ad8326 0xc560c985b285b3)) (q (w 0x3a18fc19309e9 0x64c372400f8326 0xc8e0c986b88643 0x148a19bc1930de9) (w 0x64c33143978326 0xe760c9863a8737 0x1f21d9c1930dcd 0x64c321407d8326))) (q (q (w 0x7a60c981e88787 0x14321e3c1930ca5 0x64c33343cd8326 0xf560c9856e87a7) (w 0x157a1ebc1930afd 0x64c40643d98326 0x10660c987be87f7 0x209a237c1930b51)) (q (w 0x64c2d144858326 0x13660c9876e8923 0x20fa181c1930605 0x64c0fe44f58326) (w 0x7f6206879a8327 0x53a206c2450eed 0x13ec2f3450d8876 0x1bec16645178be6)))) (q (q (q (w 0x126c40745238be2 0x56a234c4b108d2 0x47408c840b059e 0x1004234415b8f4e) (w 0xf7c31f815b0e06 0x201429185f1006a 0x102c33c40358be2 0x1e5a0adc4990962)) (q (w 0x56c01a42cf8802 0x1f201ac5230be2 0x6ac2f0407d8a72 0x102e11684b482b7) (w 0x106a234c5b10f81 0x148e37487010412 0x1782292c05101e9 0xe442a845398542))) (q (q (w 0x8241284543871e 0xbcc0b683d284a3 0x152615185e087a7 0x1a1c0f9455f8fee) (w 0x2e42fa456f8a7e 0xdae1ba836a8173 0x28205dc0bb0f41 0x28625a822b053e)) (q (w 0x8ae19883a30309 0x6921bac3a7078d 0x8b438043c7828e 0x1bcc0cc86c88aff) (w 0x5460a883fe8b07 0xf7a1d5c3c70755 0x19ec16c43c781fe 0x10f621e842887ff))))) (q (q (q (q (w 0x10f22c7c2770fed 0x115423742f585ea 0xb9609982e4887b 0x1392237c55503d9) (w 0x155625284b5040e 0x179a25dc2470975 0x1cda2cdc5ef09fe 0x15242ff45a380c6)) (q (w 0xd461a886f28b53 0xb3426e865b0591 0xec436942cd8882 0x145c2cd86650946) (w 0x145c2cd8665059a 0xd463cc8350859b 0x166c3328517059a 0x198404e8184859b))) (q (q (w 0x70c2fb86990a8a 0xcbc2df861d0dfa 0x11140c38351029e 0x184c09884430b06) (w 0x12941e08799059a 0x276380822d0dd2 0x2741a085830261 0x1ba43cc83c1094a)) (q (w 0xd461378730813b 0xc0a084c4370211 0xc1437643b1821a 0x6d438b44238846) (w 0x1a4418f4437902e 0x13760de84628883 0xb62044c3a90111 0x1c24140447f88fe)))) (q (q (q (w 0x166e359831e8a2f 0x3d22d7c3a5020d 0x91441a45b1814a 0x12c412884b88b67) (w 0x13dc13785ac84a3 0x19e22d6c4bf085e 0x3c22dbc71f06b2 0xe9c0b745c5866a)) (q (w 0xe9e2ac831482df 0x115c26582f30b35 0x12fc22c826e8b37 0xffe1ff84da897f) (w 0xf322e8c45b0e39 0x5ba2edc4f9075e 0x132413740d981b2 0x13d622984f482df))) (q (q (w 0xffe13584c307fd 0x1fc00980cb0059 0xbbc1fc832b02aa 0x101c16883df0972) (w 0xb60da81a48027 0x109203fc50b0cbd 0x4c2065c4e70322 0x6963ad88150f1e)) (q (w 0xb461ee82bd0b29 0x1fda237c46f08c5 0x4543f7407f80fe 0x142e11684b88987) (w 0x12c22cac1610261 0x37407945dd87fa 0x17bc27e85ea8beb 0x17fe42c85ea8bef)))))) (q (q (q (q (q (w 0x17bc2f9825708c1 0x153e182854e8c03 0x135230ec37d06e5 0x187425a44d58afa) (w 0x18de40d85ea8c3f 0x105c21580df0a49 0x15ec313463981fe 0x20c215433d867a)) (q (w 0xbec1f4457b81fe 0xc231dc7b50d4e 0x1112018c00300a6 0x20142c140538df6) (w 0xb7e16f81508c87 0xcaa11cc2391065 0x3d2324c32d060a 0x1be4192464b81ae))) (q (q (w 0x1bc41b683258682 0x92415f464f85aa 0x39c2f341d383a6 0x194e26585ec81cf) (w 0x27232dc2c70e8d 0xb3c166409d8496 0x4e1a28012859f 0x1d32090c12103a5)) (q (w 0x13fc3fb41d389f6 0x13e627c85ae8cc7 0x171206cc4cf01b1 0x132c03844cf89fa) (w 0x163e27f858e80e3 0x1362018c12b0061 0x13dc28844d989fa 0x1fe280807e8a23)))) (q (q (q (w 0x1242237c45308dd 0x13fc38b449189ee 0x157e27f855e8b5f 0x2222e2c68d0c01) (w 0x13fc21b40898982 0x42e0858192886f 0xaca000c4cb0001 0x1c20c9c2a7059a)) (q (w 0x1154016407188ae 0xa9e27d83fe805b 0x1242159c4510b59 0x13f427a43ff88a2) (w 0x132e22a88188923 0x4c2085c5010215 0x113227ac2490486 0x14e0a786c900a6))) (q (q (w 0xf72226c4830711 0x35c3ff44fb823e 0xbf227ec1e102f6 0x10c01842fd860a) (w 0x26604c848e8063 0x394070803d01f9 0x17cc32885e681c3 0x1d9c27043058bca)) (q (w 0xbbe1778348891f 0x1ca072c04301c9 0x105a039c005000e 0xd921a4c0ff01f2) (w 0x66c37544ff8ed2 0x5b403845018a3a 0x1c62f485e50e16 0x179c2f781bd0b71))))) (q (q (q (q (w 0x2172182c3050b5b 0x2cc05146018166 0x175413b86108147 0x39407d45d58bbe) (w 0x38407b403b8076 0x4c3c983da81c3 0x10041a5865b0dd2 0x186419a86128027)) (q (w 0x3ee19a860c81ef 0x41c078833302e5 0xe40c4817081e3 0xe2a01cc25b04b2) (w 0x17d2083c6d90e9e 0x1be433b4173814a 0xb54378837b01c6 0xcac18386a88313))) (q (q (w 0x11a2194c0e30652 0xca20c4c0630312 0x626031818909d6 0xe341c583ef0141) (w 0xc5a050c0b70482 0x14cc335867b0642 0x40c2af853f0a82 0x1d0c2f782d70142)) (q (w 0x9dc16681890be2 0x1e9c2e9829b0bce 0xeda18bc6790be6 0x13dc2f485fb08ee) (w 0xb6429b84e90bda 0xe7c2f6868d07fe 0x62441c85f10fd2 0x17cc2f784f7062e)))) (q (q (q (w 0x38c33b43298cf2 0xede378837b0d5a 0xc842f2827705b5 0x16842f882d90ac6) (w 0x1fa4140850f04de 0x20e433c85f309ee 0x1e9c2e983170312 0x6d410882ae85b7)) (q (w 0x120414c85e70996 0x10a41f085e102ca 0x5ec178871102fa 0x1644296853f0bc6) (w 0xb642b183210bca 0x1e9c2e982810a1e 0xb6c26d842d0be2 0xedc340826f0b42))) (q (q (w 0xc5c0c488390652 0x17cc2f784f70fd2 0xe2a0bec39f0cf2 0xda423c84b51022) (w 0xb6c33e849302fa 0x9bc14085a10a62 0x1fa41cf83b70d02 0x62441c85f10bc6)) (q (w 0x17cc2f784f7062e 0x19e40c487430cf2 0xabe17981ec82fb 0x101216dc0470631) (w 0xce426e4317838e 0xca60da84628643 0xede31f88610ced 0x1b22065c43f0195))))))) (q (q (q (q (q (q (w 0x1c521f7c14f061e 0x3a628e851b01d2 0x3a2101c1d50405 0xd2c22340e98a02) (w 0x58c17643ff869a 0x101617d87a885db 0x195a23bc7c105aa 0x11043f341098212)) (q (w 0xe0c164447988aa 0x18a2240c721096a 0x1376304862707b2 0x1a7208ec11d1005) (w 0x6b40cf44e98032 0x13620cfc2b50562 0x123c14944d9836a 0xa7c424429389ca))) (q (q (w 0x14de34d83de89d7 0x157e20b80e701fe 0x3fc05b853701cd 0x14de14d8103082e) (w 0x16460da845506a1 0x10a20efc12d03bd 0x20ec11345df8876 0x17cc1e185ee8beb)) (q (w 0x17bc36885e68787 0xcbc1ed833c8bf7 0x170c0de8616867b 0xb8c22685848b87) (w 0xb243b686930592 0xfbc37d86e90d12 0x73c15243ef8802 0x1cfc0ac81310386)))) (q (q (q (w 0x17c410783ef0e02 0x1616129844d8956 0x18a309c6490591 0x1bfc1a046178af2) (w 0x12d230bc0630c2e 0xdb424d838b0132 0x184e16a86128133 0x1f3230cc66d02f5)) (q (w 0xccc2a846298802 0x150c110839d0742 0x88618a86610456 0xcce0d8823706a1) (w 0xe7622983350bb5 0xa522a8c15d0f19 0xe9c18e45db830e 0x16ec07443a788ae))) (q (q (w 0xc3439a83608c93 0x19963ea85f08caf 0xe861d083a30cfd 0x173a1d1c0990591) (w 0x68c12c45cf8c1e 0x17c20d1c1e70d42 0x11c43a1451b8a36 0xd61ee80350c1f)) (q (w 0xba417186890e31 0x18c3a146678cf2 0x17cc27b85ee8cdb 0x192632485f089ef) (w 0x10040a985b307d1 0xfbc1f446718536 0xa6c0a986710406 0xb3412581a1059a))))) (q (q (q (q (w 0x17da338c4f70407 0x16ec28e46738406 0x19e40d087f28b77 0xb4436f844a8cff) (w 0x16ec1f4867f09ce 0x80e10182cd0ce6 0x4941ef864107b9 0x12642cc813085a3)) (q (w 0x16641f487588b33 0xb3410182870516 0x193440442038ce2 0x199c1ee4287849a) (w 0xb4433a81ef07be 0x7be16684f707be 0xb340f7824b0069 0x7be0e7850c806b))) (q (q (w 0x1e5c20386790e91 0xd415e82b91046 0xb3c27b82cd0406 0x7bc1014035806a) (w 0x1d1416441ef859a 0xae61258807081a 0x7f415c81ef0261 0x100435741ef859a)) (q (w 0x92c0f782c7068e 0x17dc10181a1059a 0x1ca40874035806a 0xd432e41ef81fe) (w 0x18c38f4035859a 0x40c07380ff0872 0x173c2e64203882e 0x179408685fa8573)))) (q (q (q (w 0x172c2f385f30b72 0x114c2208464859b 0x156c06842cf806a 0x4b42cf80a905d6) (w 0x16e408685ca868f 0x79c1178038821b 0x19c36640398296 0x10360e687c88297)) (q (w 0x4c221cc6850be1 0x20e42068763100e 0x9c42f944418536 0x95a27bc5d305a2) (w 0x11f42f983e1009a 0x10b42598493094a 0x15f423c846307fa 0xab42c981a10bde))) (q (q (w 0x17ac01a88171092 0x79c1228803009b 0x17940b785870bc6 0xd414d88170532) (w 0xf5427b804c8967 0x5bc2c385e303ce 0x205c14c88490bca 0xd4259829b048a)) (q (w 0xa642f284b30f8e 0x9161228790809b 0x9142f984bd0739 0x3fc2f485ef0ba6) (w 0x13409285eb0236 0x110420681ad03b2 0x17c2026c7c90be2 0xf9c2f8411b893a)))))) (q (q (q (q (q (w 0x91623884a8824b 0xfa20f8c1f10be1 0x12242f8439d88e2 0xf9e24185f087ab) (w 0x7d215ac0350569 0x11c41b941f588e2 0xfa624c85f086e7 0x17c21b6c36d0be1)) (q (w 0xd4231437186e2 0x118e01a84da881b 0x135a230c03508c1 0xd40c24483806a) (w 0x6e601a81b8830b 0x17c20fcc47103f1 0xd415844898936 0x119601a84648563))) (q (q (w 0x159a24cc0350cf9 0x11c4357449b88e2 0x8ee01a823a893b 0x1c62254c6eb0be1) (w 0x1bec2f844b388e2 0x9be01a826e897b 0x17c213ec03504f9 0xd4140407780ee)) (q (w 0xab601a82ac8503 0xc5216cc03505b1 0xd418f4315806a 0x135e01a854a863f) (w 0x1cda191c0350645 0x11c43a944db88e2 0x152e238873489ef 0xb5a2adc4710f01)))) (q (q (q (w 0x11c426f42d788e2 0x159e01a87e689bf 0x17c21e6c0350799 0x8742f845998fc2) (w 0x16ee3d985f0843b 0x17c21ebc03507ad 0xd41fd451d8a3a 0x17363d185f087f7)) (q (w 0x17c220cc0350831 0xd429340218042 0x121601a84848a4f 0xc0a2e7c47110a1) (w 0x11c42634303806a 0x174601a85d0898f 0x222031c0630be1 0x2044c5f1006a))) (q (q (w 0x11c42914001806a 0x8ae01a822a8a47 0x17c21a8c03506a1 0xd41d845f78d12) (w 0x106e238841a8763 0x17c2237c03508dd 0xd42cd45b38b66 0x5be01a816e8b37)) (q (w 0x17c225fc035097d 0x14c2f842398472 0x17ee238861e80a7 0x17c230fc6430be1) (w 0xd42e246418c9e 0x190e23887f08b8b 0x11fa316c4710c59 0x11c431d447f806a))))) (q (q (q (q (w 0x1876238861c8c77 0x17c20c4c1890be1 0x1c42f845018a02 0x145e01a851680e3) (w 0x3c2190c0350641 0x185c2f840f1806a 0xcce01a83328c2f 0x8822c8c0350b21)) (q (w 0xd423c4221806a 0x193640285f088f3 0x17c2074c0e90be1 0xd419440998132) (w 0x67e01a819e8653 0x19521f7c3ef0be1 0x11c4077464f806a 0xd601a83a681df))) (q (q (w 0x17c21d3c4710cad 0x12842f843a38746 0x80e10185f08943 0x1322f8c8290be1) (w 0x137430a404d88e2 0x90405084b888e3 0xe2c1b7849c8483 0x7140e0813089bb)) (q (w 0x1f603e85748383 0x71630384570c15 0x11822bac4590bc1 0x8ea16fc40d05be) (w 0xebc1cb440d83ce 0x11b40ed427784ee 0x200a0edc083010a 0x65414a439781fe)))) (q (q (q (w 0x10bc179846e852b 0x47c3ab84fa885f 0x11be3ab83dc88c3 0x120e2a0867b0905) (w 0x13ee1d284c10799 0x1eda2a0c6170a01 0x182e095814f0386 0x1664107875b073a)) (q (w 0xbfa30bc2910886 0x14641c981430006 0x182c35d81c3073a 0x27418d8583029e) (w 0x110c2cc812b041e 0xb0a04ec6170522 0xe7408484e706ae 0x182c20086f3030e))) (q (q (w 0x150404e820f0886 0x8540088212813b 0x74402c808a8023 0x61e12584168213) (w 0x11b401581090a55 0xb2407f842b0bfe 0x92c0c383bb077a 0x84c42a84188213)) (q (w 0x14c432e816d05ca 0xe7425581e70502 0xa3414d85e301fe 0x194c1dd83bd0592) (w 0x61e2f681090d1a 0x17940c384070bed 0xa641dd83bd0592 0xb2416984b2830f)))))))) (q (q (q (q (q (q (q (w 0xef41dd81870612 0x61e1dc85ff0772 0x3fc0be83cb0201 0x4142f541d1830e) (w 0x61e0c381d10427 0x74636e84db0cf1 0x61c10ac35902f9 0x93415f418783a2)) (q (w 0x1832148c1cd03a3 0x181c38082c388a6 0x86410b81e7045a 0x8661238130842f) (w 0x332172c26706ed 0x8240984027804e 0x70c38086e905ff 0x168424c41c3838e))) (q (q (w 0x1754355861a838f 0x1a8c33d82d88637 0xe7c1b2435788a2 0xee63bd842a8727) (w 0xeee11185cf0969 0x190418282230a35 0x19dc19783bb053e 0x16e414d85e70226)) (q (w 0x26c00c8009008e 0x88e07185788227 0x179c27585910a91 0x16ba182c5ef0536) (w 0x102c18284f10bba 0xcbc1a6810d0b5a 0xdec2ae85ef0af2 0xa6c2f3822306fa)))) (q (q (q (w 0x89431d4223816e 0x15e4374836700d2 0xb14163836d06fa 0x26c05d80090446) (w 0xb1630c8184844b 0x17da182c3430af1 0x18f4166857905d2 0xdcc2f6829f060a)) (q (w 0x17ac17b82fb0592 0xc9405b829b0446 0x26c05d8009044a 0x44c35342cd870e) (w 0x44e16682230bd6 0x88e0348343064d 0x2411282cd0226 0x2ee04d80bb070e))) (q (q (w 0x44e020804b01e9 0x181208ac1150a49 0xb12112c31b0baa 0x13a4196832f05e2) (w 0x1e9200fc019003e 0x2ec05a8477024a 0x7433242c5870e 0x2ec04d82c5017a)) (q (w 0x206c00f401d870e 0x1874374401f8bd6 0xb1434b8578858b 0xe1c00e809b0966) (w 0xb3605a87c0858b 0x743218369003d 0x26c05d82cd017a 0x1ed420e84e0803f))))) (q (q (q (q (w 0x2f400c832d003e 0x26c30e80bb059a 0xe1c00e84b306f6 0xa3402f401f8f3e) (w 0x643bf84e5056e 0x3fc05e85ff002a 0x26c3fc40158ff2 0xade22a865c80bf)) (q (w 0x12ac2f985ef0d7a 0x6419682f10bfe 0x17c05e806d069e 0x18741bd82c5002a) (w 0x7c05d85e30136 0xda400e83870966 0xe1c16287790bd6 0x11a435f8612802b))) (q (q (w 0x661c383b70f3e 0xba43b983e70961 0x12da00ec36d0c26 0x7e0a183ed02aa) (w 0x210c351826304c1 0x12a433d881b0be6 0x1194187830d0b12 0xfe435f83fd0592)) (q (w 0x1ccc1ea83e7003e 0x1bc02285e10f72 0xc00e80610086 0xd0c34685ef0032) (w 0x2ec04d836d0682 0xcbc2f580150bda 0xf0a00cc387076e 0x156c19785ed0896)))) (q (q (q (w 0xfcc1fe8789058e 0x12cc1ce883706f6 0xe1c05d83b70032 0x44c20b4015802a) (w 0x217c164401981fe 0x1a411182f70082 0xd04274401d8686 0xc9c2b98300803f)) (q (w 0xcfc18086a68083 0x541c384690082 0x77c2a887648083 0x1ed4210829d0356) (w 0xdf41a5834d065a 0x17ba02fc32b01c6 0xffc2f184ab08f2 0x12d41a5832f057a))) (q (q (w 0xfe41fe864307ba 0x1f0405a805f0bc2 0x38c356836d06fa 0x11a4195832d068a) (w 0xe1c05d879f0082 0x31c1ee4041802a 0x38c1b6837b0bf6 0xc05e80150af2)) (q (w 0x5604d80bb0082 0x1d2c05e40418de2 0x58c02fc29b0006 0x1be1b9806280d3) (w 0x3cc02882ed0e95 0x2f408b80690e4e 0x13d2034c29b0006 0x45c03480d503ca)))))) (q (q (q (q (q (w 0x1a614d8003017a 0xb2204dc52d0501 0x3e402783070b46 0x1540c7884d00ea) (w 0x1d608b82bf037e 0x15e02b884f01f1 0x4c405dc15d0e95 0x10408b82bf00ea)) (q (w 0x1a405580a9018a 0x1a614d8003017a 0x1a603487630e4d 0x13d406a81630e95) (w 0x45c144872701d6 0x92405d82be80eb 0x79c2f240bb822e 0x38403186430476))) (q (q (w 0x38e058822d018a 0x252075c8170cb9 0x2ac1ee83630632 0x17c17680d501da) (w 0x38c15f830b007a 0xa7408b80eb0bc6 0x10403a804b0176 0xc05e806901be)) (q (w 0x167c098405f8536 0x45c15f884d0102 0x32415d8082812b 0x9bc2c385c48193) (w 0xff432e81ad102e 0xb24189874b0852 0x55c0fc820d0702 0xac07086bb00c6)))) (q (q (q (w 0x25409880850152 0x17c06482bf109a 0x2ec01e8043022e 0x12c06f804900ea) (w 0xc05e804100d2 0x101c1d140438536 0x21341b1874b0632 0xf7405481310332)) (q (w 0x19bc255806301c2 0x2f202fc117057e 0x17c14d8003049a 0xf403a80bb0086) (w 0x2f4034804b01be 0xf6020829b0006 0x12ac09884010b65 0x45c15f866f039e))) (q (q (w 0x1ec2021c24d0e4e 0x10e021805f8492 0x12e400182ed0b3d 0x214c0ec81cf0262) (w 0x38c2f14069822e 0x12c02485df0ffa 0x13d414c805501e6 0x17c3938069018a)) (q (w 0xf414e85e10086 0xc05e81170082 0x190c206403d8536 0x10e36d82b08083) (w 0x1f0a025c5750eb9 0x94200ac6f1002a 0x18c0744055880e 0x40c08e810c80bf))))) (q (q (q (q (w 0xdbc05340698bfe 0xefc1bd838a80eb 0x29e08685e6812b 0xccc0d781ff0a11) (w 0x7a4110823b0a2e 0xd205dc1110466 0x2f61e883a105ba 0x342062c3430f0d)) (q (w 0x29408c848d02be 0x26e04d86328193 0x38e2f0862b0bf2 0x32401782eb07bd) (w 0xdc405140c9891a 0x3ae00a80628147 0xaba01ec0070079 0x114c19040ed88ae))) (q (q (w 0x44622e8436821b 0x174a01dc0070075 0x44e2f385f30b1e 0x45e0d98065034d) (w 0x2fc1e7829d0bfd 0x17a431485ee8287 0x116c05f85ff021e 0xf3c0a185e108aa)) (q (w 0x57e126810e8287 0x10d404b805d01e5 0x34401e81830012 0xafc0e782050152) (w 0x43c14c80ff02be 0x17b42f0845b0bd2 0x176393829d0aea 0x138c1c0801f01a1)))) (q (q (q (w 0x60c054820d086a 0xc15f81cf040a 0x17400281f9049a 0x17a408780ff0e4e) (w 0x17842ba85ed08b6 0xa74025829b0532 0x178422a85ef03fa 0xe3d683cf053a)) (q (w 0x16ea002c3cf0856 0x1b4004401f824a 0x8a02ec597069e 0x240128141016a) (w 0x50c15c82d5080a 0x17bc22a85e1079e 0x143be800500ba 0x9603585808047))) (q (q (w 0x9ac12d853b08c5 0x17942f9881b03ce 0x107402780d70bce 0xfb423587dd085a) (w 0x6ac15084ef024a 0x1440bf82a30bc6 0x17840e58025103a 0x114c2f7800508b6)) (q (w 0xfca02ec0230bd2 0x21c02e842308ce 0x9407f881d00a2 0x178422985ef0396) (w 0xf3c01185e908b6 0x14bc10b405d800a 0x98c05885f308c6 0x3cc216839f012a))))))) (q (q (q (q (q (q (w 0x1a7c21183f5022a 0x2ac02e83f1043a 0x178c099835508da 0x14415181ab010e) (w 0x13bc07f800902fe 0x20740a182b909e2 0x17bc0e580250542 0x116c2f0800508a6)) (q (w 0x1761e780230bd2 0x17a422d85e104e6 0x107c0a7406b8046 0x1740a081ab00d6) (w 0x17842f781cb004a 0x8c2f4845b08a6 0x93c06a4005800a 0x4fc25381308047))) (q (q (w 0xb8416040258dd2 0xd4435882ce80bb 0x804170815080d7 0x15a40c982b5099e) (w 0x824374406d8a7e 0x12ac02040978e02 0xff439e81f28083 0x49618a84790ab2)) (q (w 0x11e43ae84410c89 0x146c2d985f307fa 0x17bc0d681310e1a 0x6a409981248283) (w 0x134140852d024b 0x17bc2be81410956 0x4c415f81ef035a 0x50c14d85e30e4e)))) (q (q (q (w 0x179442480150bd2 0xf3c082865d0532 0x1363b1870d01fe 0x26604c80630159) (w 0x2b4018837f020d 0x6e41cf80f901fa 0x30439d86c5065e 0x5bc02085690162)) (q (w 0x213411680990956 0x4ac1448059039a 0xa642f2804d025e 0x50c00a810f020a) (w 0xf3c14d85e301fe 0x19b41d340318b96 0x47401885ea809b 0xf742e0817c8063))) (q (q (w 0xc410980ff0133 0x118407780628063 0xc40878101015b 0x3fc018810f07ba) (w 0x2b605683dc8063 0x1adc38184f306c1 0x2b41ee818707be 0x196402640c181fe)) (q (w 0xf7c05680c1030e 0xf72026c0ff07ba 0xa1c07f804d01d6 0x22026c0ff0062) (w 0x30605a80ad807a 0x34a075c1b90bd5 0xa412486010182 0xc2080c0ff0062))))) (q (q (q (q (w 0x40439380ff03a2 0x41e05a85a4820b 0x43e05480b301a1 0x43c004803d01a1) (w 0x4c412180a9020e 0x73408080ff0062 0xa44098403d820a 0x40601880ff0242)) (q (w 0xe22082c24d0061 0x1d2c25a83eb0836 0x19741eb85ed084a 0x12a083c4ab03ce) (w 0x124c26a404b853a 0x95c25a801507fa 0x211c2c2874b0bde 0xebc083804b0112))) (q (q (w 0x66c2f981570bca 0x178c14582790322 0x40413180310536 0xf42e9804d0bd6) (w 0x128c057404b820a 0xa414c829702c2 0x3fc082804b0262 0x12e080803d0062)) (q (w 0x764057c845057d 0xc4025824301fe 0x90c07f80ae8203 0x71a057c0310096) (w 0x17c424984ab02de 0x178c13883af096a 0x115401882430536 0x17ca082c04d0bd6)))) (q (q (q (w 0x174c2f28105102a 0x12c05781c90bc2 0xf408085ef0062 0x1342f5403d8532) (w 0x11f40fc85bc8097 0x15dc28183e3011a 0x4dc0f185090a0e 0x5ac0b3875d026a)) (q (w 0x164c0d386330352 0x161414082ad0a5a 0x2360fd85e30bca 0x18fc056c0b30159) (w 0x2a4121834701a2 0x7da057c5e10f92 0x2bc04681570212 0x77414c804b0006))) (q (q (w 0x4bc096829b0bc2 0xa1415f81ad0152 0x90c026803d0dba 0xe14e80ff0062) (w 0x2d427a80270261 0x1b740568030804f 0x342025c04d007a 0xb9c1c6408d8492)) (q (w 0x2b4046802e815b 0x12c01e803101fe 0xbc12680cc805f 0xbe01880ff0096) (w 0x65c0798299103d 0x3fc00180270512 0xbc026803d0dba 0x9c14481d10062)))))) (q (q (q (q (q (w 0x1b7401880ff005e 0xe001804d007a 0x34c1c6801705d9 0x3fc126874b0182) (w 0x1b740188003014a 0x1822001c04d007a 0x5e31284cd0136 0x3fc0818803014d)) (q (w 0x17fa013c21f0006 0x9e0018027043e 0x45407c80a90529 0x152c3d3402f80a2) (w 0xc623783dd00c6 0xc07f88030205 0x12e3e38484807b 0x14dc2f185e50d02))) (q (q (w 0x16dc1cb8203044a 0xf61ae8003007a 0x10624282ab0081 0xf407380ff0061) (w 0x18dc0bd403d8006 0xc7417985570ac6 0xc442d88372809b 0x22046c2c7061a)) (q (w 0x25405c80ab022a 0x9c07f808d0592 0x17fc05b842b082e 0x148c1af40958006) (w 0x25404f8373058e 0x134402685ed0612 0xb8c16585e9065e 0xd7a04ac369007a)))) (q (q (q (w 0xdcc30e82c70b16 0x123404f87248137 0x2b604d8308814f 0x155c2b1828f09f9) (w 0x2b42f6831d05e6 0x1aec053800900a2 0xda411e80950be6 0x10ac20b832f01fe)) (q (w 0xb8c01382cb0bd2 0xc01e85ff016e 0xf42ff80b70716 0x10ec01240958006) (w 0x29e18782c906be 0x11b430780ab0229 0x114061857a815b 0xc342a78115005e))) (q (q (w 0x108c24d80ad06be 0x105c02885ff01fe 0xe1c004801f0856 0x9c04a80a70166) (w 0xf400185ff05c6 0x23404f8372803f 0xc24291835f058e 0x17fc07f801f0716)) (q (w 0xf400182e3082e 0xbcc36585ea803f 0xe5435185ee811b 0x16142b1867b011a) (w 0xc7401a804d0aae 0x17cc135801f0bda 0xf42f485e5065e 0x7e04a85e30596))))) (q (q (q (q (w 0x692026c4ab01d1 0xd42f685ff0d76 0x178c20b86bb009a 0x17a419782cb012a) (w 0xf4171801f0006 0xdec04d8522803f 0x189c236835b06da 0x115c2f680050712)) (q (w 0x10ac00f85e908a6 0xe22046c003007a 0x192c020409586da 0xe341c480b106f6) (w 0x26e055809501fe 0x17fc39185e308da 0xc215841700a2 0x2043fd859e814f))) (q (q (w 0x10e42f640818382 0x35c02481e105e6 0x30c1af80f5061e 0x19c04080830056) (w 0x1442f485ff01fe 0x172033c42b082e 0xb3c075843306f2 0x18dc32f8399036a)) (q (w 0x19c2f085eb0bde 0x159407485f304d6 0x9bc18a85690b0e 0x17fc05f85e9065e) (w 0x9c004808d014e 0x12cc1b4838d0bca 0xc01e838900de 0x14443ae405d803e)))) (q (q (q (w 0x17cc13585ef0c6e 0x12cc037805d009a 0x17fc39185e30bd2 0x9c004808d014e) (w 0xf41c483690bca 0x23404d801f0006 0x105c013800900a2 0x1c8c2f185e50856)) (q (w 0xc01e85ff003e 0x174059838c80bb 0xc01e85ff003e 0x179a00fc0030bce) (w 0x5400f403d8006 0xb2404f8820803f 0x2cc05286f70716 0x214072802e80bb))) (q (q (w 0x1372017c0510116 0x135c2f6842707d6 0x1e415185e30956 0x4c414a8191010e) (w 0xda404f80f3040e 0xe2c1c680d10052 0x7c01380ff091a 0x17a405280b3000e)) (q (w 0xc1c00a80630006 0x1aec164805b0626 0x130c02e839f0dee 0x17605280b301fe) (w 0x3fc02e80c90855 0x157c05980270006 0xf1a02ec0030166 0x143474067803e)))))))))) (q (q (q (q (w 0x6d40dd8170800b 0xb3c1d9818d092a 0x79c153839906ae 0xff405085e3106e) (w 0x15f4135839f05ae 0x17ac002860f0bde 0x2401985e90bca 0x1aec2f9802700ba)) (q (w 0x105c00a806309b6 0xc2f3800300ce 0xe2c0558372800b 0x10413180b101fa) (w 0xe2a019c0ff090a 0xa3c1b9802f0186 0x35c08a80f90156 0x9042f1803d0066))) (q (q (w 0x179400f80ff0f1e 0x9c02e800900a2 0x114c002842b082e 0xc03385e90bde) (w 0xbfc3804033802a 0xcc3748583027e 0x158404a4033803e 0x9740e585e08083)) (q (w 0xb2418c842d033a 0x82c10380d10082 0x17b4147813105e6 0x1734014802b032a) (w 0x1241318085010e 0x6407080d701ca 0x179400f80ff01ea 0x2402880150bd2)))) (q (q (w 0x10ac20b802700ba 0xcc002800300ce 0x5c19a83d28033 0x75c22d85ed01c6) (w 0x13414785e10b9a 0x7040308047008a 0x22c042802f035a 0x3fc05b80c30bc6)) (q (w 0x542f485e5003e 0x9c02e800900a2 0x2a401980050856 0xc03384170032) (w 0x2f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,264948488252753759407003893777),(1,1581089),(2,995397782498918433),(5,16980517037),(6,747804643834638278270824824872),(7,100957333710397539493691464),(8,767611684758361278896310435880),(9,132506923573455),(10,207),(11,6973707013515675385889),(12,837753653263548449),(14,64080706283422559432220811),(15,114911448350753),(16,13825359983),(17,761196308224704648),(18,132505446744217),(19,1105953),(22,11142342363015744405542),(24,123709085188253),(26,4501537037570401755206),(27,6126025545815589565057008316809254),(28,427414925912373997432589333134469683879982),(29,66497856892332171687223435),(30,524321),(31,6494024117452704669832),(33,123624471534788698534379552),(37,5755902125431694254135),(41,9298244509314483101810),(42,905329090432925848),(43,507612241893141447603477659787),(46,837753653196439585),(47,16980230258),(49,14832746610),(51,123707541372961),(52,105563317346337),(53,2474746159650988189607336398422048),(54,8356632562891248499662818132721696),(56,13356370553151186288687),(57,113259563843727),(58,7859114700806605160595),(59,1139527814250438770),(62,4612100394677042561053),(63,279807093454649707523289243680),(68,4612217505862962864157),(73,4787193422950786419182440184782988),(75,1974453),(76,123708011446417),(78,139104395567159),(81,6567734528705788272754),(93,20273120532429325967680726541833281558),(94,960678347076866879399687561295),(98,1058462474557333643),(101,1139539913509404845),(108,1558298802350678045),(109,1135035762783256687),(114,102264984453263),(115,105563586428961),(118,1504261104783187982),(119,123709890470003),(120,123323420671523352985853984),(123,8855365002463449587776),(125,8855274878243026100282),(133,302093037066771028584086069277),(134,13577312604387052888081),(136,510065452177263877572287389728),(137,96723363592960381536296992),(139,91277958020420826636304401),(141,16443154546),(142,15100780689),(146,50180831587040225190308323860840570894),(148,33853944816841031007174696),(156,14020088508102268952636),(157,309519165923789298674753200160),(158,13288988841),(164,472924145463132199),(165,61057211016662830317445259),(166,8855301932278463569979),(167,16175169712),(169,9298244509317838848174),(173,792727004046802990),(185,56826413324833400894414988),(189,1558312547454173258),(190,15101305032),(194,1585320401323032608),(196,15101304946),(201,1441187618913386528),(207,792352958149339777467081490464),(209,52178486683627208446127590441239322671),(225,16174686383),(226,1053955574985515066),(233,11806479192865622130720),(234,1135039612953567401),(237,35228436569034580907816840072040382600),(240,1558312546783019034),(244,302093036956031999753815719961),(246,12322920481182758551566),(248,842271545871089778),(249,12322920481182758518798),(250,819754100241612915),(254,16174817449),(258,132504104632497),(266,123709890437265),(268,101716369670297),(269,1085491219280551951),(274,1135012671697158205),(275,134155989426348),(276,37783101309046414865981457),(277,1585320400450592800),(284,132503433551986),(287,1499305),(288,1499289),(290,1135041810500321395),(293,16980517057),(296,1044940678881411224),(299,131957099831405),(310,109412398870107954765848623),(311,227057339383918),(315,72842392867292320379437085),(318,4612208499211584888861),(320,237502699847790),(327,139100905865373),(329,76473561092630749182853276),(330,9298023808194401697969),(339,37783285790013895976951867),(342,230905630081134),(344,1441187618913452064),(345,4612217506962676211772),(346,1441187618644951072),(347,12952936559),(353,1080966172600033338),(360,139103321989265),(363,138554036166771),(364,228706606825582),(365,71334740861516985543000203),(367,911158025127214111915369693228),(370,4125806662055278611473431641347048979088949288),(375,4787223137138765071650748412035208),(378,1139539912234213546),(382,128656887890123),(385,302093036955887879617400537105),(388,1925234),(394,235303676592238),(395,1139543212647899305),(398,1504261104783188038),(399,233104653336686),(401,563009332015751197),(404,111225344864161880439529519),(409,302093036955887874669195558937),(411,72842392754699580916326432),(413,1558374127755821082),(414,1080984870673580113),(417,116562259992721),(420,67707963330606158870315041),(424,36876591425279282179866656),(425,123709286916241),(428,123708548259985),(434,12987016787981905813536),(437,4206258514807447158802),(438,14295916658),(441,116562393710707),(442,3579028674007930372125),(443,61479310125936249069473611737521815592),(457,12987503185538090393632),(461,37783285789990254262222880),(462,15705333875),(467,8855432565811024363635),(469,6125560064340632663774546123653162),(472,302093036955887879617400479761),(473,37783285789990254262239274),(476,67707483715237151939543073),(480,16980517033),(482,279807093454708262015361998880),(484,8892348574154664362136),(486,36876591425296876782092320),(489,32341717509559933328547854),(492,37783285803501053144326176),(500,16980549746),(503,16174678130),(509,35667370399220925034922013),(513,16980287657),(523,123158188490785),(525,1135041810433212531),(533,123158188392481),(535,37783101309046965963980814),(542,36876591438790081330405408),(546,132505379643537),(547,1080969473349263407),(550,132503634370615),(551,76171182131344440615600298),(559,96718234826095207838384153),(562,13577312605488242360368),(566,132505379938449),(568,5111761499046008215244605474856992),(569,4612222010010534109213),(575,36876591452328371358941234),(576,114912656818325),(577,11843372712352948256828),(579,1139539913106628796),(580,16443416690),(581,1053965471932342368),(582,720662262310920328),(583,139104597278893),(584,36876591438807675395760160),(587,162181455118376),(590,138554036093043),(591,12322934001327489499150),(592,1139540460714762354),(596,139104060407922),(598,215512265932854),(599,1139543212715114672),(601,14228701299),(605,134155989328025),(606,16174981234),(607,1860055373500473391),(609,7416298266895443984529),(610,128655343706227),(611,12483256435),(613,11142698173774585741350),(620,279805884528870633537433624608),(621,1646707),(623,134705007009907),(635,138552492499059),(636,1585335794821431328),(637,4612217503663067365408),(639,13392845157603515949088),(640,139102986281074),(642,37783101309053563100954672),(644,224853617901608),(645,1900601),(646,132506923172013),(647,3547451),(649,139104395559080),(650,15771557943),(651,36876591425279282448367648),(654,139102986403954),(655,3350823),(656,164380478373928),(657,138554640064627),(659,23878683284360327426474001),(660,3481903),(661,16980517036),(662,3547439),(664,3547447),(665,3383611),(666,3416379),(668,1531950),(670,11806479192865622130736),(673,1837521980254421017),(675,3547457),(676,1499182),(677,14027399283),(678,3187015),(681,3219811),(682,16980345013),(684,3514703),(690,3514715),(691,13577312602188096602159),(693,309519165923789313519502458912),(694,13577312604388730871887),(695,11843305135266310176782),(696,1085497266528592017),(702,131955220553809),(703,1974329),(706,132499137585207),(710,13355929156954645553199),(712,36876591438790081061969952),(713,3449203),(714,16376037548),(715,1085496716705276043),(716,139104060145778),(717,531484136838914090),(718,131957100494959),(723,139104597319901),(724,105557411676206),(725,3383659),(729,127556302315634),(730,16376422610),(731,139103321661585),(737,8633940996796946661425),(742,129206173646962),(744,29319845682389375690997777),(748,15704121419),(749,9298244486225611669684),(760,12147957874),(762,1139544859096883372),(763,16980443250),(767,123158188458017),(775,138554640146547),(783,132506252058738),(790,15704481907),(794,3383599),(795,16913268829),(796,67707963330605608711839777),(801,1007731),(803,11806425149669892284448),(804,16980385906),(806,132506252353650),(807,302077016844076552413734240282),(808,37782510891631169639940128),(813,1085496718383653069),(814,1581102),(815,111225344855148633803726895),(816,3514721),(817,11806425149670160719904),(820,1044959370579083311),(821,3383643),(828,139103322218696),(829,3416445),(832,16107815023),(833,1080977173152391232),(835,3383631),(837,15704998011),(838,16108044399),(842,1139539913106604205),(848,11437499272096421175334),(852,116562125750471),(856,860217),(861,139103053611165),(864,11806479192865420607517),(865,1080987619922919581),(868,16174940336),(872,309519165923712737481087778833),(880,1851561),(884,1999089),(887,15101173963),(896,1974456),(903,16376537272),(905,106113677393936),(909,1851593),(911,123709823328401),(921,131951059410991),(936,139103791669429),(941,1139539913106366621),(942,933994),(944,129758144053347),(945,1581225),(954,15168037033),(965,1053955575388168256),(967,1384601),(968,16980050101),(970,139103859122397),(981,127558516859049),(987,1085491767225467048),(990,1085491767225417775),(994,1139543212782157992),(995,10469466139),(996,113259361722383),(1001,9298244509318241452204),(1003,1139539913509036205),(1004,1085495068646342832),(1010,115460935975058),(1013,1085466478122467473),(1014,132503232192657),(1022,128656685785135),(1025,123705796829329),(1034,16980025497),(1035,131955220668463),(1037,16912228445),(1041,16980287672),(1045,16913350779),(1047,7859141725703172726920),(1048,13825335343),(1054,138554170097787),(1060,1523835),(1061,16980041909),(1069,13614206068893428342816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570514,get4 s2570514 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570514 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xa4045815901a5 0x66c16d8086805f 0xbc1478131052a 0x5c1c682d30592) (w 0x24028801f01fe 0x14215802700ba 0x105c00c80ab0152 0x24a00bc00300ce)) (q (w 0xac09882c90332 0x39404280870052 0x2a405580170692 0x2402880050032) (w 0x3fc03384170856 0x17400f80270006 0x141ef85fe800b 0x212400180ff003e))) (q (q (w 0x14403180f8800b 0x1407f80df018a 0x37405280a2802f 0x14013800903e2) (w 0x6600184170bfe 0x3fc04281db0901 0x11c2e6401f8856 0x18c31c8051003e)) (q (w 0x9ec0988029018a 0x10ac2ff801704fe 0x60400184170542 0x173200bc0050032) (w 0x640c0801705f2 0x165c2274017800a 0x3cc031827f05f6 0x5c05580770c72)))) (q (q (q (w 0x37c2ff80ff0302 0x105c00c8051000a 0xbba00bc0030856 0xc640ae82c905a6) (w 0x18e405580ff0116 0x9fc13d81310052 0x13c1dc80630692 0x14406f8007004e)) (q (w 0x17fc00284170032 0x185200fc0030856 0x155c0da867b0272 0x7c19780ed085e) (w 0x5c2f685ef0892 0x17a4030814b0bc2 0xa0c2f9827f04c6 0x13c1dc80630692))) (q (q (w 0x14406f8007004e 0x105c002842b0032 0x75c045401f8006 0x4c4014801f08da) (w 0x18e413f827b0156 0x13c1dc80630692 0x1c2ff802701fe 0x64028800501be)) (q (w 0x7e001842b082e 0xae054827b01e5 0xa0c31b85050be5 0xd0c031834904c6) (w 0xcbc2f780d50156 0x2140d681d702b2 0x1140988029007e 0xac00b85ed02ee))))) (q (q (q (q (w 0x6406f842b00a2 0x1400185ff082e 0x20bc1a1402f81fe 0x21404182fd02b2) (w 0x1aa400e40338052 0x3cc02b80630156 0xcc098827f01f2 0xac017801f008e)) (q (w 0x6406f8051002e 0x105c2ff800501fe 0x98200bc0030856 0xdcc1c5401983ea) (w 0x3cc0558019016e 0x5cc00480df02ee 0x3fc097805904fe 0x105c2ff8005004e))) (q (q (w 0x7600b80030856 0x14015829f0031 0x742ca401981fe 0x7e00b82c7048a) (w 0x137c12280ab0c71 0xbe20b82830bfe 0x17fc01480ff0045 0x103c25b40238856)) (q (w 0x8c05582c9049e 0x64141801f005e 0xac0988007002e 0xc2ff841701be) (w 0x1e00e80ff000a 0xd2200bc54b002d 0x5c164830d04be 0x2140ac80d50156)))) (q (q (q (w 0xa40038045007e 0x3fc06f802b0262 0x10ac20b85ff000a 0x33a003c01d0006) (w 0x29401581310052 0x1c00480dd0166 0x17fc002802701fe 0x74001842b082e)) (q (w 0x4c40f58074800f 0x29426180290592 0x2424680dd0166 0x74003805100b6) (w 0x3fc2ff84170856 0x1600280270006 0x1a41ee821501cd 0x1407f8003007a))) (q (q (w 0x1407f83df0062 0x1609e85e08007 0x64a003c2670755 0xff426c401784ce) (w 0x7625e84448033 0xe6c0e982a90071 0xb6429a826f0a7e 0x8e08585d2803f)) (q (w 0x1192008c4970021 0x612013c33500da 0x3c2014c331075a 0x8d4284802b8a86) (w 0x161c013402f8052 0x14fc00b803188a6 0xce1ec8622802f 0xe621684830561)))))) (q (q (q (q (q (w 0x17da01ec26b0565 0x46c25d403f8802 0x170c01a85be8083 0x9bc2c38465037a) (w 0x1160dd82b4806b 0x18442fe84ab09f5 0x12607d8606808f 0xe2a022c2310089)) (q (w 0x74a026c6e90836 0x1f140a7404f8afe 0x1c040e18251048e 0x53a028c4010782) (w 0x9ac11684930072 0x180c38086e90386 0x15e00f862e8073 0x9f41d4847500f9))) (q (q (w 0x147428085f480b3 0xb0c303405b87d2 0xe7414e815280bb 0xadc2f740618536) (w 0x11e024804680cf 0x1a042be86370799 0x174c3ad81308093 0x1d8c40d83fb0aaa)) (q (w 0x17bc2be8365073e 0xc5433085e50bd6 0x542f4865d08b6 0x1432034c4c70956) (w 0x124c38782270576 0x10043db83e108fa 0xab42c980690ec6 0x131c2f4845b03ce)))) (q (q (q (w 0xa6c14e865d0bca 0x3a034c4ab002a 0x15642ec80bd0a9a 0xb7418e400f862a) (w 0x15f42488365001e 0x15642f685e90bde 0x12ac2ce83150cc2 0x17ac03480150c5a)) (q (w 0xa740fe87b6801f 0xa6c034839d001e 0x16e031805a801f 0x17cc40d84ff04d9) (w 0x17a42f585ef00b6 0x12ba02dc5e50bda 0x1a614684a1040a 0x174419785710b71))) (q (q (w 0x1a42f9881b09f6 0x166c06c842d0ba6 0x161418a85650bb2 0x17b4345816d00b6) (w 0x17942f585e90612 0x54007865d0042 0x14aa007c29b0bc6 0x542f44021813a)) (q (w 0x9c4025808880b7 0x5d42f040698ba6 0x1be0d082a480db 0x178203ac1a102a5) (w 0x1f5c2f040778eea 0x1f63d585e080f3 0x1782040c1c30bc1 0x1442f04083862e))))) (q (q (q (q (w 0xe601c85e080a3 0x492007c003001d 0x19740db833900ca 0x92c16885ef0b72) (w 0x14b400a85e9001e 0x21628a88490502 0xf7c27b817d07b9 0x21e00780850612)) (q (w 0x1454043811f00d1 0x179400780850be6 0xce403280ec80d3 0x1f2439983d2810b) (w 0xce403485ed0bca 0x542f485ef0b72 0x21e00782d10cba 0x200c2dc82290cb9))) (q (q (w 0x17b42ec83230ba6 0x2262f982570bde 0x47c2e985d90645 0x17a42f982570112) (w 0x21c03480150bca 0x16cc0984087801e 0x75403084010c3e 0x1a4043824b00c3)) (q (w 0x19e0338069801e 0x18432e80131061 0x1a400780670496 0x4e2398058801f) (w 0x3e14d800f0bc5 0x1662f783d90be5 0x17aa00fc01f0be5 0x3dc27d40498092)))) (q (q (q (w 0x4a415340618c36 0x9940a2801080cf 0x145c1a886a104ce 0x13240f382810a62) (w 0x143c0d1853c8023 0x1a613585470a62 0x1a02043c00f0bcd 0x1794044c011002a)) (q (w 0x3c03780870956 0x1e44098408b841e 0x1dc03c808b045a 0x22e107800f00de) (w 0x128c247837b0b69 0xb22046c4db0592 0x8cc04440938806 0x22625588150b96))) (q (q (w 0x1a0404ac50b0021 0x12ac204800505aa 0x1a043ad80228137 0x23421482f5060e) (w 0x26c098843f00da 0x17942f784ab0112 0x1bc42480870116 0x8e2f5820f001e)) (q (w 0x20c09884a50961 0x1bc0118401013a 0x24a011c20f001e 0xc011406d89b6) (w 0x12942d385548047 0x19a2041c6e10262 0x4ac03c80cb0f2a 0x205402a40798106))))))) (q (q (q (q (q (q (w 0x15609885550cf2 0x1a0400785170bcd 0x212400a84b9045a 0x98c204865b0956) (w 0x15403683b5090e 0xc007820f0046 0x8c046807880ab 0x1a52036c055041e)) (q (w 0x15403683b50dde 0xcc31040238046 0x182402e80468067 0x7c0308614808f) (w 0x12ac4248411001e 0x1a041078023008e 0x18202ac003002a 0xb9202ec6150d06))) (q (q (w 0x164421e8045045e 0x18625581e70c62 0x59c0d8822f00cd 0xecc1cd8069074a) (w 0xcc03083d90456 0x11c4023805d03ce 0x8c208820f001e 0x9bc2b4853f0502)) (q (w 0x5440b82ad0b26 0x15400184ab1092 0x1004012849c8067 0x11e01185f2804b) (w 0x17ac02ac3a5066d 0xcc043804700bb 0x862019c0030bca 0xe2a023c7010f1e)))) (q (q (q (w 0x14fc02740618a46 0x1a0400f404f84de 0x12ac42484110bca 0x7e04380150046) (w 0x21c00f80590bc9 0x2200fc0230956 0x56c00d803b00e6 0x5540028127083e)) (q (w 0x53c098804700ee 0x3c2ed80810a1a 0x12741c183db06ba 0xf7437487010412) (w 0x1004019802305ae 0x171a002c015003e 0x14418804f0606 0x5425588490bca))) (q (q (w 0xb5c1ed835d045a 0x7c01984010e02 0xc2400180870046 0xaa42098258800b) (w 0x17bc2c3856d002e 0x17ac25a849308fa 0x142c1fe85e90bda 0xa04287826f002a)) (q (w 0x79c26282ad0b26 0x142558011045a 0x532004c0870bca 0xe2402582cb006a) (w 0x124c1fe847f06d2 0xf742db8119065e 0x19e41ed84b50972 0xe74255871b0b96))))) (q (q (q (q (w 0x1314007801503ce 0x8b40048233000a 0x12ac04385e50022 0x2600180050d1a) (w 0x124c2f9803d0bdd 0x12ac008822d096a 0x242f2808700ae 0x1a3400284c50956)) (q (w 0x1ba004c003000a 0x26004820f001e 0x10b433083930951 0x46331807f0a8a) (w 0x16641cf842d0789 0x4600882630a3a 0x8bc13a858705bd 0x6d42c8843d04de))) (q (q (w 0xce420a81ec8037 0x7e08b810d00ca 0x24011c01500bd 0x17bc00885e88067) (w 0x15aa008c5e70bd6 0x1d7400a85e90c6e 0xcc00485f304d6 0x17ac2f785e5010e)) (q (w 0x1b442f740358006 0xee2f985ed0b72 0x1401980870e3e 0x5403183db065e) (w 0xf600480350bca 0xcc04380050075 0x5403183db065e 0xce00480350bca)))) (q (q (q (w 0xe141c580910fc9 0xcc1a9848906da 0x5403183db007a 0xc01a8009041e) (w 0xce1e087bc8013 0xd61a881ad07dd 0xe74019807d0a25 0x100404e8005041e)) (q (w 0x1792011c0230012 0x12ac0438401012a 0x2201dc0030012 0x1441e8087006a) (w 0xd6200850b0046 0x24226803b0012 0xe7401a403b8006 0x8c004803b00ea))) (q (q (w 0x242268005041e 0x31c02640358006 0x1c043ec80970792 0xee1ee80810802) (w 0x1e2c24580550389 0x14007801501b6 0xc01a80230012 0xe74307803a807b)) (q (w 0x187c04087d28077 0xf400a87fd0076 0x2401180350802 0x16007820f000a) (w 0x16442968265000d 0x1e0da8281087a 0x2600285490bc5 0x1d6a011c0050bc5)))))) (q (q (q (q (q (w 0x212c09840358d76 0x101c20486bb0eb6 0x136c01a81308077 0xd601d8751047e) (w 0x6d401a83750ba5 0x17bc2f585e9066a 0x5400480870bca 0x19442f940358046)) (q (w 0x17ac19a81b5006a 0x179404385e90bde 0xd618480150012 0x147c08882370019) (w 0xe3c1c885430292 0x640da8015000a 0x1634165843107ee 0x172c2658133063a))) (q (q (w 0x90431a86870b56 0x240b681b5002e 0x17bc2f585ed066a 0x8c2f280870bd2) (w 0xd42ce800f073a 0x442f9400d802a 0x17bc2f585ed0276 0x3400485e50bce)) (q (w 0x3600a800f006a 0x5e1ac817d0e3d 0x8b41ef882306a5 0x3c21e8591044a) (w 0x172200cc11d1092 0x1f2408e80190246 0x5419981470352 0x16440da831f0a52)))) (q (q (q (w 0xddc3ae40199092 0x99c0b682550032 0xe6c003826504d2 0x21c0da85e5087a) (w 0xab42c9800d000a 0x5400488171092 0x128c14940078bde 0x212c33c83db06a6)) (q (w 0x181426d80130c36 0x6608e800f0bae 0xbc442586950261 0x5f400981e10be6) (w 0x19ac12d847b0ba6 0x13b4331853f0a66 0x139a009c7c70046 0x212c33c8131087e))) (q (q (w 0x17940098263044a 0x474007823f09b6 0x17b2009c0230032 0xd60da864f02da) (w 0x1f1c01a82690ba5 0x47400c80130bca 0x1c004802309da 0xe9c1ee4013801a)) (q (w 0x1ac42b3401987be 0xd629f85870c8e 0x12cc16581f30bd1 0x1a1c00a87c909e2) (w 0x3bc361833d006a 0x111c0438019024e 0x5400782410026 0x340048023000e))))) (q (q (q (q (w 0xd42d580708027 0xf6c1f281b5065e 0x12b40318553010e 0x240038015000a) (w 0xc2f78013001a 0x142a485fc800f 0x1400785a88013 0x3c2a48050801b)) (q (w 0x152401c4013800e 0x14004800d0026 0xaa004c0071092 0x2c295400d8052) (w 0xcda009c0070017 0x662f985eb0c6e 0xe240e982cb0add 0x148c197821b045a))) (q (q (w 0x183c00c83db0e02 0x2422d80130be6 0x3c2f385e5000e 0x172004c0150bd2) (w 0x16e43f686c906ba 0xfc2f9826b0a4e 0x1d7411c854902da 0x17942f385e90012)) (q (w 0x54002800f0bc6 0x94c002c003000e 0x2614c8004800f 0x12007c1790009) (w 0x14e40024013853e 0x660038036800b 0x62000c0070001 0x69a003c18b0a42)))) (q (q (q (w 0x26200cc31f0a52 0x8e03d85eb0e26 0x11401680070cc5 0xc42f54007836a) (w 0x69c2dc81690b6e 0x117c0da801f0b96 0x161c29f800508b2 0xae00485e6803f)) (q (w 0xa04296826f003e 0x17b422c83150ab2 0x17bc31684ab000a 0x141ce803300b6) (w 0x141ce8032803f 0x17ac2be806a805b 0x117c0da85cb0b6e 0x17bc137853f0bce))) (q (q (w 0xc62f480050f92 0x142f684590012 0xb400f862d0956 0xdda00fc5e3002a) (w 0x164c0c580070422 0x8c4117853f0a5a 0xa0421e82ad0032 0x1154255835104de)) (q (w 0x13440028643036a 0x7c00485e70822 0xc2003c0210bde 0x115400484ab0c86) (w 0x1c00280210bde 0x11f2003c5e3002a 0x6a410881650ec2 0x10f421684d30032)))))))) (q (q (q (q (q (w 0x14b400d81b50b22 0x12ac15685930502 0x17cc2f784c10056 0x660038005102e) (w 0x67a00fc0b100c1 0x3c21d850d032e 0x3e25c8025045a 0x16e42f5811d0ba5)) (q (w 0x8cc1d880bb0d82 0x1422d82810a8e 0x3e200800e8043 0x3c2e5801f0041) (w 0x17cc26082810a8e 0x1422d84ab000e 0x64007c0090bce 0x9c2f540198bd2))) (q (q (w 0x198c0da811d04ea 0x1f2400485e70226 0x142f4845b0be6 0xa042a385ef0b0e) (w 0x142f4845b04de 0x7e00385f30982 0x6400f800f0bd1 0x8c2dc400f8956)) (q (w 0x142ec8085093e 0x1ff418a85590bda 0x142f485ef0c5a 0x17bc12b801b0bce) (w 0x18b425580050ffa 0x1d400385f3001e 0x1c0078005073a 0x18b41e780488033)))) (q (q (q (w 0x95c00d85e70046 0x18b425587fd0bde 0x1f2400385f3001e 0xe7403a80050032) (w 0x540038005001e 0x10a003c0130bc6 0x340d781b1005e 0x1a006c53f0ad2)) (q (w 0x3e18480078006 0x1c002800b0021 0x7a200cc5ff0017 0x17cc41584bf001a) (w 0x3c3fe80190bda 0x17ac2f485ff000a 0x362e585e70bc6 0x95c2f7885b0cbd))) (q (q (w 0x23c1b54019800a 0x13e419d817b0722 0x198401486370bb2 0xad429f85450cd6) (w 0x17cc00c83ef035a 0x1c00684ed0016 0x17ac2f485ff001e 0x172c2f385e30466)) (q (w 0x3600386488017 0x95c2f7885b0651 0x17cc1ed832f0c9a 0x1ff4003864900c6) (w 0x178c2e58233000a 0x3c00585e70006 0x2e00480150026 0x104029801d0fd5))))) (q (q (q (w 0x4e00580070802 0x1c00280150021 0x17a440d83c48023 0x442f98257002a) (w 0x17ac2f380050bde 0x402d4011801e 0x9dc00985b91036 0x4401f882b0be6)) (q (w 0x17b42f585e7000e 0x34000c003001e 0x17a43e4842e8007 0x17bc0c48015067a) (w 0x17c43c781310c3e 0x5c2dc81b3000e 0x17b42f980050016 0x400780030bce))) (w 0x12 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h79 h95 h97 h107 h108 h109 h115 h124 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u124 (R u115 (R u107 Z3052 107) 115) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2570514 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1299 18),(R u124 (R u115 Z2678 115) 124),Z4046⟩,⟨Z398,Z1535,Z2938,Z398⟩,⟨Z788,(R (R Z1903 u97 97) u109 109),(R u63 Z3274 63),Z788⟩,⟨Z1069,(R u98 Z2160 98),Z3806,Z1069⟩⟩,⟨⟨(R u65 Z130 65),(R u95 Z1372 95),Z2745,Z4110⟩,⟨(R u65 Z452 65),(R u127 (R u95 Z1594 95) 127),Z2998,(R u65 Z452 65)⟩,⟨Z820,Z1983,Z3517,Z820⟩,⟨Z1129,(R u45 Z2330 45),Z3873,Z1129⟩⟩,⟨⟨(R u65 Z227 65),(R u124 Z1430 124),Z2793,(R u65 Z227 65)⟩,⟨Z572,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 (R u45 Z3127 45) 63),Z572⟩,⟨(R u115 Z962 115),Z2040,Z3615,(R u115 Z962 115)⟩,⟨Z1211,(R Z2377 u109 109),Z3909,Z1211⟩⟩,⟨⟨Z300,(R Z1498 u125 125),Z2881,Z300⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 Z1813 34),(R (R Z3224 u125 125) u128 128),(R (R Z667 u79 79) u109 109)⟩,⟨(R u82 Z1011 82),Z2060,Z3733,(R u82 Z1011 82)⟩,⟨Z1235,Z2488,(R (R Z3963 u15 15) u79 79),Z1235⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1329 82),(R u124 (R u115 Z2682 115) 124),Z4056⟩,⟨Z404,Z1540,Z2958,Z404⟩,⟨Z792,(R u98 Z1937 98),Z3328,Z792⟩,⟨(R u18 Z1077 18),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3827,(R u18 Z1077 18)⟩⟩,⟨⟨Z184,(R u95 Z1384 95),(R (R Z2750 u119 119) u125 125),Z4140⟩,⟨Z497,Z1617,(R Z3016 u114 114),Z497⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2008 u111 111) u119 119),Z3540,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1154 u31 31),(R u45 Z2339 45),Z3880,(R Z1154 u31 31)⟩⟩,⟨⟨(R u65 Z237 65),Z1437,(R Z2801 u114 114),(R u65 Z237 65)⟩,⟨Z599,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3137 63),Z599⟩,⟨(R u18 Z974 18),Z2044,Z3620,(R u18 Z974 18)⟩,⟨Z1216,(R u63 (R u45 Z2385 45) 63),Z3918,Z1216⟩⟩,⟨⟨Z330,Z1503,(R (R Z2906 u119 119) u128 128),Z330⟩,⟨Z701,(R u98 Z1837 98),(R u63 Z3233 63),Z701⟩,⟨Z1027,Z2064,Z3758,Z1027⟩,⟨Z1265,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3969 u15 15) u79 79),Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1343,Z2700,Z4064⟩,⟨(R u65 Z434 65),Z1546,(R (R Z2964 u123 123) u125 125),(R u65 Z434 65)⟩,⟨Z796,(R u98 Z1944 98),Z3341,Z796⟩,⟨(R u82 Z1107 82),Z2241,Z3835,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1399,Z2756,Z4164⟩,⟨Z512,(R Z1629 u31 31),(R (R u124 (R (R Z3118 u108 108) u123 123) 124) u128 128),Z512⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2013,Z3579,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1187,Z2367,Z3884,Z1187⟩⟩,⟨⟨Z275,Z1441,(R u63 Z2808 63),Z275⟩,⟨(R Z614 u108 108),(R u115 Z1778 115),Z3177,(R Z614 u108 108)⟩,⟨(R u18 Z985 18),Z2051,Z3641,(R u18 Z985 18)⟩,⟨Z1224,Z2446,Z3936,Z1224⟩⟩,⟨⟨Z345,Z1510,Z2912,Z345⟩,⟨Z717,Z1852,(R u63 Z3241 63),Z717⟩,⟨(R Z1046 u17 17),(R u107 Z2106 107),Z3764,(R Z1046 u17 17)⟩,⟨Z1280,(R u115 Z2636 115),(R (R Z3978 u15 15) u79 79),Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1367 u31 31),Z2724,Z4075⟩,⟨(R u65 Z446 65),(R u127 (R u95 Z1583 95) 127),(R u124 Z2992 124),(R u65 Z446 65)⟩,⟨Z816,Z1955,Z3491,Z816⟩,⟨(R u82 Z1115 82),(R u45 Z2299 45),Z3854,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u124 Z1424 124),Z2782,(R u1 Z211 1)⟩,⟨(R u107 Z554 107),(R u95 Z1635 95),(R (R u124 (R (R Z3122 u108 108) u123 123) 124) u128 128),(R u107 Z554 107)⟩,⟨(R (R Z940 u17 17) u51 51),Z2021,Z3595,(R (R Z940 u17 17) u51 51)⟩,⟨Z1197,Z2371,(R (R Z3897 u15 15) u79 79),Z1197⟩⟩,⟨⟨Z287,(R Z1469 u31 31),(R u63 Z2821 63),Z287⟩,⟨(R u45 Z628 45),(R u115 (R u107 Z1792 107) 115),Z3200,(R u45 Z628 45)⟩,⟨(R u82 Z1007 82),Z2055,Z3686,(R u82 Z1007 82)⟩,⟨Z1228,Z2460,Z3952,Z1228⟩⟩,⟨⟨(R Z352 u79 79),Z1528,Z2922,(R Z352 u79 79)⟩,⟨Z721,Z1888,(R u63 Z3267 63),Z721⟩,⟨Z1058,(R u34 Z2131 34),Z3799,Z1058⟩,⟨(R Z1287 u81 81),(R (R (R u115 Z2645 115) u119 119) u123 123),Z4029,(R Z1287 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1316 82),(R u115 Z2679 115),Z4049⟩,⟨Z400,Z1536,Z2946,Z400⟩,⟨Z789,(R u34 Z1906 34),Z3317,Z789⟩,⟨(R Z1070 u81 81),(R u98 Z2163 98),Z3808,(R Z1070 u81 81)⟩⟩,⟨⟨Z139,(R u95 Z1373 95),(R (R Z2747 u119 119) u125 125),Z4113⟩,⟨Z455,(R u127 (R u95 Z1597 95) 127),(R u124 Z3003 124),Z455⟩,⟨Z821,Z1984,Z3521,Z821⟩,⟨Z1130,(R u45 Z2331 45),Z3874,Z1130⟩⟩,⟨⟨(R u65 Z231 65),Z1432,Z2794,(R u65 Z231 65)⟩,⟨Z593,(R u98 Z1735 98),(R u63 Z3128 63),Z593⟩,⟨(R Z964 u81 81),Z2041,Z3617,(R Z964 u81 81)⟩,⟨Z1212,(R Z2378 u109 109),Z3913,Z1212⟩⟩,⟨⟨Z307,Z1500,Z2883,Z307⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1826 98),(R (R Z3225 u125 125) u128 128),(R (R Z668 u79 79) u109 109)⟩,⟨(R u82 Z1012 82),Z2061,Z3735,(R u82 Z1012 82)⟩,⟨Z1236,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51),(R (R Z3964 u15 15) u79 79),Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z1332 82),(R u124 Z2690 124),Z4060⟩,⟨Z405,Z1541,(R (R Z2959 u123 123) u125 125),Z405⟩,⟨Z793,(R u98 Z1938 98),Z3335,Z793⟩,⟨(R u18 Z1081 18),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3829,(R u18 Z1081 18)⟩⟩,⟨⟨Z185,(R Z1391 u123 123),(R (R Z2752 u119 119) u125 125),Z4158⟩,⟨Z498,Z1618,(R u63 Z3031 63),Z498⟩,⟨(R u82 Z906 82),(R (R Z2009 u111 111) u119 119),Z3542,(R u82 Z906 82)⟩,⟨(R Z1178 u119 119),Z2341,Z3881,(R Z1178 u119 119)⟩⟩,⟨⟨(R u65 Z238 65),(R u124 Z1438 124),(R Z2802 u114 114),(R u65 Z238 65)⟩,⟨Z608,Z1746,(R u63 (R u45 Z3138 45) 63),Z608⟩,⟨(R u18 Z981 18),Z2045,Z3632,(R u18 Z981 18)⟩,⟨Z1218,(R u63 Z2390 63),(R (R Z3919 u15 15) u79 79),Z1218⟩⟩,⟨⟨Z332,Z1504,(R (R Z2907 u119 119) u128 128),Z332⟩,⟨Z703,(R u98 Z1838 98),(R u63 Z3235 63),Z703⟩,⟨Z1037,(R (R Z2088 u33 33) u43 43),Z3759,Z1037⟩,⟨Z1267,(R u115 Z2623 115),(R (R Z3972 u15 15) u79 79),Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1363 u31 31),Z2707,Z4067⟩,⟨(R u65 Z437 65),Z1547,Z2965,(R u65 Z437 65)⟩,⟨Z797,(R u98 Z1948 98),Z3397,Z797⟩,⟨(R u82 Z1109 82),(R (R Z2247 u43 43) u60 60),Z3837,(R u82 Z1109 82)⟩⟩,⟨⟨Z194,Z1400,Z2767,Z194⟩,⟨(R u107 Z542 107),(R Z1630 u31 31),(R (R u124 (R Z3119 u123 123) 124) u128 128),(R u107 Z542 107)⟩,⟨Z917,Z2016,Z3589,Z917⟩,⟨Z1190,Z2368,Z3885,Z1190⟩⟩,⟨⟨Z276,Z1447,(R u63 Z2814 63),Z276⟩,⟨(R Z616 u108 108),(R u115 (R u107 Z1780 107) 115),Z3195,(R Z616 u108 108)⟩,⟨(R u82 Z997 82),Z2052,Z3642,(R u82 Z997 82)⟩,⟨Z1225,Z2456,(R (R Z3940 u15 15) u79 79),Z1225⟩⟩,⟨⟨(R Z348 u79 79),Z1513,Z2915,(R Z348 u79 79)⟩,⟨Z718,(R u45 Z1866 45),(R u63 Z3244 63),Z718⟩,⟨(R Z1048 u17 17),(R (R Z2115 u97 97) u109 109),Z3765,(R Z1048 u17 17)⟩,⟨(R Z1282 u81 81),(R (R (R u115 Z2641 115) u119 119) u123 123),(R (R Z3980 u15 15) u79 79),(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u95 Z1368 95),Z2726,Z4078⟩,⟨(R u65 Z447 65),(R u127 (R u95 Z1586 95) 127),(R u124 Z2994 124),(R u65 Z447 65)⟩,⟨Z817,Z1958,Z3496,Z817⟩,⟨(R u82 Z1120 82),(R u45 Z2300 45),Z3861,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u124 Z1427 124),Z2783,(R u65 Z221 65)⟩,⟨(R u107 Z558 107),(R u95 Z1637 95),(R (R u124 (R Z3123 u108 108) 124) u128 128),(R u107 Z558 107)⟩,⟨(R (R Z941 u17 17) u51 51),Z2028,Z3596,(R (R Z941 u17 17) u51 51)⟩,⟨Z1200,Z2374,Z3900,Z1200⟩⟩,⟨⟨Z288,(R Z1470 u31 31),(R u63 Z2826 63),Z288⟩,⟨(R Z639 u15 15),Z1799,Z3201,(R Z639 u15 15)⟩,⟨(R u82 Z1008 82),Z2056,Z3688,(R u82 Z1008 82)⟩,⟨Z1230,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3956,Z1230⟩⟩,⟨⟨Z353,Z1532,Z2928,Z353⟩,⟨Z722,Z1894,(R u63 Z3268 63),Z722⟩,⟨Z1059,(R u98 Z2148 98),Z3800,Z1059⟩,⟨Z1288,(R (R (R u115 Z2646 115) u119 119) u123 123),Z4030,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1323 82),(R u115 Z2680 115),Z4050⟩,⟨Z401,Z1538,Z2947,Z401⟩,⟨Z790,(R u98 Z1932 98),Z3318,Z790⟩,⟨(R Z1072 u81 81),(R Z2166 u108 108),Z3813,(R Z1072 u81 81)⟩⟩,⟨⟨Z172,Z1375,(R (R Z2748 u119 119) u125 125),Z4136⟩,⟨Z486,(R u95 (R Z1600 u79 79) 95),(R u124 Z3004 124),Z486⟩,⟨Z823,(R (R Z2005 u111 111) u119 119),Z3525,Z823⟩,⟨(R Z1151 u31 31),(R u45 Z2332 45),Z3875,(R Z1151 u31 31)⟩⟩,⟨⟨(R u65 Z232 65),(R u124 Z1433 124),Z2795,(R u65 Z232 65)⟩,⟨Z594,(R u98 Z1736 98),(R u63 Z3135 63),Z594⟩,⟨(R u18 Z971 18),Z2042,Z3618,(R u18 Z971 18)⟩,⟨Z1214,(R Z2379 u109 109),Z3914,Z1214⟩⟩,⟨⟨Z310,Z1501,Z2884,Z310⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1828 98),(R (R Z3226 u125 125) u128 128),(R (R Z670 u79 79) u109 109)⟩,⟨Z1023,Z2062,Z3739,Z1023⟩,⟨Z1247,(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),(R (R Z3965 u15 15) u79 79),Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1337,(R u124 Z2691 124),Z4061⟩,⟨Z406,Z1542,(R (R Z2960 u123 123) u125 125),Z406⟩,⟨Z794,(R u98 Z1942 98),Z3337,Z794⟩,⟨(R u18 Z1083 18),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3830,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z188 u66 66),Z1394,Z2753,Z4159⟩,⟨(R Z509 u66 66),Z1620,(R (R (R Z3042 u43 43) u51 51) u60 60),(R Z509 u66 66)⟩,⟨(R u82 Z907 82),(R (R Z2010 u111 111) u119 119),Z3543,(R u82 Z907 82)⟩,⟨Z1182,Z2343,Z3882,Z1182⟩⟩,⟨⟨(R u65 Z239 65),(R u124 Z1439 124),(R Z2804 u114 114),(R u65 Z239 65)⟩,⟨Z612,(R (R (R Z1770 u33 33) u43 43) u51 51),(R u63 Z3139 63),Z612⟩,⟨(R u18 Z983 18),Z2046,Z3633,(R u18 Z983 18)⟩,⟨Z1222,(R u63 (R u45 Z2396 45) 63),Z3925,Z1222⟩⟩,⟨⟨Z333,Z1507,(R (R Z2909 u119 119) u128 128),Z333⟩,⟨Z704,(R u98 Z1841 98),(R u63 Z3237 63),Z704⟩,⟨Z1038,(R u107 Z2093 107),Z3762,Z1038⟩,⟨Z1268,(R u115 Z2624 115),(R (R Z3976 u15 15) u79 79),Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1364 u31 31),Z2710,Z4070⟩,⟨(R u65 Z440 65),Z1548,Z2972,(R u65 Z440 65)⟩,⟨Z814,(R u98 Z1949 98),Z3445,Z814⟩,⟨(R u82 Z1113 82),(R u45 Z2283 45),Z3849,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1406,(R Z2776 u50 50),(R u1 Z205 1)⟩,⟨(R u107 Z547 107),(R Z1631 u31 31),(R (R u124 (R (R Z3120 u108 108) u123 123) 124) u128 128),(R u107 Z547 107)⟩,⟨Z922,Z2019,Z3591,Z922⟩,⟨Z1191,Z2369,Z3886,Z1191⟩⟩,⟨⟨Z281,Z1452,(R u63 Z2815 63),Z281⟩,⟨(R Z617 u108 108),(R u115 (R u107 Z1789 107) 115),Z3198,(R Z617 u108 108)⟩,⟨(R u82 Z998 82),Z2053,Z3680,(R u82 Z998 82)⟩,⟨Z1226,Z2458,Z3945,Z1226⟩⟩,⟨⟨(R Z350 u79 79),Z1515,Z2916,(R Z350 u79 79)⟩,⟨Z719,Z1881,(R u63 (R Z3247 u31 31) 63),Z719⟩,⟨Z1053,(R u34 Z2119 34),Z3767,Z1053⟩,⟨(R Z1285 u81 81),(R (R (R u115 Z2642 115) u119 119) u123 123),Z4019,(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1369,Z2732,Z4105⟩,⟨(R u65 Z449 65),(R u127 (R u95 Z1588 95) 127),(R u124 Z2995 124),(R u65 Z449 65)⟩,⟨Z818,Z1979,Z3498,Z818⟩,⟨(R u82 Z1121 82),(R u45 Z2302 45),Z3866,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1428,Z2787,(R u65 Z225 65)⟩,⟨(R Z559 u79 79),(R u95 Z1638 95),(R u63 Z3125 63),(R Z559 u79 79)⟩,⟨(R u115 Z950 115),Z2031,Z3613,(R u115 Z950 115)⟩,⟨Z1202,Z2375,Z3903,Z1202⟩⟩,⟨⟨(R Z296 u66 66),(R Z1471 u31 31),Z2859,(R Z296 u66 66)⟩,⟨Z650,(R u34 Z1801 34),Z3220,Z650⟩,⟨(R u82 Z1009 82),Z2057,Z3697,(R u82 Z1009 82)⟩,⟨Z1231,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3957,Z1231⟩⟩,⟨⟨Z378,Z1533,Z2934,Z378⟩,⟨Z723,(R (R Z1899 u97 97) u109 109),(R u63 Z3272 63),Z723⟩,⟨Z1064,(R u98 Z2151 98),Z3801,Z1064⟩,⟨(R u18 Z1290 18),Z2647,Z4034,(R u18 Z1290 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1325 82),(R u124 (R u115 Z2681 115) 124),Z4053⟩,⟨Z403,Z1539,Z2948,Z403⟩,⟨Z791,(R u98 Z1936 98),Z3321,Z791⟩,⟨Z1076,(R u107 Z2211 107),Z3826,Z1076⟩⟩,⟨⟨Z175,(R u95 Z1379 95),(R Z2749 u119 119),Z4137⟩,⟨Z489,Z1606,(R u124 Z3007 124),Z489⟩,⟨(R Z824 u79 79),(R Z2006 u111 111),Z3536,(R Z824 u79 79)⟩,⟨(R Z1153 u31 31),(R u45 Z2333 45),Z3877,(R Z1153 u31 31)⟩⟩,⟨⟨(R u65 Z233 65),(R u124 Z1436 124),(R Z2800 u114 114),(R u65 Z233 65)⟩,⟨Z597,(R u98 Z1739 98),(R u63 (R u45 Z3136 45) 63),Z597⟩,⟨(R u18 Z972 18),Z2043,Z3619,(R u18 Z972 18)⟩,⟨Z1215,(R Z2380 u109 109),Z3917,Z1215⟩⟩,⟨⟨Z329,Z1502,Z2897,Z329⟩,⟨Z671,(R u98 Z1829 98),(R (R Z3227 u125 125) u128 128),Z671⟩,⟨Z1025,Z2063,Z3756,Z1025⟩,⟨Z1248,(R u115 Z2525 115),(R (R Z3966 u15 15) u79 79),Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1341,(R u124 Z2693 124),Z4062⟩,⟨(R u1 Z424 1),Z1545,(R (R Z2961 u123 123) u125 125),(R u1 Z424 1)⟩,⟨Z795,(R u98 Z1943 98),Z3339,Z795⟩,⟨(R u82 Z1103 82),Z2236,Z3831,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1395,Z2755,Z4161⟩,⟨(R Z510 u66 66),(R Z1628 u31 31),(R u124 Z3112 124),(R Z510 u66 66)⟩,⟨(R u82 Z910 82),Z2011,Z3572,(R u82 Z910 82)⟩,⟨Z1184,Z2345,Z3883,Z1184⟩⟩,⟨⟨Z244,(R u124 Z1440 124),(R Z2805 u114 114),Z244⟩,⟨(R Z613 u108 108),(R u107 Z1777 107),(R u63 (R u45 Z3140 45) 63),(R Z613 u108 108)⟩,⟨(R u18 Z984 18),Z2047,Z3639,(R u18 Z984 18)⟩,⟨Z1223,Z2435,Z3931,Z1223⟩⟩,⟨⟨Z342,Z1509,(R (R Z2910 u119 119) u128 128),Z342⟩,⟨Z713,(R Z1850 u108 108),(R u63 Z3238 63),Z713⟩,⟨(R Z1044 u17 17),(R u107 Z2094 107),Z3763,(R Z1044 u17 17)⟩,⟨Z1277,(R u115 Z2630 115),(R (R Z3977 u15 15) u79 79),Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1366 u31 31),Z2721,Z4074⟩,⟨(R u65 Z443 65),Z1551,(R (R Z2991 u50 50) u60 60),(R u65 Z443 65)⟩,⟨Z815,(R u98 Z1950 98),Z3488,Z815⟩,⟨(R u82 Z1114 82),(R u45 Z2297 45),Z3852,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1411,Z2781,(R u1 Z206 1)⟩,⟨(R u107 Z548 107),(R u95 Z1634 95),(R u124 (R (R Z3121 u108 108) u123 123) 124),(R u107 Z548 107)⟩,⟨Z934,Z2020,Z3594,Z934⟩,⟨Z1192,Z2370,Z3896,Z1192⟩⟩,⟨⟨Z282,Z1455,(R u63 Z2820 63),Z282⟩,⟨Z618,(R u107 Z1790 107),Z3199,Z618⟩,⟨(R u82 Z1000 82),Z2054,Z3682,(R u82 Z1000 82)⟩,⟨Z1227,Z2459,Z3946,Z1227⟩⟩,⟨⟨(R Z351 u79 79),Z1516,Z2920,(R Z351 u79 79)⟩,⟨Z720,Z1882,(R u63 Z3266 63),Z720⟩,⟨Z1057,(R u34 Z2125 34),Z3774,Z1057⟩,⟨(R Z1286 u81 81),(R (R u115 Z2644 115) u123 123),Z4022,(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1370,Z2733,Z4109⟩,⟨(R u65 Z450 65),(R u127 (R u95 Z1592 95) 127),Z2997,(R u65 Z450 65)⟩,⟨Z819,Z1982,Z3506,Z819⟩,⟨Z1126,Z2329,Z3868,Z1126⟩⟩,⟨⟨(R u65 Z226 65),(R u124 Z1429 124),Z2788,(R u65 Z226 65)⟩,⟨Z565,(R Z1658 u128 128),(R u63 Z3126 63),Z565⟩,⟨(R u115 Z952 115),Z2039,Z3614,(R u115 Z952 115)⟩,⟨Z1210,(R Z2376 u109 109),Z3906,Z1210⟩⟩,⟨⟨(R Z298 u66 66),(R u95 Z1475 95),Z2880,(R Z298 u66 66)⟩,⟨Z652,(R u34 Z1811 34),Z3222,Z652⟩,⟨(R u82 Z1010 82),Z2058,Z3726,(R u82 Z1010 82)⟩,⟨Z1234,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3960,Z1234⟩⟩,⟨⟨Z384,Z1534,Z2935,Z384⟩,⟨Z777,(R (R Z1900 u97 97) u109 109),(R u63 Z3273 63),Z777⟩,⟨Z1065,(R u98 Z2152 98),Z3803,Z1065⟩,⟨(R u18 Z1293 18),(R (R (R Z2671 u50 50) u51 51) u60 60),Z4035,(R u18 Z1293 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
