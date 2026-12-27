import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s1908857 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 102264782405656) (lf 548875) (lf 548875)) (lf 10920940896786378440712) (lf 15906480331) (lf 66528306159701)) (node (node (lf 81605370723237347941498886) (lf 14631067738) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 32439284441139) (lf 16443482325) (lf 1056865)) (node (node (lf 100615985504407) (lf 14631329882) (lf 100615985504407) (lf 100615985504407)) (lf 1116994424494424216) (lf 68725718605853) (lf 3506497)) (node (node (lf 103914654638221) (lf 136354877866086) (lf 103914654638221) (lf 103914654638221)) (lf 56630151028807) (lf 136905372803303) (lf 3375473))) (node (node (node (lf 2617434119) (lf 100066027552796) (lf 2617434119) (lf 2617434119)) (lf 102816082665643) (lf 114363102478478) (lf 2039991)) (node (node (lf 113811198828687) (lf 11677491246) (lf 113811198828687) (lf 113811198828687)) (lf 8929061900174174208146) (lf 12617996332616565440534) (lf 3383707)) (node (node (lf 101715631349909) (lf 117661569302606) (lf 101715631349909) (lf 101715631349909)) (lf 846779546229620890) (lf 6510338127) (lf 3359055)) (node (lf 87421510402190) (lf 1646665) (lf 129207784521898) (lf 3342709))) (node (node (node (lf 900812294115631238) (lf 10940039198) (lf 900812294115631238) (lf 900812294115631238)) (lf 12684992683) (lf 132505178579089) (lf 16712016089)) (node (node (lf 10403094675) (lf 13087719478) (lf 10403094675) (lf 10403094675)) (lf 11437260579666835947558) (lf 66526963769369) (lf 3522847)) (node (node (lf 32437673615371) (lf 128657222615126) (lf 32437673615371) (lf 32437673615371)) (lf 4228341791) (lf 12987084341976316444752) (lf 3440987)) (node (lf 1859747) (lf 15638012041) (lf 8855504637150434525356) (lf 3539325))) (node (node (node (lf 86321394720907) (lf 136350046027806) (lf 86321394720907) (lf 86321394720907)) (lf 792729753094504590) (lf 120410819158163) (lf 139104597278908)) (node (node (lf 1237015) (lf 117660227125306) (lf 1237015) (lf 1237015)) (lf 8120639543) (lf 12765561280206010400794) (lf 3359031)) (node (node (lf 120407194820755) (lf 15435874400) (lf 120407194820755) (lf 120407194820755)) (lf 1663171) (lf 56631493189671) (lf 3506535)) (node (lf 56628540203047) (lf 120410416439435) (lf 132506990543024) (lf 13087408144)))) (node (node (node (node (lf 1335431) (lf 119856968712216) (lf 1335431) (lf 1335431)) (lf 15637749927) (lf 15906611405) (lf 112434676557187076642734132)) (node (node (lf 87420906365063) (lf 1876131) (lf 87420906365063) (lf 87420906365063)) (lf 63225610002451) (lf 1761367) (lf 3219847)) (node (node (lf 118209782161559) (lf 1876163) (lf 118209782161559) (lf 118209782161559)) (lf 1414164371814629402) (lf 68725987057693) (lf 3195205)) (node (node (lf 17044242358287) (lf 136355146301546) (lf 17044242358287) (lf 17044242358287)) (lf 56630151012359) (lf 132506789159081) (lf 3482023))) (node (node (node (lf 11208302727) (lf 113260167282716) (lf 11208302727) (lf 11208302727)) (lf 129205167038635) (lf 53331750412361) (lf 1892567)) (node (node (lf 1187857) (lf 119858445107246) (lf 1187857) (lf 1187857)) (lf 7852171285) (lf 14430134423) (lf 3277079)) (node (node (lf 7969822190145161576596) (lf 15369617486) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916399599773) (lf 6376087583) (lf 3490127)) (node (lf 88521290514584) (lf 5973352521) (lf 68726792478797) (lf 3424633))) (node (node (node (lf 2885804043) (lf 10603749406) (lf 2885804043) (lf 2885804043)) (lf 15906349229) (lf 1080978823225868432) (lf 1121530463204868280)) (node (node (lf 14161207443) (lf 12214599734) (lf 14161207443) (lf 14161207443)) (lf 101717107957927) (lf 136903762043081) (lf 3211559)) (node (node (lf 50031738707979) (lf 138552827412566) (lf 50031738707979) (lf 50031738707979)) (lf 21475344440) (lf 8929260084949279064226) (lf 3318163)) (node (lf 1417379) (lf 58829174317131) (lf 62129722695761) (lf 3441023))) (node (node (node (lf 1171471) (lf 12214255651) (lf 1171471) (lf 1171471)) (lf 97318524526737) (lf 8929206032956583854226) (lf 1056831)) (node (node (lf 47830433718279) (lf 15369453626) (lf 47830433718279) (lf 47830433718279)) (lf 8120639513) (lf 121510733373595) (lf 3506487)) (node (node (lf 120409073868947) (lf 16643981408) (lf 120409073868947) (lf 120409073868947)) (lf 1646787) (lf 1612345298024710182) (lf 3309929)) (node (lf 127005338443943) (lf 8634004080183119200394) (lf 64329148555347) (lf 9664462864)))) (node (node (node (node (lf 1597579) (lf 131951596797976) (lf 1597579) (lf 1597579)) (lf 15637881001) (lf 12322785372643846045710) (lf 139104933028021)) (node (node (lf 113810124972175) (lf 16107462768) (lf 113810124972175) (lf 113810124972175)) (lf 102816485367955) (lf 52232775720983) (lf 3293443)) (node (node (lf 118208171532423) (lf 15705071722) (lf 118208171532423) (lf 118208171532423)) (lf 103916399648939) (lf 121510733389981) (lf 3342661)) (node (node (lf 10551960982613777367054) (lf 138554572243056) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 118211393167559) (lf 1630362445917470794) (lf 3424627))) (node (node (node (lf 13355835527) (lf 15369207836) (lf 13355835527) (lf 13355835527)) (lf 129205167022219) (lf 62127843434513) (lf 2039929)) (node (node (lf 7674638247921714299016) (lf 126455514972206) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685090997) (lf 53332287348821) (lf 3244315)) (node (node (lf 1269787) (lf 133054732320846) (lf 1269787) (lf 1269787)) (lf 851282596235411612) (lf 53332690051161) (lf 3408215)) (node (lf 1335331) (lf 14564270279) (lf 139104396091627) (lf 3187075))) (node (node (node (lf 10403045515) (lf 119857371365406) (lf 10403045515) (lf 10403045515)) (lf 1360121175480811534) (lf 63228026200147) (lf 1711438235534524508)) (node (node (lf 7748434236364146507923) (lf 128655075131446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416639127) (lf 1117012018828214424) (lf 3440943)) (node (node (lf 102815008792731) (lf 126458467762266) (lf 102815008792731) (lf 102815008792731)) (lf 175930450886712) (lf 958565) (lf 3473761)) (node (lf 1876137) (lf 50033081278475) (lf 1657395039200673872) (lf 83572547584016))) (node (node (node (lf 43432789811215) (lf 1597475) (lf 43432789811215) (lf 43432789811215)) (lf 132503030849681) (lf 7852433491) (lf 8658067569)) (node (node (lf 47832447049751) (lf 133053390143546) (lf 47832447049751) (lf 47832447049751)) (lf 136901614297257) (lf 120960977551514) (lf 3473723)) (node (node (lf 8043618172539944263818) (lf 16108003440) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1745097) (lf 15503777959) (lf 3441003)) (node (lf 8486322024707362447522) (lf 5436448843) (lf 1666395090623021106) (lf 131951059927056)))) (node (node (node (node (lf 1105927) (lf 86871887822876) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 114912858300615) (lf 9298276040562678857908)) (node (node (lf 113811198697611) (lf 16644333688) (lf 113811198697611) (lf 113811198697611)) (lf 133603213598867) (lf 52232641372183) (lf 3449251)) (node (node (lf 1253401) (lf 16241942642) (lf 1253401) (lf 1253401)) (lf 846779546229620890) (lf 995415378645057692) (lf 3342663)) (node (lf 720663361889681550) (lf 118211393151111) (lf 130307900137643) (lf 3195253))) (node (node (node (lf 7305658333200028598407) (lf 133051376877596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8633913990596238000266) (lf 132505178595533) (lf 13872528070710125068344)) (node (node (lf 3422740499) (lf 136351119769646) (lf 3422740499) (lf 3422740499)) (lf 9002857885867424759956) (lf 66526426882073) (lf 3408159)) (node (node (lf 32437539397643) (lf 14362083414) (lf 32437539397643) (lf 32437539397643)) (lf 516143) (lf 106390194929471084095537232) (lf 3539287)) (node (lf 811043) (lf 15638077641) (lf 139104396091597) (lf 3416479))) (node (node (node (lf 13624369291) (lf 126454441230366) (lf 13624369291) (lf 13624369291)) (lf 97318524510351) (lf 63228026183699) (lf 139104664395965)) (node (node (lf 46731190542357) (lf 138550679928886) (lf 46731190542357) (lf 46731190542357)) (lf 12282290327) (lf 51133398278171) (lf 3162419)) (node (node (lf 102814874558603) (lf 136354072559706) (lf 102814874558603) (lf 102814874558603)) (lf 614467) (lf 2007269) (lf 3359079)) (node (lf 1026919682631073954) (lf 120410416455883) (lf 132507057660081) (lf 95667175669776))) (node (node (node (lf 43433863536651) (lf 13825761358) (lf 43433863536651) (lf 43433863536651)) (lf 1080961229026328720) (lf 14832804051) (lf 8658034785)) (node (node (lf 87421443301523) (lf 13826023502) (lf 87421443301523) (lf 87421443301523)) (lf 1116994424628740264) (lf 53332555817045) (lf 3375425)) (node (node (lf 1279072873654468628) (lf 16913309820) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 1876181) (lf 62129454243881) (lf 3178861)) (node (lf 3825541159) (lf 7315529805) (lf 16309182643) (lf 86871619387416))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13087473688) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653543) (lf 13758980237) (lf 66528306159669)) (node (node (lf 87420906365067) (lf 786467) (lf 87420906365067) (lf 87420906365067)) (lf 63225610018867) (lf 14832803989) (lf 3162371)) (node (node (lf 118208171548823) (lf 786499) (lf 118208171548823) (lf 118208171548823)) (lf 1531963) (lf 68725987057749) (lf 3522881)) (node (node (lf 121508719763613) (lf 138553901154406) (lf 121508719763613) (lf 121508719763613)) (lf 56630687899719) (lf 128108608430249) (lf 3408241))) (node (node (node (lf 4764917767) (lf 102265050841116) (lf 4764917767) (lf 4764917767)) (lf 96218878664843) (lf 114363102445710) (lf 1990887)) (node (node (lf 6420178585566483398790) (lf 13087653934) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1482805) (lf 14564384979) (lf 3244303)) (node (node (lf 101715631349897) (lf 119860592590926) (lf 101715631349897) (lf 101715631349897)) (lf 102816283967642) (lf 6510338079) (lf 3408207)) (node (lf 88521357631641) (lf 5436416071) (lf 1941613) (lf 3252619))) (node (node (node (lf 900812294652502150) (lf 95668115193886) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906218155) (lf 132505178546321) (lf 16712016057)) (node (node (lf 14161191059) (lf 113261912113206) (lf 14161191059) (lf 14161191059)) (lf 11437260579666835947542) (lf 103971162662587912732344344) (lf 3178789)) (node (node (lf 50029859659787) (lf 131955757547606) (lf 50029859659787) (lf 50029859659787)) (lf 4228309039) (lf 1859683) (lf 3473755)) (node (lf 368681) (lf 8560262142083443769480) (lf 9298226494919463764140) (lf 3359103))) (node (node (node (lf 918828891648401546) (lf 138549069316126) (lf 918828891648401546) (lf 918828891648401546)) (lf 96768768688270) (lf 120410953375891) (lf 139104060407996)) (node (node (lf 47830433718291) (lf 119859250413626) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136281) (lf 12765570287405265141786) (lf 3408183)) (node (node (lf 102815008776331) (lf 15704342624) (lf 102815008776331) (lf 102815008776331)) (lf 1728707) (lf 1612345848116297798) (lf 3178857)) (node (lf 88858040197222780681601030) (lf 129206509461643) (lf 132506722107568) (lf 113259361976336)))) (node (node (node (node (lf 1597575) (lf 10201333784) (lf 1597575) (lf 1597575)) (lf 12416589993) (lf 15906480269) (lf 139104933028083)) (node (node (lf 96216999387271) (lf 15435874339) (lf 96216999387271) (lf 96216999387271)) (lf 63225878437907) (lf 52232775721043) (lf 3227907)) (node (node (lf 100615985488019) (lf 15435874371) (lf 100615985488019) (lf 100615985488019)) (lf 1414164371814563866) (lf 139103053766869) (lf 3227973)) (node (node (lf 10551816850382935736334) (lf 138554169589866) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 56630687883271) (lf 9150666052579048063144) (lf 3506545))) (node (node (node (lf 13355786375) (lf 117658213859356) (lf 13355786375) (lf 13355786375)) (lf 102816082649227) (lf 44535523123217) (lf 1892535)) (node (node (lf 97317584773263) (lf 11677728814) (lf 97317584773263) (lf 97317584773263)) (lf 12416622771) (lf 14430036119) (lf 3326231)) (node (node (lf 7969822186296669536392) (lf 126457662455886) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139100906021037) (lf 6376054863) (lf 3539279)) (node (lf 88521290514576) (lf 7047159881) (lf 68726792478765) (lf 3449251))) (node (node (node (lf 5033287691) (lf 13087522846) (lf 5033287691) (lf 5033287691)) (lf 15906218125) (lf 1728595) (lf 2072701)) (node (node (lf 12013756563) (lf 12214640694) (lf 12013756563) (lf 12013756563)) (lf 12416639155) (lf 119311441666201) (lf 3424553)) (node (node (lf 85231410240267290920763402) (lf 14630518874) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 175930450886712) (lf 8929278099347788546210) (lf 3375457)) (node (lf 1482915) (lf 58829979623499) (lf 13577380161132188991568) (lf 3473791))) (node (node (node (lf 43431850270731) (lf 12215148598) (lf 43431850270731) (lf 43431850270731)) (lf 132503030849709) (lf 1744981) (lf 778303)) (node (node (lf 47832447000599) (lf 126456320278586) (lf 47832447000599) (lf 47832447000599)) (lf 101717107974297) (lf 120410684874907) (lf 3359035)) (node (node (lf 120409073868939) (lf 16912449632) (lf 120409073868939) (lf 120409073868939)) (lf 1679555) (lf 15638257863) (lf 3342697)) (node (lf 100617059360903) (lf 8634058123378647646346) (lf 1666395641519816786) (lf 15369109520)))) (node (node (node (node (lf 1335443) (lf 133051108442136) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 12322848423588720623630) (lf 139104664330421)) (node (node (lf 113811198713999) (lf 16241279011) (lf 113811198713999) (lf 113811198713999)) (lf 133603213615283) (lf 52232641470535) (lf 3326211)) (node (node (lf 118209782210711) (lf 16107044931) (lf 118209782210711) (lf 118209782210711)) (lf 103916399648923) (lf 139103053766813) (lf 3162439)) (node (node (lf 88521357615255) (lf 136355683172466) (lf 88521357615255) (lf 88521357615255)) (lf 127007486189767) (lf 1630362445917470762) (lf 3473779))) (node (node (node (lf 11208417415) (lf 126454307012636) (lf 11208417415) (lf 11208417415)) (lf 6862972516324592599178) (lf 62128917192781) (lf 66528306077785)) (node (node (lf 7674638256168252850312) (lf 128654538260526) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16443187381) (lf 53332287348809) (lf 3391773)) (node (node (lf 32437673631771) (lf 136353267253326) (lf 32437673631771) (lf 32437673631771)) (lf 1135011022027194524) (lf 53332690051153) (lf 3424599)) (node (lf 319523) (lf 15638012103) (lf 132507057873101) (lf 3219847))) (node (node (node (lf 11476787339) (lf 10603986974) (lf 11476787339) (lf 11476787339)) (lf 1360121175480778766) (lf 63228026216531) (lf 1711438235534458972)) (node (node (lf 1220629) (lf 131953610063926) (lf 1220629) (lf 1220629)) (lf 100617327796375) (lf 1794139) (lf 3457327)) (node (node (lf 120407194837147) (lf 128657491050586) (lf 120407194837147) (lf 120407194837147)) (lf 21475885112) (lf 1876195) (lf 3490145)) (node (lf 1482925) (lf 58829174300683) (lf 13577380161132188991568) (lf 85771570872336))) (node (node (node (lf 43433863553039) (lf 1335363) (lf 43433863553039) (lf 43433863553039)) (lf 132503030833297) (lf 6241853525) (lf 8658067553)) (node (node (lf 84022336846697872777953286) (lf 136351925076026) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136901614297241) (lf 990912328639266970) (lf 3506491)) (node (node (lf 8043618171440365453450) (lf 16242221170) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1876169) (lf 1044962122311188646) (lf 3457387)) (node (lf 8486285992611741450374) (lf 6241755211) (lf 16443662547) (lf 133050571571216)))) (node (node (node (node (lf 4764803079) (lf 10469269532) (lf 4764803079) (lf 4764803079)) (lf 58827831894059) (lf 114912858300559) (lf 2040051)) (node (node (lf 96217938911367) (lf 16912769148) (lf 96217938911367) (lf 96217938911367)) (lf 6863008549520194945170) (lf 12617996333166656897094) (lf 3482023)) (node (node (lf 10330573028832560988180) (lf 16643981379) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 103366643826858) (lf 1135028616360984732) (lf 3162443)) (node (lf 87971601793174) (lf 127007486173319) (lf 129758144512202) (lf 3228021))) (node (node (node (lf 1122313) (lf 136349911810076) (lf 1122313) (lf 1122313)) (lf 8633913991695749628042) (lf 132505178595529) (lf 13872528070709319761976)) (node (node (lf 5570224147) (lf 138550143057966) (lf 5570224147) (lf 5570224147)) (lf 1499191) (lf 66526963769429) (lf 3440927)) (node (node (lf 50031738724379) (lf 14362124374) (lf 50031738724379) (lf 50031738724379)) (lf 516127) (lf 12987084341976450695256) (lf 3211609)) (node (lf 1368227) (lf 14027399305) (lf 139104396091565) (lf 3441021))) (node (node (node (lf 13624500363) (lf 128653464518686) (lf 13624500363) (lf 13624500363)) (lf 96218744414351) (lf 102157552558725185994768402) (lf 139104127525053)) (node (node (lf 117108257235091) (lf 12482797626) (lf 117108257235091) (lf 117108257235091)) (lf 828762948696850582) (lf 12765570287955625001034) (lf 3277107)) (node (node (lf 120407060603019) (lf 138553095848026) (lf 120407060603019) (lf 120407060603019)) (lf 680003) (lf 1892455) (lf 3408231)) (node (lf 1368103) (lf 129206509478091) (lf 132506789224625) (lf 100065222246416))) (node (node (node (lf 25840603750407) (lf 14362001443) (lf 25840603750407) (lf 25840603750407)) (lf 1080961229026295952) (lf 16443416787) (lf 1056889)) (node (node (lf 100615582834835) (lf 14362001475) (lf 100615582834835) (lf 100615582834835)) (lf 1116994424628740248) (lf 53332555817037) (lf 3408193)) (node (node (lf 103914654638235) (lf 128658296356966) (lf 103914654638235) (lf 103914654638235)) (lf 1026937276964864194) (lf 66527500755017) (lf 3244397)) (node (lf 7046766631) (lf 100344827939109294114947084) (lf 1099011914909499570) (lf 10939990040))))) (node (node (node (node (node (lf 1138823) (lf 113259898847256) (lf 1138823) (lf 1138823)) (lf 12416524455) (lf 14832771277) (lf 68727329415253)) (node (node (lf 96216999387275) (lf 1335392) (lf 96216999387275) (lf 96216999387275)) (lf 32439284424723) (lf 16443416725) (lf 3187075)) (node (node (lf 100615582834823) (lf 1597536) (lf 100615582834823) (lf 100615582834823)) (lf 32439015923739) (lf 53332555767837) (lf 3547567)) (node (node (lf 8117414155484147122316) (lf 131957099724906) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 56630687948871) (lf 136905372803273) (lf 3441009))) (node (node (node (lf 4765048839) (lf 10469531676) (lf 4765048839) (lf 4765048839)) (lf 129204361732267) (lf 113813011087502) (lf 1990871)) (node (node (lf 7600842263877932630150) (lf 113261375242286) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 3825639475) (lf 14564384967) (lf 3162391)) (node (node (lf 119309428072601) (lf 13825212494) (lf 119309428072601) (lf 119309428072601)) (lf 103916399665309) (lf 6376087639) (lf 3440975)) (node (lf 88521357631633) (lf 5973286983) (lf 68727060930667) (lf 3375481))) (node (node (node (lf 900812294652559497) (lf 100066161770526) (lf 900812294652559497) (lf 900812294652559497)) (lf 12685025453) (lf 941365585509941392) (lf 136905641238745)) (node (node (lf 10403111059) (lf 117659958689846) (lf 10403111059) (lf 10403111059)) (lf 11437260579666835849238) (lf 136903762043093) (lf 3195173)) (node (node (lf 50031738740763) (lf 133055269191766) (lf 50031738740763) (lf 50031738740763)) (lf 4228309023) (lf 63229100089443) (lf 3490139)) (node (lf 10773348927599370633250) (lf 1663051) (lf 9298240007367613317292) (lf 3383707))) (node (node (node (lf 918828892453707914) (lf 11677319203) (lf 918828892453707914) (lf 918828892453707914)) (lf 96768768655502) (lf 133605361344659) (lf 1139544861982818492)) (node (node (lf 30238650343447) (lf 12483035194) (lf 30238650343447) (lf 30238650343447)) (lf 8120639541) (lf 121510733439179) (lf 3424567)) (node (node (lf 120407194820747) (lf 16107044960) (lf 120407194820747) (lf 120407194820747)) (lf 1859779) (lf 1612345848116297766) (lf 3211625)) (node (lf 100617059377319) (lf 129207314768011) (lf 1085497268139327664) (lf 117657408552976)))) (node (node (node (node (lf 1204363) (lf 126454038577176) (lf 1204363) (lf 1204363)) (lf 11879653513) (lf 1695823) (lf 139104664576213)) (node (node (lf 113809185431687) (lf 15436374118) (lf 113809185431687) (lf 113809185431687)) (lf 92484965266054652776169490) (lf 48934106587207) (lf 3260675)) (node (node (lf 118208171532435) (lf 15436636262) (lf 118208171532435) (lf 118208171532435)) (lf 1414162721943142426) (lf 121510733455517) (lf 3260741)) (node (node (lf 10551960982613777399830) (lf 133057014022256) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 98530627489893313900199942) (lf 9150634525732254580904) (lf 3359091))) (node (node (node (lf 10134610055) (lf 119857237147676) (lf 10134610055) (lf 10134610055)) (lf 129205167055019) (lf 62128917192783) (lf 1761463)) (node (node (lf 114909770817679) (lf 11677769774) (lf 114909770817679) (lf 114909770817679)) (lf 12685058227) (lf 972895731106496662) (lf 3375385)) (node (node (lf 7969822190145161576584) (lf 128656685744206) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 139100906021021) (lf 6376054815) (lf 3162451)) (node (lf 88521290481808) (lf 7047028745) (lf 59930564993069) (lf 3473785))) (node (node (node (lf 11476770955) (lf 113260301500446) (lf 11476770955) (lf 11476770955)) (lf 1433647) (lf 50033618231379) (lf 14020102025498824900700)) (node (node (lf 14161240211) (lf 15369420854) (lf 14161240211) (lf 14161240211)) (lf 101717107859607) (lf 136903762026649) (lf 3359023)) (node (node (lf 87421711769747) (lf 14630559834) (lf 87421711769747) (lf 87421711769747)) (lf 175930450886712) (lf 860261) (lf 3408225)) (node (lf 1417385) (lf 58829040082955) (lf 1657395039200706664) (lf 3506559))) (node (node (node (lf 43431850270727) (lf 12482723875) (lf 43431850270727) (lf 43431850270727)) (lf 97318524493969) (lf 5973385299) (lf 210015311609918)) (node (node (lf 47830836371475) (lf 128655343566906) (lf 47830836371475) (lf 47830836371475)) (lf 136901614297269) (lf 120960977617098) (lf 3391803)) (node (node (lf 8043492070650799079562) (lf 15436914790) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1745091) (lf 15504007367) (lf 3359083)) (node (lf 127005875364007) (lf 8634058124478159274122) (lf 1666395641519816754) (lf 126453501706256)))) (node (node (node (node (lf 1597587) (lf 136349643374616) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 12322848423588720590862) (lf 9298276040563618513076)) (node (node (lf 96217938911371) (lf 16241680498) (lf 96217938911371) (lf 96217938911371)) (lf 102816619585683) (lf 52232641470487) (lf 3350935)) (node (node (lf 7895918115861830975622) (lf 16107724912) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103916399583387) (lf 139103053717661) (lf 3211591)) (node (node (lf 88521357615247) (lf 138554706460786) (lf 88521357615247) (lf 88521357615247)) (lf 113812943986823) (lf 1630362445917274154) (lf 3506547))) (node (node (node (lf 13355901063) (lf 128653330300956) (lf 13355901063) (lf 13355901063)) (lf 8633913991695816810658) (lf 53331750363153) (lf 13872528070710125199448)) (node (node (lf 1204243) (lf 131953073193006) (lf 1204243) (lf 1204243)) (lf 12685058197) (lf 66526963769431) (lf 3522845)) (node (node (lf 50029859676187) (lf 138552290541646) (lf 50029859676187) (lf 50029859676187)) (lf 516155) (lf 70925010313297) (lf 3473751)) (node (lf 352291) (lf 13490512009) (lf 139104127639757) (lf 3375485))) (node (node (node (lf 13624270987) (lf 10604027934) (lf 13624270987) (lf 13624270987)) (lf 11142112669538808283150) (lf 50033618214931) (lf 139104664527069)) (node (node (lf 15944596496403) (lf 133053121708086) (lf 15944596496403) (lf 15944596496403)) (lf 12282388647) (lf 52233044189259) (lf 3506479)) (node (node (lf 102814874558611) (lf 131956025983066) (lf 102814874558611) (lf 102814874558611)) (lf 1597507) (lf 1908965) (lf 3514795)) (node (lf 1876141) (lf 58829979607051) (lf 132507057856721) (lf 86871082516496))) (node (node (node (lf 25840603750411) (lf 1597603) (lf 25840603750411) (lf 25840603750411)) (lf 132503030800529) (lf 7852499029) (lf 1056893)) (node (node (lf 84023517438318590189256710) (lf 138550948364346) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 136901614280857) (lf 120410617757850) (lf 3522875)) (node (node (lf 8043618172539877081226) (lf 16643981413) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1745101) (lf 1908841) (lf 3506539)) (node (lf 8486322021408760414342) (lf 7315497035) (lf 16443662515) (lf 136349106503696)))) (node (node (node (node (lf 1543626759) (lf 10940022812) (lf 1543626759) (lf 1543626759)) (lf 58827026554891) (lf 113813078204559) (lf 2040039)) (node (node (lf 113810124955783) (lf 100067235512366) (lf 113810124955783) (lf 113810124955783)) (lf 8929061901273753084066) (lf 12617996333166656897046) (lf 3514795)) (node (node (lf 10330573028832560988168) (lf 16644595832) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 103366643826842) (lf 6510338139) (lf 3244363)) (node (lf 87971601793166) (lf 8486466154191170060422) (lf 129758144512170) (lf 3277173))) (node (node (node (lf 22541666230281) (lf 138548935098396) (lf 22541666230281) (lf 22541666230281)) (lf 7315234859) (lf 114912858284177) (lf 16712114409)) (node (node (lf 5570453523) (lf 102266795671606) (lf 5570453523) (lf 5570453523)) (lf 31339772796951) (lf 53332287332377) (lf 3473695)) (node (node (lf 32437673615379) (lf 15369683030) (lf 32437673615379) (lf 32437673615379)) (lf 4228341815) (lf 12987084341976450695248) (lf 3359067)) (node (lf 1400995) (lf 15638143177) (lf 132507057627309) (lf 3473789))) (node (node (node (lf 7453250302387237781643) (lf 131951999451166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 792729753094504590) (lf 120410953392339) (lf 139104597410012)) (node (node (lf 810733705035423890) (lf 13087752250) (lf 810733705035423890) (lf 810733705035423890)) (lf 1515577) (lf 12765570287955625000986) (lf 3309875)) (node (node (lf 120409073885339) (lf 827488) (lf 120409073885339) (lf 120409073885339)) (lf 811075) (lf 57731273482311) (lf 3424615)) (node (lf 56628540153895) (lf 129207314784459) (lf 132506990739664) (lf 102264245534736))) (node (node (node (lf 43433863667727) (lf 14362632278) (lf 43433863667727) (lf 43433863667727)) (lf 1080961228892078224) (lf 14832836821) (lf 8657969249)) (node (node (lf 118207768879251) (lf 14362894422) (lf 118207768879251) (lf 118207768879251)) (lf 9150418326558640242840) (lf 68725987057755) (lf 3440961)) (node (node (lf 121506840682651) (lf 131956831289446) (lf 121506840682651) (lf 121506840682651)) (lf 1630279) (lf 66527500754985) (lf 3309933)) (node (lf 7046897705) (lf 14027432139) (lf 2007157) (lf 95667712540696))))) (node (node (node (node (node (lf 1204359) (lf 117657945423896) (lf 1204359) (lf 1204359)) (lf 11342766217) (lf 15906513101) (lf 68727329415221)) (node (node (lf 113809185431691) (lf 1335397) (lf 113809185431691) (lf 113809185431691)) (lf 63225878470707) (lf 9003002018649834406036) (lf 3195139)) (node (node (lf 118207768879239) (lf 1597541) (lf 118207768879239) (lf 118207768879239)) (lf 1414164371814629418) (lf 53332555702301) (lf 3178821)) (node (node (lf 1302559) (lf 133056611369066) (lf 1302559) (lf 1302559)) (lf 47834057990151) (lf 136905372803241) (lf 3457393))) (node (node (node (lf 9597689991) (lf 13087506460) (lf 9597689991) (lf 9597689991)) (lf 102815948431499) (lf 1712209) (lf 1990839)) (node (node (lf 7600842271574514024582) (lf 117659421818926) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 7852171315) (lf 14430134471) (lf 3211543)) (node (node (lf 7969714099905612644488) (lf 13825253454) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100906021045) (lf 6376087631) (lf 3457359)) (node (lf 88521357598865) (lf 7047028807) (lf 62129722712109) (lf 3408249))) (node (node (node (lf 1138699) (lf 102265185058846) (lf 1138699) (lf 1138699)) (lf 15906250925) (lf 1080978823360118928) (lf 136905641238713)) (node (node (lf 12013723795) (lf 119858981978166) (lf 12013723795) (lf 12013723795)) (lf 11437260579116744491030) (lf 119311441764505) (lf 3326245)) (node (node (lf 50031738707987) (lf 136353804124246) (lf 50031738707987) (lf 50031738707987)) (lf 4228243487) (lf 8634112179769926238370) (lf 3539291)) (node (lf 1384611) (lf 50033081294923) (lf 1974385) (lf 3408255))) (node (node (node (lf 918828892453732493) (lf 11678277678) (lf 918828892453732493) (lf 918828892453732493)) (lf 96218677297294) (lf 8929188018558074372242) (lf 1056863)) (node (node (lf 47830836387863) (lf 12483076154) (lf 47830836387863) (lf 47830836387863)) (lf 8120639529) (lf 121510733439131) (lf 3473719)) (node (node (lf 120409073901723) (lf 16241279072) (lf 120409073901723) (lf 120409073901723)) (lf 11953940565911115726914) (lf 1612345848116068390) (lf 3260777)) (node (lf 96218610196615) (lf 8043708269824413548682) (lf 1990771) (lf 119856431841296)))) (node (node (node (node (lf 1335435) (lf 128653061865496) (lf 1335435) (lf 1335435)) (lf 15637815465) (lf 12322848423588720623686) (lf 139104933028053)) (node (node (lf 96217938927759) (lf 15704809578) (lf 96217938927759) (lf 96217938927759)) (lf 102816619602099) (lf 48934106587159) (lf 3285391)) (node (node (lf 100615985488007) (lf 15704342595) (lf 100615985488007) (lf 100615985488007)) (lf 11584834533905444192282) (lf 139103053766861) (lf 3293509)) (node (node (lf 10551960982613777399822) (lf 136355548954736) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 98531217785703672605851654) (lf 59930565173291) (lf 3391859))) (node (node (node (lf 11208351879) (lf 10469769244) (lf 11208351879) (lf 11208351879)) (lf 129204361715851) (lf 53331750412305) (lf 1117025763931635894)) (node (node (lf 114910844690577) (lf 15369355310) (lf 114910844690577) (lf 114910844690577)) (lf 16443154611) (lf 1777753) (lf 3522841)) (node (node (lf 7969822190145161560200) (lf 131955220676686) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 139100905971869) (lf 6375989279) (lf 3359063)) (node (lf 88521156264080) (lf 14027399367) (lf 110016824881924623227781164) (lf 3506553))) (node (node (node (lf 13624254603) (lf 117658348077086) (lf 13624254603) (lf 13624254603)) (lf 1360121175480811558) (lf 63227757764691) (lf 1711438235534524524)) (node (node (lf 14161436819) (lf 126456051843126) (lf 14161436819) (lf 14161436819)) (lf 12416639143) (lf 136903761928345) (lf 3408175)) (node (node (lf 87421711769739) (lf 15369715802) (lf 87421711769739) (lf 87421711769739)) (lf 21475885118) (lf 893029) (lf 3440993)) (node (lf 1482921) (lf 58829979639883) (lf 1657395039200706640) (lf 3539327))) (node (node (node (lf 25840603766799) (lf 12483584058) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849705) (lf 6241820755) (lf 8658067577)) (node (node (lf 47830836371463) (lf 131953878499386) (lf 47830836371463) (lf 47830836371463)) (lf 101717107875993) (lf 120960977617050) (lf 3440955)) (node (node (lf 8043618172539944263826) (lf 15705350250) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 1679561) (lf 15504007335) (lf 3391851)) (node (lf 127005338427527) (lf 1679437) (lf 1666395641519685682) (lf 128652524994576)))) (node (node (node (node (lf 873787397950750854) (lf 138548666662936) (lf 873787397950750854) (lf 873787397950750854)) (lf 58827026571307) (lf 12322848423038629232654) (lf 9150688575524852891828)) (node (node (lf 113810124955787) (lf 16643981347) (lf 113810124955787) (lf 113810124955787)) (lf 133603213631667) (lf 47834326425623) (lf 3416479)) (node (node (lf 7896026202252887867526) (lf 16241279043) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 102816351084699) (lf 139103053652125) (lf 3260743)) (node (node (lf 88521357582479) (lf 138555109113976) (lf 88521357582479) (lf 88521357582479)) (lf 118210990497927) (lf 1630361895557480490) (lf 3539315))) (node (node (node (lf 13356032135) (lf 131951865233436) (lf 13356032135) (lf 13356032135)) (lf 8633859947400709554314) (lf 62128917192721) (lf 13872528070710125199416)) (node (node (lf 3422724115) (lf 133052584837166) (lf 3422724115) (lf 3422724115)) (lf 16443220149) (lf 53332287348761) (lf 3359007)) (node (node (lf 50029725442067) (lf 119861129461846) (lf 50029725442067) (lf 50029725442067)) (lf 516151) (lf 70925010280529) (lf 3490135)) (node (lf 417827) (lf 14564335817) (lf 139104127639725) (lf 3391869))) (node (node (node (lf 11476885643) (lf 15369224222) (lf 11476885643) (lf 11476885643)) (lf 97318524510375) (lf 63227757748243) (lf 139104664527037)) (node (node (lf 29139004497941) (lf 136351656640566) (lf 29139004497941) (lf 29139004497941)) (lf 12282388631) (lf 52233044189211) (lf 3522863)) (node (node (lf 120407060603027) (lf 133055537627226) (lf 120407060603027) (lf 120407060603027)) (lf 581699) (lf 1941733) (lf 3539297)) (node (lf 1876149) (lf 99739700883462732043010058) (lf 132507057856689) (lf 10939924496))) (node (node (node (lf 43432789794827) (lf 13825064995) (lf 43432789794827) (lf 43432789794827)) (lf 797232803100295312) (lf 14564368595) (lf 8658034801)) (node (node (lf 84023517546404981246148614) (lf 13825065027) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 136901614182553) (lf 1810525) (lf 3350935)) (node (node (lf 1286173) (lf 16644874360) (lf 1286173) (lf 1286173)) (lf 1876173) (lf 66528037642343) (lf 3539307)) (node (lf 1384489) (lf 6241787981) (lf 16309313747) (lf 138548129792016)))) (node (node (node (node (lf 2617368583) (lf 95667980976156) (lf 2617368583) (lf 2617368583)) (lf 58827831861259) (lf 114363102478534) (lf 2040023)) (node (node (lf 113811198697607) (lf 102266258800686) (lf 113811198697607) (lf 113811198697607)) (lf 8929043885775664726162) (lf 12617996333166656798742) (lf 3547567)) (node (node (lf 101715631349911) (lf 16913031292) (lf 101715631349911) (lf 101715631349911)) (lf 103366643761306) (lf 6510338135) (lf 3440973)) (node (lf 87971601760398) (lf 8486466157489704943750) (lf 129758144315562) (lf 3309941))) (node (node (node (lf 756688309946753158) (lf 10603487262) (lf 756688309946753158) (lf 756688309946753158)) (lf 11879686315) (lf 132505178595473) (lf 16712114393)) (node (node (lf 10134659219) (lf 12214362166) (lf 10134659219) (lf 10134659219)) (lf 30239992635415) (lf 66526963769417) (lf 3490079)) (node (node (lf 50029859659795) (lf 126458199326806) (lf 50029859659795) (lf 50029859659795)) (lf 4228341807) (lf 12987084341976450662480) (lf 3391835)) (node (lf 1466531) (lf 14564270217) (lf 9298240007368016167084) (lf 3506557))) (node (node (node (lf 24740957888523) (lf 133051511095326) (lf 24740957888523) (lf 24740957888523)) (lf 96768768688294) (lf 133605361361107) (lf 139104597409980)) (node (node (lf 954862087519248530) (lf 113262180548666) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825655833) (lf 12765570287955624935450) (lf 3326259)) (node (node (lf 102815008776339) (lf 1876064) (lf 102815008776339) (lf 102815008776339)) (lf 1630403) (lf 57731273482279) (lf 3457383)) (node (lf 30239724199943) (lf 129207314800843) (lf 132506990739632) (lf 9664225296))) (node (node (node (lf 81604190059559036492267526) (lf 14630469667) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 1466419) (lf 16443449557) (lf 1056881)) (node (node (lf 87421443301511) (lf 14630469699) (lf 87421443301511) (lf 87421443301511)) (lf 1116994424628641944) (lf 53332555816989) (lf 3473729)) (node (node (lf 121506840682645) (lf 133056342933606) (lf 121506840682645) (lf 121506840682645)) (lf 47834058006599) (lf 108807751488355205353373736) (lf 3285391)) (node (lf 7046766601) (lf 14832738507) (lf 68727597867123) (lf 100065759117336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26661ab835d0ac5 0x266e0d981b90ac9 0x10824cec3b706f5 0xebc210499f884e) (w 0x1f143ac49a1884a 0xd442b486f91347 0x269e3e286b6934b 0x1eac36849a98df2)) (q (w 0x25842bb89689357 0x26be260880c935b 0xd3a4d8c7c50df1 0x26ce0c689a99352) (w 0x130440849b5828a 0x1c0a4dbc98f12ca 0x26bc4b047038d3e 0x1eac3d449af9302))) (q (q (w 0x1e124ddc6fd1373 0x17444dec7a90f56 0x13461db84d0937f 0x1b324e0c4cb06f5) (w 0xcdc44e49c38f8a 0x1eac3a749c58672 0x14fc4e4c7a9138f 0x14fa4e6c6391397)) (q (w 0x15dc2e849cf8a46 0x1e144e7885913a3 0x15dc31a49cf8e9e 0x269e4d3874a93a7) (w 0x273e3d48699139d 0x1a744eac7cd0cd9 0x27660c889d78d7e 0x1a844edc7c30cd9)))) (q (q (q (w 0x1e924efc7a513bb 0xba431c49e18f8a 0x1a643d4863893c7 0x1d2c3e287c293cb) (w 0x27a629f89e78cda 0x1baa4f5c9a30f49 0x10dc3f649ed8f8a 0x10dc3ea47ed92fa)) (q (w 0x27c64ef863893df 0x1d7a4f9c9bb06a1 0x27de2b489f58d36 0x1b324fcc9df13a5) (w 0x9544fdc3511362 0x27864f086e093fb 0x27fe1b083650b35 0x108c500c3fd1339))) (q (q (w 0x28163e287809407 0x18e2503c33513d1 0xcd44ed4a099392 0xeec01c49db8d42) (w 0x1a7c3604a0b8836 0x283637c834e8d83 0x19b43e18a0f8d42 0x99a509c3351423)) (q (w 0x270c5064a15845a 0x26fc4e94a0d84a2 0x1e024dfc577086e 0xdf421249c39386) (w 0x28664fd824e942f 0x211a50dc37d0845 0x14fa50ec843045a 0xcdc45e4a1f886e))))) (q (q (q (q (w 0x147c49b4a21866a 0x14944a54a238a3a 0x63a512ca231272 0x280c2124a27828a) (w 0x147429188509407 0x252c29488529453 0x86c1284a299452 0x28b619a889e9457)) (q (w 0x68c4154a2f8672 0x24dc40384ff1463 0x14fc29e84b50982 0x6fc14c80169467) (w 0x1b663d886d8946b 0xb0251bc1130341 0xcfc50c4a3985c2 0x172c5028758867f))) (q (q (w 0x19bc2d285770ace 0x18ec4de85cc9433 0x28ee33785a50aee 0x1a8451ec6f90699) (w 0x2906155829a947f 0x290e12082430cbd 0x1772522c9ed0df1 0x1be41a44a478b62)) (q (w 0x199c1a74a498d42 0x2936196831c9497 0x66c08081031189 0x2946050819c949f) (w 0x294e47e887d002d 0x295644e80a11185 0x23044358095002d 0x1a843da4a57913a)))) (q (q (q (w 0x296e366825294b3 0x1c0452ec335069d 0x297e29e87530d3a 0x1c04530c7550ea5) (w 0x1c9a532c53d14c7 0x1a8452d47278f12 0x1052534c6f914cf 0x29ae3a586a10e42)) (q (w 0x202a536c68110a5 0x1d543944a6f8d02 0x1b9236ac6d50e53 0x1ee437d4a718d32) (w 0x29d61a78a738f6e 0x5a19ec33d108d 0x1cf253bc15702b6 0x29ee3a58a798f8a))) (q (q (w 0x1bb2379c69d0de5 0x1bcc3a24a7d8f72 0x2394196896a8de7 0x2a0634088e494ff) (w 0x2a0e340867512d5 0x238a542c6811295 0x2a1e46e886f14ee 0x2a264808881002d)) (q (w 0x2a1c0ae815502b2 0x2a2e53c87b4950f 0xd3a546c339069d 0x247c00b4a8f94ca) (w 0x241400b4a919136 0x21bc00b4a93910a 0x1a543884a9591ba 0x5a54bc6c706ce)))))) (q (q (q (q (q (w 0x1f243364a9988c6 0x13c254dc6990f93 0x270254ec50f07b2 0x28449144c7898e) (w 0x1edc32849c19152 0x2a2404b8922953f 0x1b4e34d86d29543 0x2a8e54980971249)) (q (w 0x21f44908097002d 0x2a96551851f11fa 0x2a9e290852b1271 0x10742564aa5954a) (w 0x249405088aa9553 0x2a6654c84f49557 0x147c49080a1114d 0xf8402e4aad9556))) (q (q (w 0x5ba557c9251526 0x5a0b7c171001a 0x22261bd81719112 0x584558c165002d) (w 0xd841b184ec9567 0x257c28e894e956b 0x25ac28e895a956f 0x2aee3e286e09573)) (q (w 0x232431c89e10589 0x26ec31c4abd92d2 0x2aee55d86f89377 0x1ecc3844abf858a) (w 0x130e26183670e76 0x1cee2ab85590cb9 0x1aec560c7ab0e65 0x1cba562c49f1587)))) (q (q (q (w 0x2b263d28ac78f8a 0x2182565ca710d75 0x277437c4acd85c2 0x23044358016959f) (w 0x1b5e34f86d695a3 0x2b043924ad384a6 0x2b5e170894695ab 0x143c1bd4ad9918a)) (q (w 0x231425a88d695b7 0x2b1c3a54add9192 0x2b8629e849f15bf 0x1afa571c7b90f6d) (w 0x1bac184469d8d3a 0x25a235fc6f90d42 0x2b9e4648ae585c2 0x98a574c0a10341))) (q (q (w 0x21f40ec4aeb8142 0x1c1c1b34aed927a 0x2bc637d834e95df 0x1b1a579c2d904cd) (w 0x99a34ac1c50d2a 0x32c164801700a2 0x1b1e110831f0636 0x13ba57ac3371089)) (q (w 0x2540ce4af78192 0x2bee07c819a95f3 0x147c4294afd82be 0x298c1a74aff8a5a) (w 0x2c0e380834e9603 0x2382582c1670341 0x2292583c8e50a3e 0x2a22584c097012a))))) (q (q (q (q (w 0x2c2e0b3816302be 0x682586c22d04bd 0x2c460b18b0f812a 0x2c4e19c833714a9) (w 0x58c0af833715a1 0x29965328352962b 0x2c5e0b1815f002d 0xd4a58cc22d0b3d)) (q (w 0x2c764648b1b957e 0x1b8a58fc3371191 0x2c8e1848b2194fa 0xd3a504ca090a81) (w 0x147c29e4b2594d2 0x2ca63e28720964f 0x1ee439f4b2b8e96 0x1374596c7310e7f))) (q (q (w 0x2cc6565818a965f 0x1cba599c67b10c1 0x1c9c35e4a499492 0x19cc3378968966b) (w 0x1a0433d8968966f 0x2cee34089389673 0x94c4d5c9ab0dc9 0x107c02a80a2967b)) (q (w 0xd7c1ce40a38846 0x2d065628190967f 0x99a5a1c3e109d9 0xce44214b4583da) (w 0x228c00b4b478676 0x21e400b4b4990ce 0x148c4274b4b91f2 0x21625a6caff1272)))) (q (q (q (w 0x216a5a7c9610a46 0x258a5a8c85f0a8a 0x148c4b38b538a8a 0x14242a04b5596a2) (w 0x2d5e429881910c6 0x2d6642b852312bd 0x2d6e44285231081 0x2645aec22b04c5)) (q (w 0x7ce0dd81f296bf 0x17842ef83b90b19 0x2164099883296c3 0x1d543e64b6391d6) (w 0xedc1de85e28f9b 0x2d9e34d878696cb 0x2da645384b51171 0x20bc4b585011295))) (q (q (w 0x155c20385c496d7 0xdc41ba844896db 0x1ea42ff863896df 0x1e14311869912ce) (w 0x199c51d85cf12c2 0x26b42e54b718b4a 0xb7425c8b7096e7 0x1db25bac51f12d2)) (q (w 0x2de63d28b778f8a 0x17fc1e286390b2a 0x188c2b88967084a 0x26f431d4b7b8cce) (w 0x26b45bec5cb137b 0x16944b4866716f6 0x26b42b8842296f7 0x1e042e785cd084e))))))) (q (q (q (q (q (q (w 0x232416286e10d42 0x19ac33381db059e 0x14ac28f892505ba 0x3fc07c8ab096ff) (w 0x9f25c0c19f033a 0x994133820b047e 0x202c5c081a716fe 0x122451284b90922)) (q (w 0x2844428969120a 0x2bfc295851f124a 0xe6c2114b7f8b8e 0x28ec549842712c2) (w 0x6840b0816516e2 0x289416e8b81023e 0xbfa5b8c885120a 0x18ac2b882650416))) (q (q (w 0xb7451d89609707 0x2dd421384231706 0x16945bf8b711016 0x249405089690912) (w 0x28ee57f852b0a3e 0x994133826b0471 0x5940b381170066 0x6745c082d1018a)) (q (w 0x54c0d04b71833e 0x9c417f81af05a2 0x10e42f14b758416 0x18ec5b085750b86) (w 0x1a844b387a50c46 0x74c55e86e10bfe 0x232417e80eb058a 0x9940ed8205059e)))) (q (q (q (w 0x199c40584b916ea 0x257c4b482dd0cd6 0x258c51d896516e2 0x14ac49280a112d6) (w 0x289428f8905110a 0x17ea17ec48915fe 0x151c31782b309d6 0xdc0f781d9084a)) (q (w 0x99c105826b059e 0xc2410a827f04c6 0x1be435086eb0616 0x59c54988e5069a) (w 0x684098816102ca 0x25945b882fd023e 0x19ac33380a11476 0x12245128aff05ba))) (q (q (w 0x22142958925120a 0x147c4b1896b12be 0x1a84375830a83df 0xd4447286f90436) (w 0x47c0d0813102ce 0x289416e866b0cce 0x28ee10d830a85fb 0x19ac098816711ca)) (q (w 0xc7415882fa96ff 0x188c4b3828711ca 0xb0c0f0827f12c2 0x38416888c9058a) (w 0x1b843758b7f0342 0xbea5c1c2dd0cd6 0x189c17dc2ff039e 0x1e9431c85ff12ce))))) (q (q (q (q (w 0x202c25c8b830d42 0x2bfc16e866705fa 0x25ac4b48489144a 0x147c0f788ab12c6) (w 0x150c2fd896685fb 0x18e42cb85fd0bfe 0x1e943b983c509d6 0x86c350869b084a)) (q (w 0x1bac37884b9006a 0x202c08b88e51482 0xb44062816716fe 0xbf40cf819d1702) (w 0x289457f82dd0cce 0x24944b489050912 0x258c4b588850a56 0xbf628f81ef1156))) (q (q (w 0x7842fd85fd1579 0x199c31189610a8e 0x257c44289050cd6 0x1a5c54f42ff9192) (w 0x27ca520c6390f4e 0x2a7e16e866b0cce 0x9442f5858f0c9d 0x1a5c366878d0f6e)) (q (w 0xd4437c86fb0d42 0x17fc54f86390916 0x25a416e866b0cce 0x29a41a84a9f8a3e) (w 0x784534c66b0cce 0x259c31189611707 0x258c16e88c9153e 0x122c31c4a9f8a3e)))) (q (q (q (w 0x1a643c687a90bd6 0xd4437c86fd0d42 0x259c4b085ff0a8a 0x1a454f86270c56) (w 0x258c0f788ab05fa 0x199c28f896912d6 0x17720f7c2dd0cd6 0x32c14f42fd8832)) (q (w 0x173254fc31b063e 0x1eac3c84b859386 0xc242f686ef170f 0x90c2e14b89850e) (w 0x177c12f8b8b880e 0x7844b288ab0bc6 0xb042ba89ad03b6 0x1a5c3d286e30c6e))) (q (q (w 0x17b43c6878f0d42 0x15144af866b0cce 0x25ac2ff896312c2 0xff41f54b8d92d2) (w 0x2e462118b8f884a 0x25925c9ca050ed9 0x2e562d185a50bbe 0x26b42c98b790c6d)) (q (w 0x2e5e4b486670b4a 0x2e6633586670695 0x16a423683ab0985 0x164c2f586390c6e) (w 0x1a643b6878d0f52 0x2e6437c86fd0d42 0x240c333831b042a 0x18a44b0854512ba)))))) (q (q (q (q (q (w 0x18944b385ff12c6 0x1e321d5c9691272 0x17b437c84c38f8a 0x2394143834b0b53) (w 0xbe415582b10756 0xb7433586670416 0x18a44b085451192 0x18944b385ff12c6)) (q (w 0x18b417d811912d2 0x8445b043ab9272 0x164c4b285a3172a 0x2e6e4af82dd172e) (w 0xccc0a8815d1451 0xc8c15882f9039a 0x2e2c2ef4b9d8636 0x1e9431b85750bc6))) (q (q (w 0x2e6c4b2876d0d42 0x23945ce8215172e 0xeac5c6827f050e 0x25844b385450bfe) (w 0x18b431486251192 0x25a44af896b12c6 0x7bc16e86671272 0xac40d183328757)) (q (w 0x40c0b3831d0336 0xbec43089591717 0x101c2e14b8d8c5a 0x74410885e30bbe) (w 0x101c2c685e29737 0x75c5b085c306de 0x18a43168b9b05f2 0x248c1cc8422973f)))) (q (q (q (w 0x2e860b38b171382 0x5c1cc809f0845 0x28a4426884b02d2 0x2e825d1c5230a42) (w 0x14745d181671202 0x2e3a5d0c24d0a42 0x270449189010732 0x164a5c7c1671616)) (q (w 0x16942bb85cb1726 0x216c5a78b5110ba 0x2e842138b8f1727 0x199c02b8237049a) (w 0x6f429185210a3a 0x2e8e3128629042a 0x66a5c9c6671725 0x1db25d2c1030346))) (q (q (w 0x164c4d8c34d1362 0x2d3c5a8885d0b4a 0xac41998ba510b6 0x19ac3338ba3063a) (w 0x18a410a852305ba 0x11742564ba38c4a 0xdec26381070732 0x5a421d8439002e)) (q (w 0x2e3c514884d1096 0x15c11b824d1742 0xbe40eb82b1063a 0x148428e8b9f0416) (w 0xbec0de83ab0a46 0x2e2c4314b8f8c5a 0x2e345c78ba31572 0xbec1d585230a3a))))) (q (q (q (q (w 0x74c17c4b8b8c5a 0xffc1f44b8d839a 0x2845c7c4ef09ea 0x27ba5d0c24d1382) (w 0x213442e8b930126 0x9945d0886110c6 0x82c1028237173e 0xc5c17c800d002a)) (q (w 0x2e2c155829f019e 0xeac29185210a3a 0x18943148215037a 0x10924f7c62d171a) (w 0x28a442684f5094e 0x6825c5c5230a42 0x16c0298b8b0206 0x2e344f7823900ae))) (q (q (w 0x6f41d5862d05f6 0xb4408f811693df 0x3402981a1033a 0x47c17d4b93800a) (w 0x2e8e0d0819d05a2 0x2e345d3c2950639 0x294c11b823b0482 0x2e4c5d1809d0142)) (q (w 0xb3c1324b93837a 0x8ec11f8b8d0142 0x2e4c02b81670472 0x27bc5128b4d1242) (w 0xeac29081ef037a 0x1a9c08c80f493df 0x1a245ba88c5058a 0x1a1c5b8862703b6)))) (q (q (q (w 0x250c4a2826704c6 0x16942ff88a70006 0x194410d821f016e 0xc2418581790ca6) (w 0x1b8437586b30f6e 0x1be437d86a10d2e 0x20ac00c8509069a 0x5940a98b0714a6)) (q (w 0x23ec4a0816702c2 0x23f44a3894910f6 0x19ac3338a2510fa 0xeac29181ef05ba) (w 0x16a205bc13113de 0xd442ff82870a8a 0x237c49a892d0b53 0x230c49889331256))) (q (q (w 0x5cc25684eb084a 0x8140fa8007006e 0xb74335866704ce 0x1ace31286290c5a) (w 0xcfa5b8c20b04ed 0x237c49681e10436 0x199c461892b114a 0x2dd610281f0867f)) (q (w 0x12b25c9c3990071 0x28625d4c35f06c6 0x12b40f0843706fa 0x25444aa87e71152) (w 0x2ae4463895312b2 0x2e4c00b8161019a 0x2dc45cf833f16ea 0x148428e82dd0d66)))))))) (q (q (q (q (q (q (q (w 0x2e3431489ef0756 0x2ea40d181a70246 0xbec081819f024a 0xbe2091c0b70c5a) (w 0xa7a17cc1c70396 0x18945ce815f0556 0x238a359c62d05f2 0x25644a889570b52)) (q (w 0x59455c88c712a6 0x189417c86b30246 0x199c05b862d0c52 0xeac28e82dd0cd6) (w 0x2e0c4e040b793de 0x48e03485210a3a 0xdac5cf8449083d 0x2dc41af836106d2))) (q (q (w 0x2740508091002e 0xbe631682f9171a 0xbe45a5809b067d 0x1441d5852105ba) (w 0x27bc3598629016e 0x48c463433f8c5a 0x18a419f816112a2 0xeac28e82dd0c5a)) (q (w 0x27400b433f816e 0x23f449081610b53 0x14419f8a2510fa 0xeac29081ef016e) (w 0x66c0c18332816f 0x33c0638b8d09de 0xc8c18f82ab0596 0x1b34128821b11c2)))) (q (q (q (w 0x294c1a886f90d42 0x19ac3338941155a 0xeac29081ef05ba 0x27404b806913de) (w 0x2aa219fc0b71746 0x118c0cd84f5024a 0x18b417c82fb021a 0x2dc5d18097067e)) (q (w 0xbe6539834c824b 0x20a419fc5090ca2 0xbec4988ba50bfe 0x24cc49a862d0c4a) (w 0xb7433586671242 0x7844a846b38a42 0x18b43148a69118e 0x28409288a9144a))) (q (q (w 0x2dc5d180690d66 0xeac28e81ef05ba 0x49626384ac816f 0x3f427a83d9083a) (w 0x2e0c42141ef88c6 0x2866034809f0d67 0x286400b80990d65 0x2114425806903de)) (q (w 0x15dc2e546b38c5a 0x21743c08a738b4a 0xdec3c6843b0d42 0x109c225845d0bd6) (w 0xe640838423095a 0x189442f85ff0cce 0x2a7a554c84b098e 0x344155829d0666))))) (q (q (q (q (w 0xe441bd80db0a1a 0x118c07e84ef095a 0xf642638aa9002e 0x2d645148b8b07c2) (w 0x1484426886316b6 0x189431685231096 0x1acc5a68629169e 0x2d6c5ac8a2905ba)) (q (w 0x2d3c2918521109a 0x213206dcb4d0c52 0xa7629185211432 0xcfe3358667067d) (w 0xa7421283d91551 0xcfc40c8a770732 0x2d4442f85ff01b6 0xbec5c68845169e))) (q (q (w 0x212c31686290c4a 0x2d6c431885b109a 0x21845a68a2916b2 0x148416e89ef016e) (w 0xc8a05bc3ab0a46 0x9fc143884702ba 0x1e342cb85ed042a 0x18e43d286a10eda)) (q (w 0xf6455487f90982 0x199c1cc8425078a 0x18b44228521109a 0x148c312885f0bfe) (w 0xeae5bb87b481b7 0x21742d2864d0b22 0xdec1c884230876 0x118c27784f70a1a)))) (q (q (q (w 0xf141f083d9002e 0x199c06d8a771716 0x21345ad8b591452 0x18a45a7884b0a42) (w 0x2d34312885f0bfe 0xc8c42340db8a46 0x17b410a827f050e 0x1a843b6878d0b2e)) (q (w 0x1fe426086390f4a 0xf141f0801703de 0x212c290884d0cce 0x189442f862d108a) (w 0x29cc42e46b38a46 0x1014213837b0876 0x28a4f7c84b0cce 0x1a843c089ef094e))) (q (q (w 0x5c3c680870132 0x112c231845d0bd6 0x29dc35984f509e2 0x17fc4258521109a) (w 0x28e291862510be 0x17ac50cc4c30f01 0x107c225845d13de 0x217c2ff84f509e2)) (q (w 0x19ac52d49ef8c4a 0xf0c22e837a94b7 0x18dc2578575095a 0x296c35087a50c72) (w 0x212c33383d90836 0x1ee43714a5b80d2 0x17b41608a738f1e 0x5744238b75850e)))))) (q (q (q (q (q (w 0x210c0f08a5b13de 0xe6404f8027005a 0x28a433580db0146 0x14844268b5b16b2) (w 0x18a45a7862d108a 0x2d34312885f0bfe 0x29643c640a38a46 0xa1c06dc5ed0ca2)) (q (w 0xe6421249ef8cce 0x282252dc01714b3 0x108c3fc84270982 0x213433383991552) (w 0x189442f85ff0a42 0x2172504c5090a46 0x1aca554c5a30bba 0x146a5c5c00702d2))) (q (q (w 0xdb455a84f502a6 0x2e361b0836306d6 0x12b24f7c50913dd 0x107428d8b9d88fa) (w 0x118c27a84ef07b2 0x18ea5cfc10d02c2 0x43400b4ba38f4a 0x6841f08ba98222)) (q (w 0x155c2e14bab89ea 0x18a4312897e975b 0x24fc3118944975f 0x15dc5be4baf975e) (w 0x2ac25bec6670b4a 0x67c0ce80c50222 0xaac158831c9563 0x6842548baa9763)))) (q (q (q (w 0x78413288aa9757 0xf1450b4bb383b6 0x1dbc3af85910ad2 0x1b8c37386970d36) (w 0x19ac5ca8bb3058a 0x99c11f81d8942f 0x239445581671762 0xb1414381db03c2)) (q (w 0x257c44282dd0586 0xafc2b44b958416 0x2e5424a84990be2 0x1a8437087590f1a) (w 0xb743358b990df2 0x12644d24b958a3e 0x15145ca8bb3142e 0x23244b08967124a))) (q (q (w 0x199c28f896b12c6 0x187431082dd0cd6 0x289455386430c36 0x269605b861f169a) (w 0xa1c35fc6bf0699 0x6840988167160e 0x2d34512866b0cce 0x8841058aec942f)) (q (w 0x59c5d8826504ce 0x76c0f088e1114e 0x1b8416182c5050e 0x3841a686f90d42) (w 0x24fc4a288c5142e 0xb743358667134a 0x289430d861d0c42 0x269605b861f169a))))) (q (q (q (q (w 0x9544d5c9ab0581 0x23125cac2870436 0x188416e893f1706 0x2a9c55680690c3a) (w 0x2e525dac61f169a 0x124c2b44b958cd6 0x1a6c3c7875f0be2 0x2ede37186e70d2e)) (q (w 0x8da5dcc66b0582 0xc741918bbb8482 0x23945dc827f177b 0x2745498161172a) (w 0x24942a281e1012e 0x258c464896112ce 0x9345da851f110a 0x2d344d28069155a))) (q (q (w 0x186c30f8aa7144a 0xb7405b86210c3a 0x59c04b8bbc816f 0x14ac57f8a25124a) (w 0x2ef24d2c8850912 0x2ed604b809d162e 0xc7419180531775 0x2494293894a9773)) (q (w 0x24145da81671777 0x1a0a5dfc8851772 0xc3618bc18f62 0x2f0e10b821d038a) (w 0x18e25e2c0691705 0x169c2bf4bc78c02 0x19425e4c54d038a 0x15e42d785030c0a)))) (q (q (q (w 0x12f45e38bc90386 0x164c2cb83cd06ce 0x1aa400180f5043a 0x1c1c3b187790d0e) (w 0x1a14344868f0d86 0xe3438987150e2e 0x15341ab83a70046 0x1d7416285650ad2)) (q (w 0x1e943da876f0dca 0x1b4435086970d32 0x19ac33386cd0d9e 0x1514291851f0a42) (w 0x87626086388387 0xe9e31c84910589 0x2efc14c809d1545 0xf363128aa7124a))) (q (q (w 0x218225ecb3d0581 0xcfc40c45038bfe 0x218442f80a30bfe 0x187c291886310b6) (w 0x19422bccb4d0c4a 0x1b84350868f8f6a 0x202c27b80e5058a 0x199c0b481ef09de)) (q (w 0x25a42ff89050cd6 0x249431289670c3e 0x1e3a38ac4630a5e 0x2dd447247178f72) (w 0x27c04c8a930e2a 0x259c29785ff124a 0x25ac455885312d2 0x187c3128b550af2))))))) (q (q (q (q (q (q (w 0x19ac5a68a2916b2 0x118c5c74715978a 0x26c4a58a9302c2 0x10342938aa7012a) (w 0x1d8e4828aab1156 0x2d2c0b084631741 0x2c244e088a50136 0x18e44f082c0967b)) (q (w 0x1ff406884c104fe 0x7bc277819b02fe 0x5840868463173e 0x22ec45c80170bfe) (w 0x27445b88af10ce 0x18945c68b3d0142 0x2ab44e08b090c3e 0x1c543b1851d0a42))) (q (q (w 0x1c563358667178a 0x2dd62f684c30f49 0x344260827f0c72 0x13bc0cd817f0ffa) (w 0x4342318b9f03de 0x5c2a285ff02c2 0x22bc43388bb1172 0x28404e88b3116e)) (q (w 0x187c3128b8d167a 0x148455689c11612 0x2e8633387630a3a 0x19ac2f68a730585) (w 0x170c2f08964977f 0x85412c8241172e 0xa1c472831d0646 0x106c0728bbf04fe)))) (q (q (q (w 0x7bc27a880b07b2 0x258c4828b590ab6 0x25ac30f89690bfe 0x27c549846312ce) (w 0x214c29789250132 0x18945aa85791156 0x7845d08b4d1452 0x2e2447245c38e2a)) (q (w 0x2a4c2e1813102d2 0x17fc492809f0132 0x214c4b489670a5e 0x2d542bc896b1156) (w 0x2d34514861f0c4a 0x19ac38a81e11742 0x18e424882c28af3 0x1a8434b87a50dc6))) (q (q (w 0x19ac333878d0f1e 0xb0c4f086388b87 0x170c2f784950916 0x2392245c66b0cce) (w 0x170e13f8287134a 0x24942ff80a10916 0x2a9c5a6893912d2 0x188c314861d12ce)) (q (w 0x1c562bc896b12c2 0x23844f0c0a11769 0x2d3443e88fd1242 0x23aa5c4c51f0a42) (w 0x22344868b4f13c2 0xa1c5c486291256 0x147c5d7852104fe 0xd444d789ba93c3))))) (q (q (q (q (w 0x27400b816103de 0x2d3c4a8896d012e 0x2604495888d121a 0x19ac333861f0c52) (w 0x9424ddc5210a3a 0x13bc27b864d0b1e 0x1edc2f685ef0896 0x1a8434b86cd0f1a)) (q (w 0x199c31c87a50f4e 0x294c0b080690cd6 0x14844908097013a 0xcfc518458f8a3e) (w 0x130440380f90336 0x294c0b08aad0b1e 0x14844908097013a 0x25245128b4d0a3e))) (q (q (w 0x250449f861d128e 0x278428f8baf1376 0x251a2c7c5790e2a 0x252449f85ff0c3a) (w 0x17fc4c149bb975e 0x26ec30f86291302 0x1c5428f8baf0b1e 0x1e342f645798af2)) (q (w 0x34437c827f0d42 0x66c277817f06a2 0x5840868463173e 0x2742ff8545002e) (w 0x235c46788d5012e 0x231c461884511a2 0x1894460886b11b2 0x199c316861f0c52)))) (q (q (q (w 0x148428e85790cd6 0x199c51e417f8a46 0x86c12a458f8cd6 0x9fc16d8b8903b6) (w 0x1a84366878d0bda 0x42c2ff85450b1e 0x294c4a38945127e 0x27431086270c56)) (q (w 0x248455688c5012e 0x5fc5a689411292 0x2dc33585210a3e 0x15a20bfc57900d2) (w 0x9fc24982db03b6 0x1d643c685ed0bd6 0x2a4c0858a3f0927 0x15144928097013a))) (q (q (w 0x2a9c5a689390bfe 0x18b44b4896712c2 0x232431086270c56 0x15e40bf896b12c6) (w 0x5fe05b866b0cce 0x2ed22bcc66b1495 0x1be42bc4715852a 0x18bc08584930d42)) (q (w 0x24e44b185e70a8a 0x249404b809d1526 0x18c42ad8b4d154e 0x28c6171880a93c3) (w 0x27844b3862715cd 0x29cc16349e18c62 0x24e251ec66b0bda 0x2a9c556824d0b86)))))) (q (q (q (q (q (w 0x259c31088c9169a 0x1d6c2b445c38c36 0x28f43c784990d2e 0x15142e18a4b8bda) (w 0x186c464896703c2 0x258c4f089690c42 0x2d345538aad1272 0x1e3c3dc875a93c3)) (q (w 0x12642f88569172f 0x2edc1634495892a 0x78424ac495173f 0x25a431085c31192) (w 0x258c33585450bfe 0x2d345538aad1272 0x189c30d8ae69743 0x259c5d089e0976b))) (q (q (w 0x187457349e1976a 0x27864f089610c56 0x2e86316861f15cd 0x5fc05b896b13c2) (w 0x1fe40f7801693c3 0x2645ac8b5b1096 0x23e459e4bb58142 0xb840bf4b3d909a)) (q (w 0x26043148946976f 0x187430f893e978b 0x5840f74bc5978a 0x205404e8097002e) (w 0x25dc4998899123a 0x2f264ac8861128e 0x2d3455681e11649 0x2f1416f8bc90c3e)))) (q (q (q (w 0x1a43358667176e 0x147c290851d02fe 0x2f22592c9e10a46 0x218a5dbc2e105be) (w 0x187c4a245038a06 0x18944a34bcb8c36 0x25125e6cbcb1326 0x23525e7c8c50c4e)) (q (w 0x2f3e5e7862d0c4a 0x58417481ef0ffd 0x235c04e8097002e 0x21ac42288c71186) (w 0x18b430f88c1119a 0x19ac3338a0c97a3 0x1c54583821b141b 0x28404e809714a6))) (q (q (w 0x23f44908aad118a 0x2f445a6894110fa 0x148428f8523164a 0x1a40bf89e10a3a) (w 0x1a14341800282ff 0x7841438bae93c3 0x2f461d78b3e964b 0x45c21284210c56)) (q (w 0x2f4e002800d07c2 0x2f56087810b002d 0xb8c26089e50f75 0x199c4dd8bc50ca2) (w 0x29f43ad49e59292 0xb8c1438bcc94fb 0x16525ebc2c5058e 0x1b841614bd98eda))))) (q (q (q (q (w 0x1b3c1274bdb8d42 0xc2c5eec6ed0d2e 0x2f7e335821b03c2 0x2f625e9cbd30341) (w 0xd42114bd98d42 0x58457b81a097c3 0x2f4e0b28bd295ef 0x93a5f1c66b049d)) (q (w 0x1a842c746d38da6 0x19ac16f82c50dc2 0x28940b381a101c2 0x2f442104be5969a) (w 0x2a4c1f08bd1884a 0x202c5f3c0f901fe 0x28940b381a117ca 0x2f965538925169a))) (q (q (w 0x199c5bf8a45069d 0x186c4b34be98cd6 0xd342cb8ae70a8a 0x1a8434d86f90ee6) (w 0xc2c1e286eb0de2 0x98c01b8215084a 0x2a4c5f488ab04ca 0x684098816502c2)) (q (w 0x2894335866717ce 0x23945538925169a 0x23242ad8bb317ca 0x2fa651f86e097cb) (w 0x202c16f80eb1635 0x19ac3338bb317ca 0x8e25d9c8c91272 0x17f41d34be5847e)))) (q (q (q (w 0x186c2fd896915ce 0xc2413f828712ce 0x1a6437086eb0f52 0x297437c86fd0d42) (w 0x76c01b842509d6 0x4c4464866b0cce 0xe9e0b281611526 0x2dfa5f5c7b90d9d)) (q (w 0x22ac0f0821b17ba 0x5945f283a704ce 0x23244b188850cd6 0x99c45543a78606) (w 0x2c740ed81e116ff 0x202c5e982df17ca 0xe9c0d080e117ce 0x289433586670606))) (q (q (w 0x249449c8885169a 0xe9e2ad88c9154e 0xc944b2826f03b1 0x2bc2ca81af0b4a) (w 0x22142128423078a 0x60c28d4bdd92be 0x2a4c1b7837115ee 0x8545ee8035167e)) (q (w 0x22ac191831d0442 0xb1416181e104fe 0x1be435086e10eda 0x202c5e982df1732) (w 0x6840ce80e117ce 0x2ecc1d388e502ce 0x5fc335855b0a8e 0x22145a68a25171a))))))))) (q (q (q (q (q (q (q (q (w 0x24944b1896b12be 0x15ca1d3c8c9154e 0x15d4278896505fa 0x76c27b85a30b4a) (w 0xb14328864f0c6e 0x1a6437087b70f52 0x1bec37e86a10d2e 0x23940b3834d0df2)) (q (w 0x285c24580e1050e 0x152c4b48ae70bfe 0x2584311861d12ce 0x19ac33388c9074e) (w 0x2d345128b8d02fe 0x258c4b5895f110a 0xbf655389251272 0xe9e0808bd317a9))) (q (q (w 0x15141d38a0f0925 0x25a44b389610bfe 0xbf431086270c56 0x25ac4b18939124a) (w 0x2dc3358667110a 0x28945c68aa702fe 0x29d432840b7969a 0x18845e789470bfe)) (q (w 0x147c33586670576 0xf410042fd8a12 0x3d436587e50afa 0x1a9c34c80af038a) (w 0x1bf416284230d86 0x76c01b86850d12 0x99c3418687069a 0x229c0018ad904c6)))) (q (q (q (w 0x87c5d78bcb179a 0xa1410a821b0432 0xc2418582870502 0x19ac33386e10dd6) (w 0x6443d88fb1276 0x199c0cf8a0f118a 0x99201ec1870cd6 0x229c07ac26717ca)) (q (w 0xcc40389e517be 0xbf4462803d01fe 0x5c583882b0a12 0x5940b3816102a6) (w 0x252443e89410262 0x2dc28f8aa71242 0x28945a68b8d02fe 0x76c5f28266807b))) (q (q (w 0x21f408c8bd717a6 0x11e428d42018606 0x108427a84f1080a 0x3fc07c8a5307c2) (w 0xa060ce81a10346 0x8041618b25114d 0x1be435086e117ae 0xb7c3358667069e)) (q (w 0x2ebc0f088a68403 0x76c1438265050b 0x1a843708bd70586 0x199c100834d0df2) (w 0xb0a100c2df0cd6 0x2ef413f849397d2 0x1a0e43e866b0cce 0x19ac33381db1635))))) (q (q (q (q (w 0x9c44a1468981c2 0x60c32981af0b4a 0x762353c66709ee 0x250c0d7826f064a) (w 0x165421185a5015e 0x13c452983c5006a 0x9fc18e86a715ee 0x1b843b687b70586)) (q (w 0x1be437d86a10d2e 0x99410a823f06a2 0x2384341868904ce 0x201c5e982df0402) (w 0x3841d388c50502 0x248401e81a1033a 0x250449e887d1292 0x2d345c680b70a3e))) (q (q (w 0x19ac3338aa7144a 0x6f4133403d82fe 0x3d607a80b78376 0x80616f82e11029) (w 0xa1c1868a450699 0x19ac3338bcd11e6 0xc2a140c61f0912 0x199c1a6830d948a)) (q (w 0x17fc19f46838cd6 0x1a0c47888230d4f 0x1bf64d885968d97 0x262c4c189950a8a) (w 0x199c10082810d96 0x1894314861f0cd6 0xba43654281807a 0xa0446c88d70ffe)))) (q (q (q (w 0xf4312861f0c5a 0x2b9c5bd89648503 0x2d84140896b12c6 0x85411c8be50486) (w 0x18a430f862d02fe 0x2bc0d746cb807a 0x3d40f386cb04c6 0x12b425784d106f2)) (q (w 0x108c1e284eb084e 0x54c00b8399084a 0x4c40b2816702c2 0x2dc5588bab0326) (w 0x2e3401e861f02fe 0x7c60dd81f089a3 0x21bc2a285ff13dd 0x21ac4468895103a))) (q (q (w 0x2a4c00b8899111e 0xeec02246cb9522 0x22d2022c1f11726 0x23ba1ddc8b116fa) (w 0xeec10d88eb16fa 0x23cc10d88b88777 0x27be170889c93cb 0x86c40082df1179)) (q (w 0xeee4f283bb13de 0x26242ff8201067d 0xeec4688987106a 0x18a430f862d0502) (w 0x1a0a4f7c03d0c4a 0x258c57388e50776 0x18a430f862d13de 0x86c14043bb807a)))))) (q (q (q (q (q (w 0x25ac4c588f51176 0x10fc25684af0776 0x6bc1e284eb084e 0xe6455884250846) (w 0x54c36580090222 0x4c40b2816702c2 0x18a430f862d02fe 0x13445c6803d0c4a)) (q (w 0x21bc1438a3c8503 0xc8c0f085450bfe 0x21ac446889510ce 0x6fc44c889b111e) (w 0x6845d580e1037a 0x18b40bf84d10502 0xf431286290c3e 0xb843534281971a))) (q (q (w 0x25dc418897312f2 0x12b4263895f119a 0xe6421283d909d6 0x59c0b081530d96) (w 0xa0408181a102ca 0x18a430f862d02fe 0xa065c6803d0c4a 0x20a41ddc2e1067d)) (q (w 0x24c2268c5ff0a42 0x230a353c9670a42 0x24ca365c8c90a42 0x25aa44dc9690a42) (w 0x13ba4bcc9350a42 0x13dc47289ef82ce 0x17ac32882870896 0x1a5c3c687b70bda)))) (q (q (q (w 0xd3437c86fb0d42 0x258c57389610a8a 0x18a4335866709a2 0x226c2ff862d0d96) (w 0x283e31286a70c3e 0x151450bc287177d 0x258c573896111ca 0x15141008a16948b)) (q (w 0x1484496892b11be 0xfa402d831f148a 0x13bc27a81830a22 0x6745d280e10952) (w 0x18a450781530342 0x226c2ff862d0d96 0x283e31286a70c3e 0x25e250bc05b09e9))) (q (q (w 0x5fc5c68281141e 0x14844914281807a 0xc8a507cbbb0a3a 0x1094544827f00b6) (w 0x12ac088810d177e 0x231c0a881a101c2 0x291631289570c5a 0x4c453ac6ef0611)) (q (w 0x3843c881a10d32 0x238c1438bbf0bda 0xb8419f882d148a 0x255c4ac85450bfe) (w 0x14744a988c712a2 0x18a430f862d0cd6 0x135c184433f8c4a 0x1a643da86ef0ca2))))) (q (q (q (q (w 0x17b43c687910d42 0x135e3358667050e 0xc8c08682ad053d 0x54410a81a1063e) (w 0x221426a8b6b0b2e 0x25a42ff84d711ca 0x25844b185450c3e 0x18944b3894b0c52)) (q (w 0x283c19f862d1192 0x5fc01e82811572 0x3845728bbe89ab 0x18b4464861f0342) (w 0xfaa522c62512ce 0xe6421284230872 0x25945228b1702c6 0x1dc426a864d0b4a))) (q (q (w 0x1e4435086990f6a 0x241433385ed0f1a 0x17fc26b88e5110a 0x258c2a2861f12d2) (w 0x259c4a5862912c2 0xcfc31688c90c4a 0xf41408ab9141e 0xe645c844d582fe)) (q (w 0x2a4a522cb1702c6 0x444086842500b6 0x29140d083230956 0x135c47284d504fe) (w 0x259c4a585450bfe 0x258c464896912c2 0x283c19f8905110a 0x18b40bf82811572)))) (q (q (q (w 0xf431286290c3e 0x19441d585968503 0xcfe3338323042a 0xf1419f827f01b5) (w 0x199c27784f509ee 0x16442d2896481b7 0x1a641bd87710876 0x108c3c883c507b2)) (q (w 0x129c22e85eb084a 0x25a42ff89050896 0xcfe31289670c3e 0x12bc2638a310c71) (w 0x1bc45543ab920a 0x384019818b04ce 0x1bc0ed8b7e89ab 0x394171818b157a))) (q (q (w 0x12b425784c71016 0x2414335866709aa 0x187c4b4862d1192 0x62e29789250732) (w 0xb8c45581e10589 0x41c019880b04ce 0x1b941d584ad01c2 0x1aec35086990f4a)) (q (w 0x10fc3f4818b0d6e 0x164410a85a512ca 0x232433586670b2e 0x187c4b485ff0c5a) (w 0xf14211862512ce 0x14bc4928399084a 0x202c17183508317 0x1e941d584ad020e))))))) (q (q (q (q (q (q (w 0x62c3b686a10df2 0x2a4c1cc842507b2 0x36c098816902d6 0x18b4464866b0cce) (w 0x259c30f89690bfe 0x14bc492833f0c4a 0x19ac09883088317 0x18944b388e5050e)) (q (w 0x194226ac62d1192 0x199c27784d789ee 0x1a643da86ef09aa 0x17b43c687910d42) (w 0xcfc0c588e5050e 0x214c2ff852f124a 0x258c464896912ce 0x187c316817f12d6))) (q (q (w 0x18945aa8b591452 0xf43148281169e 0x14243a785408317 0x28c3d488190d32) (w 0x131c3fc82e30c72 0x109421183d9084e 0x28a433384af094a 0x2114290884d16b2)) (q (w 0x21842ff884b0c5a 0x1894291885f0c3e 0xcfe28486508147 0x211c06d815d1032) (w 0x12962918667050e 0x76c0f082671085 0x3841be84ac89ab 0x1b8c3ad82c70ad2)))) (q (q (q (w 0x17b43c7869709aa 0x18b4422866b094a 0x217c30f88610bfe 0x13b2163c6250a46) (w 0x8542cb83c509ae 0x199c3b887bb058e 0x17fc3148b4f1452 0x148c42f861f10c2)) (q (w 0x1fe2163c0a30c4a 0xf640838a0905c6 0x20641cc8425095a 0x5a40ae816b002e) (w 0x17b4143884701b6 0x28a416386990f22 0x18a45a78b5b16b2 0x18b44228521109a))) (q (q (w 0x187c43085ff1096 0x28c312852310be 0x16442d2885c8147 0x1a641bd87710876) (w 0x108c3c883c507b2 0x129c22e85eb084a 0x217c2ff80a30896 0x218c42d884b10c2)) (q (w 0x62c2908523109a 0x28a45ac8b4f16aa 0x187c31486250502 0x8ca01ec17f007a) (w 0x28e0ae8a77013e 0x14cc29884f116ae 0x1d2c3da864d09ee 0x187c43085ff0cce))))) (q (q (q (q (w 0x90c2d1885f10c6 0xf7c2d080530b36 0x1524290884d1452 0x2d645ad85231096) (w 0xf45a686290c4a 0x28e02980a281b7 0x17140bfc43b06f5 0x129c22e8409083e)) (q (w 0x5a0c5c4f509e2 0xc3a140c02d018a 0x952163c66b050e 0xb1c50e84a583c2) (w 0x36c35086cd0dd6 0x18b4422866b00d2 0x4c410a885f169e 0x166c2d082430316))) (q (q (w 0x18a43128b5b0a92 0x2134425803d07be 0x28a45ac85230a42 0x1a7c37a40db969a) (w 0x135e3e082c709ab 0x13dc0b4864d108e 0x129c1cc84ed002e 0x4c406d8057084a)) (q (w 0x168c12182150316 0x217c2cd85a10bfe 0xf7c2a4884510c2 0x18b430f86290c4a) (w 0x2d6c42688631096 0x199c5a68a2916b2 0x36e2918521007a 0x14242cd85a30ca5)))) (q (q (q (w 0x24f44a4882b0a92 0x199c21283990736 0x17fc32845318a3e 0x187c284889b0a67) (w 0x14c449089791052 0x2e340b08153002e 0x147c290803d0cce 0x193a298c5e701b6)) (q (w 0x166c2ff869f8b46 0x187c314854912b2 0x289455b8ab91202 0x147401e86670a62) (w 0x199c19f45318bce 0x20241718638867f 0x67c25681a3095e 0x53454481110732))) (q (q (w 0x17bc225833f105a 0x283c30f89590bfe 0x14743338a251572 0x1ed43d2828701b6) (w 0x1a643c886eb0d42 0x17fc44d46b78dde 0x25e4414861f067e 0x1adc1ef81531242)) (q (w 0x148401e80570a62 0x1ed40de80db0a3e 0x24ca298c6eb0d42 0x166a35bc9210c3e) (w 0x2eac1ef893d0a92 0x168c5e2855b0d6e 0x142419f86530bfe 0x179c28f85210cce)))))) (q (q (q (q (q (w 0x20a45d5882a8deb 0x1f0616f88068f77 0x68c3e0861f0401 0x2eac4a44a09833a) (w 0x28243dd86f5126a 0x147c290803d171a 0xb8c40446f581b6 0x289430f810312b2)) (q (w 0x68407082c30dea 0x36c28e866b0a62 0x1a843da8287037a 0x1bb434b86e30dd6) (w 0x270425289508a63 0x2eda37ac0690cd6 0x148c28f85210a3a 0x27454c4a098c3e))) (q (q (w 0x28243414a3187be 0x166a504c2150a62 0x90c2f68a458a86 0x7841ef82331376) (w 0x2ab4490824d04aa 0x148401e866b144a 0x8540de80db0a3e 0x1a5c36782870606)) (q (w 0x1bbc34c87910dda 0x2a66298805300d2 0x201410ec2e30439 0x17fc19f8829174a) (w 0x2e3451889791266 0x18a450486f50262 0x14c40298a990c3e 0x1a5c3d287b50d9e)))) (q (q (q (w 0x199c37586ed0d42 0x36c290851d007a 0x5a298c215037a 0xc1a504c4a9142e) (w 0x85433582870a62 0x107c2b685488a63 0x146c20484050b36 0x33c0cd831d0306)) (q (w 0x13c423c84670192 0x23841ef816709ea 0x289449e88fd1242 0x36c28f8521007a) (w 0x2940d284d0942f 0x25e449988df045a 0x4340d0819b1462 0x148401e8007001a))) (q (q (w 0x179c2988a170c3e 0x2a6606d8b8d037a 0x8744028ba509a1 0x1b3435087a509a3) (w 0x17fc45281e104aa 0x25e4499892b0136 0x1a40298a31002e 0xf433586670342)) (q (w 0x18a430f82150a42 0x6f42f38531142e 0x2c9654c80db171a 0x2a6459281111411) (w 0x6f42f38531142e 0x2962504c0db171a 0x237c00b83df013a 0x28240b3805702c2))))) (q (q (q (q (w 0x36c290803d171a 0x6f42f38531142e 0x5441dd882c9413 0x187c28e89590bfe) (w 0x68417081228777 0x254430f89590206 0x68254cc51d0c52 0x1bd41628b2581c2)) (q (w 0x1e9435086cd0dc2 0x2a6440482e3043a 0x8b445481e10776 0x25644a888e30bfe) (w 0x187c3148a091572 0x19ac3338531142e 0x36c290851d007a 0x14c62f38215037a))) (q (q (w 0x1bd6512862d118d 0x8cc00b80a114b1 0x62c0b3805702c2 0x15241ef859b0486) (w 0x18a446688c31413 0x20aa52cc1bd0c5a 0x23144a4815305fa 0x36c2f38b8d14b2)) (q (w 0x14c437a851f0a42 0x8ca17ec03d0a3a 0x119c006810b15d2 0xbf427a84f108f2) (w 0x18ac2a4859b0486 0x285c46283df0606 0x2e3452c893d1242 0xf42f385310dea)))) (q (q (q (w 0x36c28f85210a3a 0x27455242fd837a 0xdec21d84210a63 0x166c12184090b8a) (w 0x13c4232845f0bee 0xf41ef8b8d09ea 0x168c522856294b3 0x150419f86530c66)) (q (w 0x1a5c3a587b50eb6 0x109c37586ed0d42 0x1094210830b06fa 0x294c415809d0a12) (w 0x15c0b08153160e 0xf7c52c813102ce 0x24f44a48921128a 0x148401e866b0cce))) (q (q (w 0x2f345d7821501b6 0x2822319c51f05fa 0x18cc312893112e6 0x36c290803d171a) (w 0xbf45d7855b037a 0x18944ab46338a3e 0xbf43198a09944a 0x15242d042fd8a3a)) (q (w 0x24c44b9889507be 0x29160f085688c67 0x1a841338759114e 0x10943da837d006e) (w 0x13dc529809d0ca6 0x13d4276816102ca 0x167c2a185f70b46 0x252449083df0b42)))))))) (q (q (q (q (q (w 0x28245c686330c4a 0x199c5d78bcf0ab6 0x147c290851d007a 0x1932319c2fd01b6) (w 0x1a8427887b509ee 0x17b4552878d02c2 0x23142128287013a 0x156c315856d1376)) (q (w 0x167c2a185490b46 0x248450b83df0b42 0x199c49e887d1292 0xbf428f8521007a) (w 0x36c5c686330bce 0x7042a985489377 0x1a5c3d384d0942f 0x13bc27b864d0f6e))) (q (q (w 0x16742d1866708c6 0x24cc2ff862d0d96 0xf7c4bc85210c3e 0x26ec3148a170b42) (w 0xbf42f380db171a 0x1ed2268c633007a 0x784327866b14ce 0x134400b809b114a)) (q (w 0x16742d1866700d2 0x21e431686cb07ca 0x187c49985ff1256 0x16841ef89790a42) (w 0x2e344dd8629142e 0xf417e85e701b6 0x21e45d481a10c66 0x16841f2852107be)))) (q (q (q (w 0x18cc2f38629142e 0x2e344dd803d05fa 0x27b43da44d181b6 0xa1c19f89ed8612) (w 0x59c0a988df1052 0x24cc2ff84d10262 0x16841ef86cb12f2 0x18b430f8629142e)) (q (w 0xf43358b8d1376 0x179c17e80db0a42 0x19ac4f6433f8c66 0xeec47182870262) (w 0x17fc333864f0a3a 0xeee28e861f12b2 0x68440482e30245 0x2ea41dd8a9909a3))) (q (q (w 0x16742d085a307c6 0x18a42a4895912a2 0x240444086f50c3e 0x289455b8ab9141e) (w 0xbf431985e7067e 0x36e01e851d01b6 0x239217ec69b0dcd 0xcfe13f82870646)) (q (w 0x1a45558ae51705 0x187c51483bb8342 0x18b44648a0f081a 0x36c512862912c2) (w 0x2a8c1f184248c67 0x12ac088810d1752 0x25e62068885120a 0x26ee02b80590b41))))) (q (q (w 0x5345b589ed0ca1 0x2c5c47282871526 0x2214482866b0cce 0x27b60988a2912d6) (w 0x2dac143815111c9 0x12b422584e10bde 0x1cf43c687a70756 0x1ed43db86a10d2e)) (q (w 0x4c44a5895f0cce 0x285c4dd89ed0732 0x25e431989050c52 0x187c4b485ff1452) (w 0x2324312896712d6 0xf1451280db0c5a 0xeae01e8a0f07b6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(30,16913350751),(34,2564878375396853967686837950728964239877324935),(81,4442360269015228671753734587637903),(91,11745386638),(109,16912228447),(122,8633913992245169733770),(145,539789917205988210540953403447),(146,564565645425489045818807885974),(183,981886983952629915),(184,1031430977094762630),(191,72846193301957053192437954),(197,41875489362867769978150012080369270938),(225,27678469695460858344549270066220359503271122190354),(247,4624931672357188483336213378523279),(248,1035927981531660455),(249,1035923583082487942),(256,136349642858551),(270,113643749955257345163845657),(320,7158066368961225810058),(322,7895990152560785154087),(334,391232276493316213857006846007),(355,94904920018759747295854618),(380,209465555533880),(381,136351858475160),(382,3465527),(383,2765623197962623055126446640206229502073102358),(390,1445689569206157338),(414,837756396337815582),(415,6272586602632224104499),(467,4442377604105599291607566876074126),(469,1716010011124654175),(477,5030431293187285558375216885383223),(486,601709588153008266731001217119),(581,299616552599009877521965965362),(585,4722645736836559159318),(586,2332732149690222740870238845681702),(594,91277699689437103479144462),(606,18740416487088478128226318),(609,3383667),(611,8412692696941886718105),(616,296752645485342023416519433275797056208951),(618,3547451),(619,115154427497304785972183066),(641,9298275992726473170974),(664,7896138796091527258207),(665,14020102025499160502364),(700,2621535),(711,27649630264),(724,62569069231428219704565898),(737,75264266311086103977517107),(793,1135026963200786527),(833,427874403951656986),(836,752184157274570807),(839,1855553423610380380),(842,15089887040847405711394),(846,3514655),(847,1711498159119638644),(851,133054732320863),(857,11450776192339749077861276013977045661298658747855246411423800),(859,113257751429198),(863,4722645738485893709850),(864,3547423),(867,3935252985087303551775265959198854),(869,113261912252470),(873,1914063929647382566),(874,2744623),(875,3547439),(876,3186995),(889,2842939),(890,119853143506998),(894,38689574272293357008388138),(897,3547457),(906,38884117815874004455300690552965718159),(907,3416435),(915,3481935),(916,3514703),(925,16980418780),(927,3416411),(945,8633792377458346680366),(989,36391551573215813730674638030027472924),(992,963853888912826423),(996,230906032537662),(998,3498367),(1014,8855473062466563088465),(1092,64080595611984007657504902),(1101,136353267253343),(1212,8670938102373498937440),(1228,196819561537603),(1229,196819561537571),(1230,8412692695292954902722),(1231,113813010628689),(1232,113813011112078),(1233,3383655),(1234,579412462235449547763995107415),(1235,2892063),(1236,19261292606),(1237,11179006162634902224934),(1238,1117019159009239136),(1239,1117019161626460249),(1240,199569950883896),(1241,4722789855321559089174),(1242,38689094625415645897154582),(1243,1117024659184681049),(1244,3449209),(1245,129207784136843),(1246,13614273653677386039352),(1247,316949224343254281396578615313),(1248,8043496567099238236206),(1249,3023151),(1250,12215238719),(1251,3432801),(1252,3088737),(1253,13909421545661928243280),(1254,316949224343182218854134317112),(1255,7647037920752043811012973207158864),(1256,13577380165530571038800),(1257,113643749955257346237980760),(1258,235304079048766),(1259,157788509290558),(1260,4722789855321559056398),(1261,227057741840443),(1262,227057741840446),(1263,207266532540478),(1264,14351864145614343323654),(1265,13872528070710125068313),(1266,9150422825756194070571),(1267,194072393007166),(1268,4722803383716452892734),(1269,3088743),(1270,41875103816321571124116825364163715127),(1271,990912328639144095),(1272,38690090862203211029659704),(1273,207266532278328),(1274,3481959),(1275,1914086473058533414),(1276,316949224343254281396377288766),(1277,166584602050616),(1278,38687913876160694049882126),(1279,15839617219),(1280,8412692695292954894530),(1281,68916778559838786648817806),(1282,3367281),(1283,4722803383716452892731),(1284,119854418616410),(1285,517521505822737438281596846215),(1286,52229956780046),(1287,14631419999),(1288,8590704702),(1289,8590704699),(1290,1058448728514674830),(1291,133056343859394),(1292,3039601),(1293,114363101986887),(1294,8670739917045080899614),(1295,106390195001530327535124497),(1296,12483739711),(1297,119861129519199),(1298,14631485535),(1299,86441664500193498298048526),(1300,14631026783),(1301,11142315339769518088206),(1302,102266258841646),(1303,12483674175),(1304,39050514756261889444317123270631612554),(1305,58490453909716896416943320353127252048),(1306,8965991420966902775942),(1307,968374535870169230),(1308,11437526295343385690150),(1309,11585037197538547327002),(1310,287236849347511855016967454742),(1311,225958229950520),(1312,38690238458685893739479096),(1313,139104596893867),(1314,13208332681418425950255),(1315,1139543212648366288),(1316,23018848312),(1317,2353044271366085251446053315952678),(1318,1139513522008596634),(1319,5903674260600472125494),(1320,932341340871843994),(1321,963850593868234838),(1322,6715330993791345016878),(1323,55011991514685236757053486),(1324,41875611057325391851279050571678695519),(1325,532376786257236968443024097418),(1326,21475885115),(1327,4722803383716721328187),(1328,3514721),(1329,2892097),(1330,4722803383716721328184),(1332,427872754080202766),(1333,13023824698389683552270),(1334,10604257310),(1335,10201604120),(1336,3449143),(1337,3039543),(1338,1891545932315901978),(1339,8080547691683472695430),(1340,3383643),(1341,2892123),(1342,2941243),(1343,851266649558089786),(1344,12483305530),(1345,2064513),(1346,14630789210),(1347,707150362641645626),(1348,981864992377716826),(1349,3121499),(1350,21475885103),(1351,4722803383716721328190),(1352,1134987379708313724),(1353,80273610948704),(1354,837749804301860922),(1355,10810242433341123526722),(1356,539806842757988340075560951863),(1357,230356276723774),(1358,1139531116141191322),(1359,73146948904729977818529954),(1360,65892323891216899329704014),(1361,5866722219609308266574),(1362,7895922616162386493535),(1363,14362075215),(1364,8560226085792660693022),(1365,716150962276384814),(1366,7895922614509897367598),(1367,4442268649362103996158782043062350),(1368,66196621597640041312805006),(1369,8080547691683606913158),(1370,14765744323),(1371,15369715807),(1373,2629943),(1374,41209759584827969112032564896728399894),(1375,11843088949288445984790),(1376,3449175),(1377,2810143),(1378,10588854485058606120982),(1379,3383639),(1380,3088727),(1381,2547999),(1382,1116979572832133150),(1383,176480206962750),(1384,819735405792378934),(1385,1950092726666313742),(1386,2810191),(1387,1117010361103884343),(1388,1117010367546572857),(1389,76472970801338835256541378),(1390,1117010367546597430),(1391,2892119),(1392,2596388618048186536256528091496470),(1393,3416445),(1394,136345884762167),(1395,136351656443961),(1396,932341340804694166),(1397,932341891634380959),(1398,963869287847886934),(1399,14315123807345938333762),(1400,27918336062),(1401,824254950485975182),(1402,100066161844254),(1403,990912325216264334),(1404,788217906391629963),(1405,720663361889706131),(1406,842261101920067731),(1407,10603978839),(1408,23690477630),(1409,28723642430),(1410,986391133402873998),(1411,117660227199034),(1412,716150965162065966),(1413,842260551895662682),(1414,1058448728581857446),(1415,788217356300238987),(1416,842269348257251467),(1417,819742552953045055),(1418,6899902026121131114559),(1419,7158178962800737738886),(1420,1062978718233223343),(1421,4722645736836559061014),(1422,55010847591328149940781078),(1423,12214599743),(1424,2580791),(1425,1400653572932517914),(1426,87421510336535),(1427,12987084341976316436560),(1428,3383631),(1429,2892111),(1430,2842967),(1431,12654889823513367691290),(1432,11474154054068413317134),(1433,136350046101534),(1434,2744607),(1435,16644055165),(1436,2031745),(1437,14362353750),(1438,579420925749064877569237958686),(1439,1035945575462789254),(1440,232759326963731768409197821966),(1441,990912328639307915),(1442,1040432130981970062),(1443,11678236735),(1444,783706608773414958),(1445,927821796849270862),(1446,14362591327),(1447,126454441230431),(1448,8929278060856559296542),(1449,1053905541636317280),(1450,8929278060856559296607),(1452,15369224287),(1453,10940039263),(1454,842269899086741643),(1455,932347939015483531),(1456,74962293209726508034556072),(1457,8486340030308973068315),(1458,132505715417264),(1459,3481969),(1460,9150548926544216793134),(1461,1135026963334561885),(1462,1135039063399211180),(1463,131955691233424),(1464,833263249520951440),(1465,911198830800934786122939891792),(1466,1697920838911410226),(1467,3383659),(1468,3088747),(1472,66195846690272657856995470),(1473,3800457151938784780302),(1474,1364661063421624424),(1475,3449203),(1476,70730056455638709672075322),(1477,11450776192339749356626036178175719759703801420122940857114680),(1479,70730241067229275969765514),(1482,2332742052302514354012721793777678),(1483,3039591),(1485,76171219020309195453202601),(1486,8154429271611589312662),(1487,19109741770262304693208996623824502806),(1488,14429192249),(1489,15200693644016407478328),(1491,846779546565034131),(1492,7932973739093930467466),(1493,542282724607626680638534533262),(1494,1135037413930401964),(1496,102816753819802),(1498,36391977615236929580879703891742277656),(1500,70729060331475776149078159),(1502,70729060331475776149078154),(1503,287236849347511855567058911254),(1504,3186947),(1505,17780452848007417922643620327522975750),(1506,8053899350),(1507,113643749955256794804297784),(1508,614061483011223788283951824920),(1509,16711041110),(1510,8053997654),(1511,7651115062),(1512,8486466158039661658246),(1513,66196584762697039245066379),(1515,767548818549719492721832566806),(1516,1860046026913169450),(1517,15237289858851003580438),(1520,936862532081139847),(1521,1360139317422669862),(1522,8633913993345017069706),(1523,4665496491262260211653913739378784),(1524,170982648561720),(1525,3399983)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1908857,get4 s1908857 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1908857 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x193c10a85a30b39 0x5444728ae70d06 0x10941d581310cce 0x285c4dd89ed0732) (w 0x25e431989050c52 0x25a42ff803d1452 0x18944b3896b0c3e 0x289406d862d1192)) (q (w 0x2dac32844e1941e 0x199c21283ab09c2 0x285c4dd89ed0732 0x25e431989050c52) (w 0x25a42ff803d1452 0x18944b3896b0c3e 0x283c06d862d1192 0x26ec4f6809d144a))) (q (q (w 0x259c2ff89790c66 0x18944648969142e 0x283c316861f0c52 0x241401e8a251452) (w 0xb021d5c0db12d6 0x19ac33386370abe 0x18a44b4896115ce 0xf7c4928aa70c3e)) (q (w 0x17b427b844b09da 0x1b8c3c886510bde 0x1a5c34c87a50f6a 0x1bac37686ef0d42) (w 0x19ac33382870612 0xeac06d896b007a 0x1edc34f44e18576 0x1bec10a86970b3e)))) (q (q (q (w 0xf7c572834d0d06 0x189430d8aa7124a 0x19ac33384e112ce 0xeac06d896b007a) (w 0x2db42ec826489c3 0xdc2afc2430466 0x109421085a10b36 0x2a9c49283df013a)) (q (w 0x189c315862d142e 0x36c4428905007a 0xf7c21246338756 0x16842af859a8d3f) (w 0x7844fb87bc8abf 0x99c2d188ab0ca6 0x13dc34182150b3e 0x17dc30d84ed15ca))) (q (q (w 0x25842af85430a92 0x10841be80370736 0x2a9c49283df084a 0x2214482803d0cce) (w 0x23941d5896b12be 0x157e06d86331192 0x18944b485ff12cd 0x2742af46838c3e)) (q (w 0x13843418aa7124a 0x239454986331192 0x25ac0b3816102ca 0x138609883ab01b6) (w 0x13dc47284d70c99 0x129c54984ed02d2 0x1a0c09886670732 0x259c31688c912d6))))) (q (q (q (q (w 0x168c2d082151376 0x14bc49283df0b36 0x189450b83ab10a6 0x2d3431480db120a) (w 0x13b226bc03d09c2 0x10ec1bd845d173a 0x107c140840716da 0x166c12184d7084a)) (q (w 0x24944dd83df0b42 0x18a4312852f142e 0xf42708b4d10a6 0x36c4af8885120a) (w 0x90c0c542818756 0x285c1ef85a10b36 0x22aa0c5c6290c4a 0x118c549809b1706))) (q (q (w 0x18a44b0806909ea 0x18b4464861f15ca 0x62c492852f10a6 0x24144af83ab0502) (w 0x193226bc0db007a 0x19ac33384f705f2 0x187c572896b0d06 0xbe606d862d1192)) (q (w 0x259c316833f1191 0x29cc2f7433f8c4a 0x22ac0f0833f0582 0x112c2318a930136) (w 0x168c2cc82f909de 0x25844b586830cd6 0x2b9431289670c52 0x214c31688c90c3e)))) (q (q (q (w 0xa040c589250a5e 0xf4482895f0756 0x177a17cc4d701b6 0x26b4455896504b2) (w 0x1b4431b82550aea 0x1b9435086990f4a 0x1a433586670dc2 0x22aa270c21512d2)) (q (w 0xa1c472822d13fa 0x19ac33384e10582 0x259c4b5868300d2 0x18b4464861f15ca) (w 0xf417c859d042a 0x36c4828625142e 0xee422244e18c52 0x17b22afc5df0bc2))) (q (q (w 0x1c843c684110ac2 0x26b431b87a50d42 0xa1c2af89650862 0x8b412c87e911ca) (w 0x13840f088ab011e 0xf141ee82f90b3a 0x1a43338ae509ae 0x18b4464896b0d06)) (q (w 0x259c4b0861f12d2 0x214c3148625142e 0xa040c589250a5e 0xf4482895f0756) (w 0x1542d042f981b6 0x285c17c84d780a6 0x241401e86290c4a 0x17fc24542f981b6)))))) (q (q (q (q (q (w 0x23244b48ae5050e 0x1524472862b0c3a 0x221448285a10646 0x33c49c896b12be) (w 0xf7c27a846512ce 0x2745528281007a 0xbe45a68aa7124a 0x107a270c0db0756)) (q (w 0x1024202859b0ada 0x239418e81830a36 0x2b942ff848b050e 0x18ac30e88c912d2) (w 0x33c278893912d6 0x66c232896708c2 0xf41ef84f50192 0x249404e8aa50756))) (q (q (w 0x2d3414080db154e 0x60c18e456185f2 0x90c20482330a36 0x13842b08a170b36) (w 0x32406784610336 0x2a9427a84f108ca 0x28404e83df012e 0xbe45538b4d124a)) (q (w 0x36c4428905007a 0x249217cc2810756 0x324553846714b2 0x257c48281a10952) (w 0x13c423c82f901b6 0x13861d5828109ea 0x214c0c5852f1249 0x257c482803d169a)))) (q (q (q (w 0x62e14083ab01b6 0x3242d085f708cd 0x13c423c84e10952 0x36c482803d09ea) (w 0xbe40c581a10756 0x2a9c49244e18502 0x13841f283df1752 0xa0417c818b0342)) (q (w 0x36c48288850756 0x147c490403d807a 0x28941ef80db924a 0x270c129418b954e) (w 0x229421b81e10ba6 0x199c044809b0fc6 0xa0603485210cd6 0x8041a88abb1471))) (q (q (w 0x229405281e1034e 0xd4217cc66b0cce 0x1e1c34d86ff05c2 0x23c3f184370b96) (w 0xc7c46f828705f2 0x2d2c23184ef0cb6 0x16c449785770502 0x19ac333859d0b46)) (q (w 0x18a4290892b0c3e 0x1a8437583068503 0x18ea17cc66b0f02 0x17421d5c5411392) (w 0x24bc2bb843705f2 0x1f8c46f855f050e 0x199c047822d04b2 0x2e8a270c2150a42))))) (q (q (q (q (w 0x130449786a10aee 0x20142f086cd0402 0x69c05580ad04aa 0x138445280a503c2) (w 0x18b4365866b0cce 0x1894353861f1136 0x1a431485211256 0x10dc2e844e1842a)) (q (w 0x157e1708a688a37 0x26c452856183c2 0x1a4140859909c2 0x24ac5d481a10336) (w 0x285c01e852110f2 0xf741f2862906c2 0x187c44d862d0d96 0x62c31283df0d4e))) (q (q (w 0x13862d8859c8503 0x19ac45581e10979 0x25942188b728ba7 0x18ce33385a30b62) (w 0x10c435087210821 0x16c431989650f02 0x1bbe50287208d07 0x10c44d684110ba2)) (q (w 0xebc34185dd12ca 0x132c256837d0766 0x142c289837b035e 0x26c549846309de) (w 0x199c3f48b831156 0x257c1ee83c5007a 0x1a43148961124a 0x2ea40cd8ae50342)))) (q (q (q (w 0x187c1b083e5110a 0x62c31683df0d96 0x1a6c37f44118502 0x167410a89fc8997) (w 0x12f2341c66b0cce 0x7843418599067e 0x2b94208808f1156 0x25845d481a100d2)) (q (w 0xf7c3658281110a 0x187c316866b07ca 0x18a41b08625142e 0x25e41dd42818316) (w 0x187c31688c912c2 0x283c206818b0c52 0x2ea426843bb8502 0x22044ac89511532))) (q (q (w 0xf8c1dd851d0dea 0x187c1b08281141e 0x2132140c18b0c52 0x214a1ddc5210a46) (w 0xeee1dd89250a5e 0x1972208ca2907be 0x85413344d18bfa 0x1bac160830f03b6)) (q (w 0x992297c66b0dc2 0x199c35f4683806e 0xa1c57286bf8cd6 0x4c430f816711ca) (w 0x18944b3862d1192 0x10440c582810f4f 0x198c24085188f7b 0xb040f088aa9387))))))) (q (q (q (q (q (q (w 0x1b8433582870a5e 0xd4426587868a5f 0x168c2d889650b9e 0xf433586670b3a) (w 0xc544e1865e8997 0x108c21384cb0b32 0x239458b81510732 0x6542c786a10a5e)) (q (w 0x23240988a17007a 0x259c31489610c5a 0x62c14088850c4a 0x283c1ed841106c2) (w 0xa1c47244cb8f7a 0x28404e85d3162e 0x2324265819f00d2 0x259c31489610c5a))) (q (q (w 0x1644428ba90c4a 0x10441b0818b0502 0x18b457387bd141e 0x2022265c18b0c3e) (w 0x2a2417180cd024a 0x107455b86f512b2 0xd841ef83db013a 0xa0402c818b0c3e)) (q (w 0x496265851d0822 0x201401384c70259 0xf740b082e3002e 0x283c365889b1252) (w 0xd845d4819f024a 0x1640c5861f0c5a 0x132c29084110502 0xf7c440412585ba)))) (q (q (q (w 0xa1c25e43dd90f2 0x2c2c0f088e3097b 0x1bd450489511382 0x18a433583df013a) (w 0x2ea40cf8069024a 0x132c28e852107ba 0xd840c5828100b2 0x2e0c45245998822)) (q (w 0x24ac0b080170136 0x1a42cc8a0f0d96 0x18a43168125033e 0x147429083dd1752) (w 0x62c14080590996 0x2c8a092c41106c2 0xa1c35f45998cd6 0x59c4e1c8df0f7b))) (q (q (w 0x18b450786cb0d4e 0x1484098818b0c4a 0x27b620882810996 0x19724dec9bd0ba1) (w 0x11ec5b789fd8b62 0x131c256846908f2 0x5441cc81af0846 0x6543128b0b02be)) (q (w 0x299e3de88e294b3 0x4c455b83db14b2 0x2ea409286f51412 0x16429083dd06c2) (w 0xf40c584110502 0x27b41ef84cb0a3a 0x25542bb89bc87bb 0xe642118427087e))))) (q (q (q (q (w 0x13043de88e31616 0x25441ee81a71012 0xf7c37a8a0912b2 0x18a430f866713da) (w 0x62c265851d0262 0x10441408125032a 0x1bd41708958824b 0xf76170889a8503)) (q (w 0x49414083df0d96 0x18b430f84cb0a3a 0x25c51841258316 0x65452d418b9756) (w 0x16c4224441182c2 0x132e2cd8395080e 0x2a4c50b84250842 0x186c30e8905124a))) (q (q (w 0x10842a484ca937b 0x21f447e8a53084a 0x26f428f8921127a 0xf40b28161032a) (w 0x186c30e8aa7024a 0x1fe4291880a8997 0x2b9c2918acc937b 0x27b615d8b4d0c3e)) (q (w 0x10460c581650821 0x5940b08399002d 0x24745e4818b084a 0x61c269861f1132) (w 0xf043244a318d6e 0x32406184cf0256 0x142c32a846706f6 0xf0627a84f1153a)))) (q (q (q (w 0x69c50b84cb0b36 0x2b643e0893d11fa 0x1adc2ad85e71462 0x148428f8bc5179a) (w 0xaec16e8125007a 0x1ade17082df13da 0x132c2cd83c11249 0x187c0d38549154e)) (q (w 0x25a4405861d0c36 0x1adc482888512be 0xf44f682e105be 0x25a21e0c2dd024a) (w 0x2312265c8c90c42 0x235a35bc6210c3e 0x147c35b89470c5a 0x1bfc1a74a318996))) (q (q (w 0x172c37fc7870d36 0x1f944a18577086e 0x166c0d385a30b62 0x23f41748549100e) (w 0x18b449f893d10fa 0xf433586670c56 0x2f3c2f38a31024a 0x230a52cc3c10a3e)) (q (w 0x2304462886b0822 0x494290851f14b2 0x1bfc2e644118782 0x168c2d88965135a) (w 0x189c31585490b36 0x2414442895f1192 0xf433586670822 0xf045188631024a)))))) (q (q (q (q (q (w 0x232429188448823 0x10445a6862d0dff 0x27b442243c18782 0xb8448e44118a46) (w 0x8cc04d801694b3 0x2ea40cd816702c2 0x6f42db8ab100a6 0x18a450b85a10b36)) (q (w 0x29644604a5b8c4a 0x8ca534c61f14b6 0x294c2db8a7395fa 0x27405085a10b36) (w 0x186c5c08549012e 0x24f456c87c10c3a 0x29a446288fd10fa 0x248401e81250782))) (q (q (w 0x49401e841114d2 0x104628f85210782 0x293c5c081610a61 0x23f449082e9100e) (w 0x18b45188b4d10fa 0x148428f84110576 0x59c11944118782 0x2e040cd80970142)) (q (w 0x2324174880b0202 0x2d3444289051462 0x2a8a298caa7124a 0x25c04e80a114e6) (w 0x14c416f880b1702 0xf42d0859b0b6e 0x221448283c1024a 0x10445538925169a)))) (q (q (q (w 0x187430d85488783 0x189c31585488a63 0xf042988ae714d3 0x10444af8885120a) (w 0x15221e0c4111742 0xa02208c1c106ca 0x18b430f8ae70a3a 0x299a1e0c3c1144a)) (q (w 0x12ac0d081311616 0x254409184250732 0xf0428e86f51412 0x28943148a0f1452) (w 0x1ef44724a67824a 0x10941cc8b1714e7 0x28a41e08131032a 0x10442d081bd141e))) (q (q (w 0x24140928ab70c52 0x18944b3862d1192 0x2aaa54cca67144a 0x2a640d080691706) (w 0x28a44bc840d0782 0x258431688c9141e 0x2a665338a250c52 0x2740508b170465)) (q (w 0x2a640cd819f00ae 0x28a4533890512f2 0x16dc2d081bd141e 0x18a431284110b36) (w 0xf40928ab7144a 0x285c0de85a092f3 0xd8c31486250316 0x28642f8418b89ea))))) (q (q (q (q (w 0x250c533c2870b9e 0x2a663338945118a 0x23244b38a6712c9 0x107c2138a990a3e) (w 0x168c2d88b070ada 0x150c2a98a69142e 0x199c2d0859f0646 0x13d42258363007a)) (q (w 0x942533c979024a 0xf04335866713f6 0x11940678a67042a 0x62c5568aa50026) (w 0x1a40ca809d09ea 0x27ee2068979024a 0x59c00b86830465 0x2bc2788af717a6))) (q (q (w 0xdec224850b034e 0x155c2db85b10b6a 0xd7c2d0859b037a 0x11262128421075e) (w 0x13b4533c50b15b5 0x15b431785f71533 0x7042a9853114d2 0x10841d7835f0892)) (q (w 0x143c4444449884a 0x13b40b281610a16 0x1124253818b0732 0x1094210835f075e) (w 0x25e4092803d13f6 0xe5c55984f48893 0xbe42e54397894e 0x1f8c2bb8287086e)))) (q (q (q (w 0x2494495892f11be 0x281429742f98cce 0x25843f488e50c66 0x95c05882f90a42) (w 0x12b41db83bf0072 0x64c0328233002e 0x4c40b2816702c2 0x18b436583c109ea)) (q (w 0x1124353861f1136 0x16dc2d182150a26 0x155c1bd83970b62 0xf4287850b0b36) (w 0x18a450b85a1037a 0xbe609289790c4a 0x14be27384a90341 0x15b6482852111f1))) (q (q (w 0x15b44bc852f05f1 0x148453942f98892 0x1a9c31686cb0782 0x59c09886250892) (w 0x25e409282f909e2 0x13c409881671386 0x189436586a705f2 0x25e41e081250c5a)) (q (w 0x2a9c06d42f98892 0x162c0e7829e81b7 0x111c11983c3063a 0xdec044809b004e) (w 0x118c22e865b002e 0x16c42da84a70946 0x6f402985570b6e 0x16842cd84f509e2)))))))) (q (q (q (q (q (q (q (w 0x189417c8a17032a 0x36c316861f0c52 0x49401e84490ada 0x2e1412842f992f2) (w 0x111e33586671156 0x118c27a80a30355 0x25e4223809f002e 0x16dc2d1821516b6)) (q (w 0x168402980690776 0x16c44b289ad120a 0x18945ac84110b36 0x18a430f803d024a) (w 0x13d2051c2f9169a 0x5c0b4844988c6 0x14be049808d0466 0x2d6c4bc89050146))) (q (q (w 0xeec01e859b0b6e 0x2d6420885a100a6 0xbe45a686290c4a 0x14c29740a3824a) (w 0x129633584a48a5f 0x27c16381311769 0x13042528843143a 0x1b3437587a90c76)) (q (w 0x1e043c286a10d32 0x14bc3ea84370b96 0x218442f885d0aee 0x28c291884b108a) (w 0x25e41e0866700d2 0x2d3c30f862d16b6 0x16dc2d185a1042a 0x2d64208859b0b62)))) (q (q (q (w 0x4945a686290c4a 0x28e17c83bb007a 0x14be276850b06f5 0x10941af84a70722) (w 0x166c2da83bb0146 0x2d6431486250822 0x49401e82f9169a 0x16d429740a392f2)) (q (w 0x166c1af84a70722 0x18a43128411084a 0xf45a68b590776 0x2a4a17cc979024a) (w 0x12ac01a8a530a3e 0x15b452d80da8a5f 0x58429784250b17 0xbe40ce819f02ca))) (q (q (w 0x28c4bc8125007a 0x4942c5803c85f3 0x8ca2c5c0a312f2 0x59c2d0859b0b6e) (w 0x296c0c5887506ca 0x17de064819a8317 0x62c552816109ea 0x162c04b809d0142)) (q (w 0x28c4bc8125007a 0xa7442240a385f2 0x174c464418b8a46 0x8cc18e827f0316) (w 0x118c32d8017013e 0xf0427a84f106c6 0xeec5ad806912f2 0x16840298b4f0c5a))))) (q (q (q (q (w 0x10442cd85b705f2 0x2d34314862516b2 0xa7601e81250146 0x62c4b289ad088d) (w 0xeec03483c1013e 0x8545a7861f0c5a 0x16c42d182f90b42 0x18945ac84110b36)) (q (w 0x4940518b4d0c52 0x148c42543c1807a 0x111e5ad80171526 0x107c2c5c3b70959) (w 0x142c2e9c37b0722 0x5423180c509da 0x16d414e83c1088e 0x10442d0859b00a6))) (q (q (w 0x2d641dd86290c4a 0x25e417c80a3169a 0x290a051c03d024a 0x8e4092c1d30c2e) (w 0x13d427681690a16 0x290c23f8616853b 0x31411c84ad03a6 0x118c312861f02d2)) (q (w 0xf062e0865e85f3 0x21142cb89ed1361 0x19ac333852310b6 0x18a45a78b550c5a) (w 0x10465a686250146 0x10444b18ae70df9 0x187c316866b0cce 0x28c3148b4f16aa)))) (q (q (q (w 0xf14208cb4d0c4a 0xf410a829d0b6b 0x187c5ad8b590146 0x2d3451484630c4a) (w 0x3940f08b1c853b 0x232457388531156 0x70a319c66b0cce 0x7845c582530c06)) (q (w 0x218442f884313da 0x18cc291885b108a 0x187c3168b5b0cd6 0x28c3148b4f16aa) (w 0x6d405a80690c4a 0x540f789bd0b6a 0x111c0b483bb16b2 0x18ea0e1ca29169a))) (q (q (w 0x27b42bb8437139e 0x2114430885d0faa 0x187c31686670a46 0x16d65a68629169e) (w 0x2b9c42980e50925 0x70c04985b51192 0x12b425783bd0bba 0x9fc063865b06f6)) (q (w 0xc8c18f89bd0a16 0x199c0b481ef09de 0x18b45ac803d0cd6 0x2d3423180150c3e) (w 0x28a41ec8447053a 0x70e1dd841d0836 0x124e2898a7709dd 0xb8c0728b310585)))))) (q (q (q (q (q (w 0x131c07e84ac8b6b 0x4cc2da40fd802a 0x2394417833f0b6b 0x18b4464896910a6) (w 0x15d41e146fd8c3e 0x1e9408e863b0076 0xb0c37086a10d5a 0x211c17184c1050e)) (q (w 0x148c422886110be 0x13bc285837b0dfa 0x199c25680e1018a 0x187c316803d0cd6) (w 0x3f44de80150c4a 0x2d345ac8a2908c6 0x164421b8aa88dfb 0x1a5c3a5876f0a82))) (q (q (w 0x199c37086e30d42 0x1ec436147858a46 0x86422d81c50e5a 0x1db43c685970be2) (w 0xb040ee858f0d42 0x18041bd83bd0f0a 0x1acc27b850b0c06 0xf14269866b09de)) (q (w 0x212441f8855095e 0x2114143861f10c2 0x1894291885f0c5a 0x77409886be83bb) (w 0x1f5442382e3050e 0x216c422886110be 0x18b45ac8aff0a46 0x18a45a78b550c3e)))) (q (q (q (w 0x2d6c5a686250146 0x106c51483d9007a 0x16d20eec3bb0126 0x214c472882f050e) (w 0x116e464896912ce 0x2d6c24989bd03ba 0x1894034803d1452 0x19ac5a6862d0c3e)) (q (w 0x163e0f08b9483bb 0x163c42181dd0df9 0x218442f884705c6 0x116c291885b108a) (w 0x10740e180fd137a 0x28c33583d90836 0x187c31683bb16b2 0x1a43148b4f0c4a))) (q (q (w 0x118c249829d016a 0x2d6c2238015169a 0x174a0e1c03d1452 0x13b4062850b0a1e) (w 0x5423181c309ea 0x28a45a6803d088e 0x26720e1c3bb16b2 0x13b420f850b0a1e)) (q (w 0xa76171858e83bb 0x218442f88471086 0x116e291885b108a 0xc6c54f82af0cc1) (w 0x2184171818a8b6b 0x18ca0c5c853108a 0xeec04f818b0a46 0x16d412182368317))))) (q (q (q (q (w 0x18b40c545d38cc6 0x26f43148b4f0c3e 0xe640ee83d9098e 0xeec01e8b590016) (w 0x28a45a684a30386 0x239414e88aa8317 0x258c464896912ce 0x2fac3c741dd88b6)) (q (w 0x86c2f884a5053b 0x211c421845b850e 0x128e42d884510be 0x259c472845b1155) (w 0x128c29189631192 0x1b3c129445b96aa 0x19ac2f8878f0d2e 0xcac0ec44a383c2))) (q (q (w 0x2f0c18d81f7064e 0x168c2684633842a 0x164c359c5eb09a3 0x1b3c34b876f0f1e) (w 0x2ee42738633094a 0x128c13f82830512 0x258c46489671156 0x148c441890312ba)) (q (w 0x2d6c5ac8a29007a 0x112c22d801916aa 0xb41cc818b095a 0x1a41dd81c3013e) (w 0x18b43128629169e 0x8da0c5c0a3169a 0x15844214283824a 0x27c0c5884510c2)))) (q (q (q (w 0x187c31683bb0386 0x1a45a68629169e 0x70e193829e8317 0x116c144cbb9063e) (w 0x26402a84f50896 0x62c006805100a6 0x28a4051803d00d2 0x189431683bb16b6)) (q (w 0x62e5a68629169e 0x2ef414181c30b69 0x10941f084eb09ca 0x18b4253846308ba) (w 0x108a22dc6250c3e 0x31c1bd83910b16 0x13bc14f83610a16 0x18b454e832309ea))) (q (q (w 0x10ec2e044a38c4a 0x162e30b837b0cba 0x16d645585231085 0x18a45a789ed1705) (w 0x26c42c84633969a 0x19ac333852310b6 0x1bf603787e88d7f 0x10fc31986bf10a6)) (q (w 0x2d5432e85a30b82 0xf641e28629169e 0xe642118a29084a 0x2d641dd86250316) (w 0x1bfc4f6803d0146 0x2c6a319cb4d0c5a 0x18cc23f84ad01c2 0xf64274858b13da))))))) (q (q (q (q (q (q (w 0x2c1cc84250846 0x8dc2518169088e 0x19ac33383270656 0x1bfc0f086250c3e) (w 0x18a45a785b50c5a 0x2d6c1dd818b08b6 0x28c5a68a2916b2 0x17f433044a3807a)) (q (w 0x1e942a0821d09ee 0x13ba319c4c10e96 0x111c28586bf82d2 0xf641c8839906f6) (w 0x2d3401e84210846 0x62c1dd8b591452 0x12b408384468e5b 0xf6420c84c701fa))) (q (q (w 0xeec5ac8a29169a 0x5a41cc844681fb 0x28a45a684f5084a 0xa0a083c18b0776) (w 0xa0e277831f0a16 0x41c14184e90ba5 0x189430f862d0946 0x2d6c1dd818b08b6)) (q (w 0x28c5a68a2916b2 0xf8427a4107807a 0xf422d810702d6 0x2d645148b4d0146) (w 0x41e0c583bb16b6 0x129c1c88a671685 0xa0e00883e1084a 0x13b41af839114cd)))) (q (q (q (w 0x148c42d445b884a 0x2c8418344a392c6 0x211c143821b17ae 0x1bf22e9c66b10be) (w 0x77407085d30a46 0x280421e89bd095a 0xdec1c8842301fa 0x189430f8aff0a16)) (q (w 0x78405184a30506 0x2d3c2da862d0dfe 0xf641b081070c52 0x2d345ac818b08b6) (w 0x3f61dd8a29007a 0x1bc40eec7890ee5 0x86c16385970ba7 0x1e164b388e50dfb))) (q (q (w 0x148c42f86fd108d 0x3f427781310f0a 0x28a401e845b078a 0x2d3c5aa83bb16b2) (w 0x1bfc0c586250c52 0x28c2518b4d0c5a 0x162a07ec1070b6a 0x282c0f881cd039e)) (q (w 0x111c1ec84e506f6 0x118c22e84250846 0x3f41b184a9094e 0x18a430f862d0146) (w 0xeec0c582830c4a 0xf45a68a2916b2 0x198c15b865c81fb 0x10ec2c585c1020f))))) (q (q (q (q (w 0x91c32e41f186f6 0x74c092861704c6 0x13940f8c42303e2 0x189430f84a708ba) (w 0x7c2251c3d906c2 0x189430f837b0722 0x90c123826283e3 0x90412282628a47)) (q (w 0x16d629186630b17 0xcc07a831504cd 0x11fc25680c5088e 0xa0c05186630cba) (w 0x2d345ac83bb0316 0x28a427780fd007a 0x198423f84ac8dff 0x8e422383150066))) (q (q (w 0x1764131826505f2 0x2d6c20c86ff0b82 0x7c425184ef0506 0xeec1b08a2907b2) (w 0x16d40518b4d16b2 0x7c601e818b01fa 0x7d417cc20304c5 0x1cb41cc80f50472)) (q (w 0x2d6c2da81f10846 0xd8414186290c5a 0xeec0c580fd0946 0x28c5a68a2916b2) (w 0xcc0fa41f1807a 0xa0e13182670406 0x12b414182150821 0xdec1c884231402)))) (q (q (q (w 0xf6425181f10a16 0x2d6c0518361078a 0xeec0c586290c5a 0xf45a68a2916b2) (w 0x129c22d40fd81fa 0xeec0c580fd084a 0xf45a68a2916b2 0x5840b8845a81fb)) (q (w 0x684253835f02ca 0x22020b8c3990956 0x1ef20c5c8850a3a 0x282447186f50262) (w 0x187c28e82810a3a 0x12ac0d0818b162e 0x99a0f8c35f01fa 0x1d7a1c8c0f500ae))) (q (q (w 0x19ac2b482c105fa 0xeee1c888aa85fb 0xbf4208c1db03c2 0x23942a28ae5050e) (w 0x258c464896112ce 0x5c40c58b1703e2 0x18b4051803d0732 0xd7c31286290c3e)) (q (w 0x3f425581a106fa 0x7c61cb837a82e3 0xe5e1af888512be 0x148443c892903e1) (w 0x13b4285850f072e 0x3f401e8171141e 0x185a0b8c4a706be 0x1004331865d056e)))))) (q (q (q (q (q (w 0x24a4274837503e3 0x28c01e8a0f07d2 0xe5e02c86250c3e 0xfac1ba83ff03e1) (w 0x187c051803d156e 0x29f416341f18c4a 0x15140f0821b0ad2 0x225405b886710de)) (q (w 0x5c447886b111a 0x14841cb83991616 0x18a431680a30a3a 0x584098837d0c4a) (w 0xd7c0b8805903e2 0x111e07e84ab0342 0x151401b87850775 0x23244b089671526))) (q (q (w 0x584223816712c6 0x5c41e2805903e2 0xd7c25581a10262 0x18a431680fd0146) (w 0x1e9c07e41718c4a 0x1bc414383088777 0x1dcc131869b113e 0x17042c882390bb2)) (q (w 0x198432e85a30492 0x4442568a0108fe 0x4c4051866b0012 0xf439d80fd02ce) (w 0x14841cb842307b2 0x7c427484eb0776 0x111e0b883c500b2 0x111c00b80b71691)))) (q (q (q (w 0x3f402c81f102c2 0x2e45e18be2888f 0x18e416282c10c06 0x7dc3d286cf0dc6) (w 0x1dbc02286a10d2e 0x17042c8843f0eda 0x197417185a30492 0x280423f88010cc2)) (q (w 0x6425684af098e 0x239c46d80171752 0x1bf443788f310da 0x199c223824d03c2) (w 0x187c31680a30cd6 0x5840b381310c52 0xf6401e873b01fa 0xeec29083970846))) (q (q (w 0x1640f884e909d6 0x22ca022c171078a 0x8e42ec81e104c6 0x166412485c10582) (w 0x203c330865d05c6 0x12b42638a0108fe 0x116e4768ba9050e 0x19ac022888f1312)) (q (w 0x59c098861f0146 0xf6401e873b01fa 0xeec29083970846 0x1640f884e909d6) (w 0x1bf4223404582e2 0x28c022897b11d6 0x59c09883c50c52 0x11607e805903e2))))) (q (q (q (q (w 0x22c43b9821b0b29 0x176437882630d36 0x9242e083090472 0x11fc330865d0b46) (w 0x2ea414384ad1402 0x19ac2a2888d11d6 0x59c09886290146 0xf6401e873b01fa)) (q (w 0xeec29083970846 0x1640f884e909d6 0x1160228171078a 0x223c4c4845b12f5) (w 0x187c051866b008a 0x3f40b381310c52 0x108c1ec803d0e76 0x13ac1dd8521072e))) (q (q (w 0x5c402c81f109d2 0x111e2e9830a808b 0x22dc22dc21b0b2a 0x170411c85d904c6) (w 0x198432e85a30492 0x2ea42568a0108fe 0x19ac4c3889511e2 0x59c09886250146)) (q (w 0xf6401e873b01fa 0xeec29083970846 0x1640f884e909d6 0x28ea251c171078a) (w 0x98c34d889d0de2 0x164411c85d90ee6 0x19742d182490b82 0x12b4500847f0cc2)))) (q (q (q (w 0x233c45e8ba90a8a 0x128c02288d110d6 0x14841cb83d90846 0x13a4275873b0776) (w 0x4c402c81f102ce 0x3f4051803d0cd6 0xf140b886290c5a 0x7c628e86f4808b)) (q (w 0x21ac36588c91756 0x13421cbc62d01fa 0x150410e859109ee 0x1a5c3a587a50ede) (w 0xb1437086e30d42 0x151426081e1084e 0xa0440488a90846 0x254c504895912a2))) (q (q (w 0xf43358667141e 0x5c4314861f0146 0x6c5e143bb8a3a 0x15a415480d503fe) (w 0x47410e863b0b2e 0x1e943b7875f0236 0x1a8434b869b0d5a 0xb1437086e30dce)) (q (w 0x151426082e303c2 0x249c4958805114a 0x1a9c496887711ee 0x2eac24987bb1136) (w 0x19ac33385210776 0x187c24480a3007a 0x12a407083c50c4a 0x16c14183970206))))))))) (q (q (q (q (q (q (q (w 0x684088810d002e 0x18b431480fd008a 0x23940e183228037 0x165c2d1821b0cbe) (w 0x17f434b876f0b22 0x15141618bbf0dc6 0x259c19f8ae51156 0xa0c00d896312c2)) (q (w 0xf4335801700b6 0x18a430f862d0146 0x43407083c50c4a 0xe5c07e81a10222) (w 0x1ee43b7401b808a 0x2f5c2cb86e30387 0x2d2443781e10436 0x2dc3fd83230a8a))) (q (q (w 0x6fc447888d112a 0xe5c00d800f037a 0x38408681030222 0x19ac1e280450342) (w 0x18a424480fd0146 0x12a427a401b8c4a 0x14845a540458342 0x8640e242a99526)) (q (w 0xb1c36186030afa 0x1bb4342821d0c76 0x1a8434b87130f4a 0xbf437086e3071a) (w 0xb8c01c81db0582 0xdec40283a1077e 0x11f428784af098e 0x19ac33384ed095a)))) (q (q (q (w 0x23dc43b80190912 0x24ac2a28929124e 0xa1c21286290a42 0x1e4434c8a748073) (w 0xa1c01c844b0be2 0x24b449588df0a8a 0x28c01e866b0a42 0x226c31686cb0c52)) (q (w 0x4c431286a70c3e 0x584154811102ce 0x283c07e804502ca 0xe60b8801b084a) (w 0xa1c2088b230581 0xe44b08ae511ca 0x1a9c022813102ce 0x6c2128a0f0d96))) (q (q (w 0x18b407e80a30cd6 0x5c431286290c3e 0xd84212856c8037 0x2b6200dc1710036) (w 0xb042b485451796 0x1bb434b86e30eb6 0xe615d866b061e 0x116285845f09d9)) (q (w 0x101c27685f30cb9 0x116022837b0a1e 0x229c0f0821b0071 0xe6c1438391127e) (w 0x59c5298b07006e 0x2bdc278813102ca 0x28c4a0837d01fa 0xebc49e8045128a))))) (q (q (q (q (w 0x36c210842506be 0xe600d803d144a 0x86c18585d30b25 0xe442a288a702e3) (w 0x197401b893f0b46 0x11ec5298b070c56 0x4c40b28167118a 0x2bdc278803908ce)) (q (w 0x1144a28a6709da 0xf43358941127a 0xd7c51280fd0146 0x36c2128421075e) (w 0x15140b840398036 0x168c1c889611156 0x2c1c32e80370736 0x5940b3847b002e))) (q (q (w 0x2bdc27884670262 0x114533896709da 0x147c442895f12c6 0x10841af83af0072) (w 0x28c01e866b084a 0x6c06d8a2501fa 0x151422385968073 0x258401c83c50cd6)) (q (w 0xe44455821b0262 0x59c58380a312c6 0x6c51280fd0342 0x17ec156829a808b) (w 0x87630681718cc2 0x13ac02289670c4e 0x6842a3837b02ce 0x14bc01b839b072a)))) (q (q (q (w 0x257c1ec80a3007a 0x221407e8af7002e 0x6c51280db07c2 0xdea022c03906c2) (w 0x68450584eb043a 0xf8457b801707b2 0x876313842306c2 0x1a5c2d1876f0b29)) (q (w 0xb142fe86e30cba 0x202c25c82e3157a 0x78410e80e117ce 0x199c07a88ab0436) (w 0xf1407e803d0cd6 0x258c51280db07c2 0x25a431388c9008a 0x28c4af85470c36))) (q (q (w 0x258401c8361110a 0x6c583851f0c46 0x5c63138170843b 0x1d6416284990acd) (w 0x18dc3d286a10dc2 0xdec21d8965135a 0x2b940b885fd0c1a 0x76c01981a109d6)) (q (w 0xf43358667043a 0x3f457b801707b2 0x1142118a2507c2 0x189c464801b01b6) (w 0x257c2a3861b12d2 0xe41b088850146 0x5c628f862312c2 0x197421d85b50b81)))))) (q (q (q (q (q (w 0x17e42f9837b177a 0x5c40b384ef08be 0xd8407e80a3007a 0x289401c83e107b2) (w 0x114211895f110a 0x5c600d80db0a3e 0xcac2e0843f035d 0x11ec330865d14fe)) (q (w 0x68427780ff08ce 0x192c1818167033a 0x68210ecaf712be 0xa1c09888c9074e) (w 0x1a6c37883070616 0x22ac10d85950ee6 0x8e42e085d904c6 0x198432e85a30492))) (q (q (w 0xd8407e803d0cd6 0xe41f083d9078a 0x258c4af8885144a 0x36c02284230146) (w 0x119a154c01b160e 0x116c45542fd88f6 0x16ec2ec823904c6 0xf1401e866b0b46)) (q (w 0x289406d803907c2 0x2c1c0518963110a 0xa1c24543078036 0x18ac4648ae7067f) (w 0xcc40e6824516c2 0x2c1c4af83070cc6 0x13bc0a981310bfa 0x183c4b4861305fa)))) (q (q (q (w 0x114211821d0552 0xf844428af7002e 0x36c01c836107b2 0x28c07e801b144a) (w 0x147c01e817112ce 0x2b9c31589ac860f 0x1be43c0834b0ba2 0x86c18586eb0d42)) (q (w 0x19ac33385b51156 0x109c0518963007a 0x6c06d80450846 0xe3600d8b070662) (w 0xb1c4d6862b1191 0x1a6c3c086f10b96 0x16543b687730d42 0x170429188ab0436))) (q (q (w 0x25941c686630b46 0x199c309860f060e 0x109c4b1895f078a 0x13bc0a98131160e) (w 0x108c10e82a905fa 0xf844428017008a 0xf405180db07b2 0x2bdc0b8851f12ce)) (q (w 0x6c512803906c2 0x15143c2430781fa 0x18c430e84cb12c2 0x74c29186171156) (w 0xe41ec83c50b82 0x257c00d80db144a 0xe364b380a312c6 0xa1c20885451495))))) (q (q (q (q (w 0x18c430e84cb12c2 0xe3433182b70c2e 0x4c4183837b0876 0xaa42fe82fd09de) (w 0x5c44b3821d160e 0x2bdc00b80450846 0xf641b080fd007a 0x289406d803907c2)) (q (w 0x258c4af88850036 0x22aa022c0a30a3e 0xbfc0ed817181ea 0x17d440584b9157a) (w 0x19ac333862f17ce 0x38427283e10146 0x232457289690bfa 0xd8444281a1074e))) (q (q (w 0xe402284e901b6 0x147c07e801b144a 0x188c19f8966843b 0x23244b48ae5043a) (w 0x11427481a1074e 0x3f401c8361110a 0x2c1c28f80db144a 0x5c210ec5fd0036)) (q (w 0x28f40b8c1db03c2 0x25844b382870a8a 0x17f410e861d0c36 0x384051896307c2) (w 0x13a40d083a71192 0xe41b08885008a 0x147c06d8a2501fa 0x2e7a10ec01b160e)))) (q (q (q (w 0x259c143854502e2 0x19ac30e861b12c2 0x384051896307c2 0x13a40d083a71192) (w 0xe41b08885008a 0x147c06d8a2501fa 0xf020b8c01b160e 0x108c0e982ad0876)) (q (w 0x28c063852f0536 0x257c53383e107b2 0x13a40d083a7007a 0xd8428f8885008a) (w 0x36c51280fd0072 0x17ea14dc21d0036 0x6ba154c6230a8e 0x15cc0198a9301f2))) (q (q (w 0x6741f0854b0772 0x18bc1c98423087a 0x139410e829b0552 0x6841d381710146) (w 0x36c07e888509d2 0xd8428f895f14ce 0xf402285130072 0x108a0b8c01b144a)) (q (w 0x14bc2e0821d8876 0xc7418f80c70486 0xf841ec80a30cb6 0x147c4af8a6701b6) (w 0x13a40d0803d06c2 0x6c5128039008a 0x6ba14dc17101fa 0x14bc07f8423087a))))))) (q (q (q (q (q (q (w 0x2a9c18880c7155e 0xd8428f895f14ce 0x3f427481a1033a 0xf640b8832b00ca) (w 0x144c06d803907c2 0x6c512803d008a 0x2f9c0f4857285fb 0x10641dc843d035e)) (q (w 0x6bc13680b083d3 0x108c29783b501f2 0x2ef4154854b03d2 0xc9c03281d905fa) (w 0xf64051865f0656 0x139444280db07c2 0x147c4af8a670a26 0x6840ce803d06c2))) (q (q (w 0x289401c804509d2 0xa6c0b880fd0036 0x31c157829e83d3 0x7a432c831d0bea) (w 0x13a40d083a702e2 0xf428f8885008a 0x6c06d8a2501fa 0x1702022c03906c2)) (q (w 0x197c13281718bb2 0x7a60e982af046e 0x2f3456b8bdb0c65 0x7a414f85e70c36) (w 0xcc2118807084e 0x31c00b852f01fe 0x199c18e831f04fe 0xf64051803d0cd6)))) (q (q (q (w 0x38449e893907c2 0x59c0d083a7118a 0x3f401c836110fa 0x6c02280db144a) (w 0x6bc21e8a6683d3 0x3fc21184ef0537 0xa7c00b852f0bf2 0x67449e83e1018e)) (q (w 0x21f40b381a1074e 0x3f401c8361008a 0xc9c00d80db144a 0xbf601e81e9065a) (w 0xbfe07f80f9002d 0x6bc344826d04c9 0xbf45de82ff0f82 0xcac193832d15da))) (q (q (w 0x6841d388c503d2 0x28c01e8167033a 0xe41f0836101fa 0x11443e8a2501b6) (w 0x3d414241e98036 0x2f5c16181db050e 0x19ac33387c117d2 0x3840f48b070146)) (q (w 0xbfc40383a7118a 0x289406d83e110fa 0x6c022803906c2 0x19ac185428581fa) (w 0x5c408342fd8dda 0xdc0f3842303b2 0x229c1c885b504c6 0x24f44a082150436))))) (q (q (q (q (w 0x199c52e42ff90fa 0xbfc17e86970df6 0xf8443e8161002e 0x13a406d83d906c2) (w 0xa140d08131144a 0x1140f48b0701fa 0xf401c80a30036 0x1e443d587708037)) (q (w 0x2f0a01cc5eb0b22 0x2fac3b7404583be 0x19ac2cb825103bf 0x1a6437282c083d3) (w 0x2ab40348a0c850b 0x3f400d8aa705fb 0x24fc2c1857285ff 0x1b3412981db03c2))) (q (q (w 0x299c1a786f90d42 0x2314576854b083a 0xcac51a84f509de 0xa440678715063e) (w 0x85410d8b8911c2 0x27400b816105fe 0x21f447e824d012e 0x36c49c8941127a)) (q (w 0x199c5538a25155a 0x3f4051803d0cd6 0x6ba17fc01b00d2 0x7bc183c19b0122) (w 0xc7c19689511256 0x23ac28e85211616 0x6c01e896112da 0x43400a80070c52)))) (q (q (q (w 0x157c5e4433f81fa 0x61c04881af0232 0x147430f801b00d2 0xbfc086819b0a42) (w 0x2e3c507438d81fa 0xc7c19680cf071a 0x934051803d177a 0xe3600a8013001a)) (q (w 0x1a433581e104a5 0xe5e17f833f0036 0x1bd40cd81ef035d 0x147458b831f065a) (w 0x1b2c46488bd0122 0x540868397119a 0x3f401e80070026 0xe5e17f862d0036))) (q (q (w 0x21ac36580970b51 0x18b414443a79182 0x148447242898c4a 0x14404b828911be) (w 0x3f4051803d002e 0x59c19143bb8036 0x3f40df818b10de 0x2a8c28e8aa08317)) (q (w 0xf06507840d013a 0xeec290809d11bd 0x6c07e88dd11ca 0x59c14443bb8316) (w 0x28c01e83c10776 0xa260c5801b01fa 0x7bc5e485611199 0x103404881af0232)))))) (q (q (q (q (w 0x13d427783ff07d2 0x1a40c380a309a6 0x3430f862d0036 0xbfc086819b002a) (w 0xa0409143bb81fa 0x6c07e894b0dea 0x2b940f082c08247 0xeec091851d1192)) (q (w 0xc7c13f80cf065a 0x28c01e866b1772 0x62c30f862d0036 0x1b4434c86e5067e) (w 0xbfc1268289072e 0x17742d185908247 0x13d420d88ef078a 0x237c2ba857708c6))) (q (q (w 0x14842a2856511c6 0x23c447981e10a3a 0x6c09188bd11ca 0xcfc312861f0c5a) (w 0x1d7436786970ede 0xa241cb86d10d32 0x23920c5c2ff049a 0x5840af88e30a3a)) (q (w 0x86c144818b067f 0x85412682ff01fa 0x23b417184bc872f 0x5840f7838d101e) (w 0x24b404b809d002e 0x147429081e112a6 0x23444c4897b130e 0x258c488888f12de)))) (q (q (w 0x28c3358215072e 0x18b400d806901fa 0xbfc31286290c3e 0x1b441718284871b) (w 0x12940f08287101e 0x26244bd898703de 0x1a4335896f11a2 0x18a430f862d0036)) (w 0x13bc1ff83e90c4a 0x13d400680a3002a 0x28588c6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(13,1163359),(28,35063092006408789468790858),(30,2064479),(34,145657469730884196773837111989692583395346),(81,1925215),(91,11745386638),(109,14362984543),(122,8633913992245169733770),(126,1294431),(131,139104060407989),(145,56523554653575550354276399),(146,76473708765682323615490219),(183,981886983952629915),(184,71637488915328902368731308),(191,72846193301957053192437954),(197,51385029412733835169710127),(225,3416427),(238,3481963),(239,2973999),(244,32342381664412427180392462),(247,4624931672357188483336213378523279),(248,119853277765686),(249,1035923583082487942),(256,136349642858551),(270,1085481323140268174),(320,1117012560731390009),(321,69519950030907411973464206),(322,4442380063965676411717339752816682),(324,7932883671498556694586),(333,42041460303323290825872915304279146648),(334,3039535),(340,604188190048910325545988145314),(355,94904920018759747295854618),(380,788223404620963982),(381,136351858475160),(382,7895922614509897367594),(383,14362075222),(387,62567777932318713895370895),(390,1445689569206157338),(414,837756396337815582),(415,716157562768842810),(454,52232574066731),(456,8633913992245169840270),(467,6715330995444974870582),(469,316949223900460359985593450552),(477,4442367685170004906790922467590191),(480,981872139740242015),(486,601709588153008266731001217119),(494,1117005963661353015),(548,986406529451376787),(557,32644945066127222806798362),(581,299616552599009877521965965362),(585,76472638710392165332394118),(586,2332732149690222740870238845681702),(594,91277699838055891182370830),(609,3383667),(613,8053850166),(618,3547451),(619,129207784038539),(624,1139543212648317098),(641,9298275992726473170974),(653,13577380161131920498705),(657,130303873360014),(664,1121521666776121506),(665,14020102025499160502364),(700,2621535),(709,103915594293390),(711,2332742054721694172326636405776398),(730,1139531663749259406),(737,75264266311086103977517107),(763,950347492976967827),(833,896313094615187591),(839,1855553423610380380),(842,15089887040847405711394),(846,3514655),(847,1058466322848465038),(851,133054732320863),(857,111834973357709642949214290),(859,16710811702),(863,990912328639144083),(864,3547423),(867,3935252985087303551775265959198854),(873,1914063929647382566),(874,2744623),(875,3547439),(876,3186995),(887,3023183),(889,2842939),(897,3547457),(906,38884117815874004455300690552965718159),(907,3416435),(915,3481935),(916,3514703),(925,16980418780),(927,3416411),(945,8633792377458346680366),(996,230906032537662),(998,3498367),(1014,8855473062466563088465),(1228,196819561537603),(1229,196819561537571),(1230,8412692695292954902722),(1231,113813010628689),(1232,113813011112078),(1233,3383655),(1234,579412462235449547763995107415),(1235,2892063),(1236,19261292606),(1237,11179006162634902224934),(1239,1117019161626460249),(1241,4722789855321559089174),(1242,38689094625415645897154582),(1243,1117024659184681049),(1244,3449209),(1245,129207784136843),(1247,316949224343254281396578615313),(1248,8043496567099238236206),(1250,12215238719),(1251,3432801),(1252,3088737),(1253,13909421545661928243280),(1254,316949224343182218854134317112),(1256,13577380165530571038800),(1257,113643749955257346237980760),(1258,235304079048766),(1259,157788509290558),(1260,4722789855321559056398),(1261,227057741840443),(1262,227057741840446),(1263,207266532540478),(1264,14351864145614343323654),(1265,13872528070710125068313),(1266,9150422825756194070571),(1267,194072393007166),(1268,4722803383716452892734),(1269,3088743),(1271,990912328639144095),(1272,38690090862203211029659704),(1273,207266532278328),(1274,3481959),(1275,1914086473058533414),(1276,316949224343254281396377288766),(1278,1139544862318485724),(1279,15839617219),(1280,8412692695292954894530),(1281,68916778559838786648817806),(1283,4722803383716452892731),(1284,119854418616410),(1288,8590704702),(1289,8590704699),(1290,1058448728514674830),(1291,133056343859394),(1292,3039601),(1293,114363101986887),(1295,106390195001530327535124497),(1296,12483739711),(1297,119861129519199),(1298,14631485535),(1299,86441664500193498298048526),(1301,11142315339769518088206),(1302,102266258841646),(1303,12483674175),(1304,8053841974),(1305,58490453909716896416943320353127252048),(1307,968374535870169230),(1308,11437526295343385690150),(1311,225958229950520),(1312,38690238458685893739479096),(1313,139104596893867),(1314,13208332681418425950255),(1315,1139543212648366288),(1316,23018848312),(1318,1139513522008596634),(1319,5903674260600472125494),(1320,932341340871843994),(1321,963850593868234838),(1322,6715330993791345016878),(1323,55011991514685236757053486),(1324,136352528539703),(1326,21475885115),(1327,4722803383716721328187),(1328,3514721),(1329,2892097),(1330,4722803383716721328184),(1331,9335079443522806939842),(1332,1026945522630844578),(1333,13023824698389683552270),(1334,10604257310),(1335,10201604120),(1336,3449143),(1340,3383643),(1341,2892123),(1344,12483305530),(1345,2064513),(1346,14630789210),(1347,707150362641645626),(1348,981864992377716826),(1349,3121499),(1350,21475885103),(1351,4722803383716721328190),(1352,1134987379708313724),(1353,80273610948704),(1354,837749804301860922),(1355,10810242433341123526722),(1356,76472970792326687528386754),(1357,230356276723774),(1365,716150962276384814),(1366,7895922614509897367598),(1370,14765744323),(1375,11843088949288445984790),(1376,3449175),(1377,2810143),(1378,10588854485058606120982),(1379,3383639),(1380,3088727),(1381,2547999),(1383,176480206962750),(1384,819735405792378934),(1385,1950092726666313742),(1386,2810191),(1390,1117010367546597430),(1391,2892119),(1392,2596388618048186536256528091496470),(1393,3416445),(1394,136345884762167),(1396,932341340804694166),(1397,932341891634380959),(1398,963869287847886934),(1399,14315123807345938333762),(1400,27918336062),(1401,824254950485975182),(1402,100066161844254),(1403,990912325216264334),(1404,788217906391629963),(1405,720663361889706131),(1406,842261101920067731),(1408,23690477630),(1409,28723642430),(1410,986391133402873998),(1411,117660227199034),(1412,716150965162065966),(1413,842260551895662682),(1414,1058448728581857446),(1415,788217356300238987),(1416,842269348257251467),(1417,819742552953045055),(1418,6899902026121131114559),(1420,1062978718233223343),(1421,4722645736836559061014),(1423,12214599743),(1426,87421510336535),(1427,12987084341976316436560),(1428,3383631),(1429,2892111),(1430,2842967),(1431,12654889823513367691290),(1433,136350046101534),(1434,2744607),(1435,16644055165),(1436,2031745),(1437,14362353750),(1438,579420925749064877569237958686),(1439,1035945575462789254),(1440,232759326963731768409197821966),(1442,1040432130981970062),(1443,11678236735),(1444,783706608773414958),(1445,927821796849270862),(1448,8929278060856559296542),(1449,1053905541636317280),(1454,842269899086741643),(1455,932347939015483531),(1456,74962293209726508034556072),(1457,8486340030308973068315),(1458,132505715417264),(1459,3481969),(1460,9150548926544216793134),(1461,1135026963334561885),(1463,131955691233424),(1464,833263249520951440),(1466,1697920838911410226),(1467,3383659),(1468,3088747),(1475,3449203),(1483,3039591),(1485,76171219020309195453202601),(1489,15200693644016407478328),(1491,846779546565034131),(1492,7932973739093930467466),(1494,1135037413930401964),(1496,102816753819802),(1500,70729060331475776149078159),(1504,3186947),(1505,17780452848007417922643620327522975750),(1507,113643749955256794804297784),(1511,7651115062),(1512,8486466158039661658246),(1513,66196584762697039245066379),(1516,1860046026913169450),(1520,936862532081139847),(1522,8633913993345017069706)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1908857 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16543f685a30bb9 0x1a5c3a5876f0a82 0x199c36686cf0d42 0x25b453383bd04a2) (w 0x6c034803d0cd6 0x18a41dd84af09ee 0x1c0098493071a 0x106c048803d078a)) (q (w 0xffc1f4841d095a 0x34051801509de 0x3f408684f50036 0x163a171c2ff08c6) (w 0x25841cbc96715ca 0x1a414282e31192 0x18a430f862d0036 0xa161c682ff0c4a))) (q (q (w 0x147450482810b1d 0x187c00d8069072e 0x14744a842818c4a 0x7c446442e392c2) (w 0x258c28e895283e3 0xa1417181f10502 0xbfc314862d0146 0x259c28e8a088503)) (q (w 0x1b3c34b86ed058e 0x58417181f1094a 0x1a407e82810262 0x1894314862d0036) (w 0x23b20f8c38d05fe 0xcfc051818b0246 0x198a091c0fd03e2 0x90c092818b8902)))) (q (q (q (w 0x8dc0ea82411486 0xf400680130246 0xbfc312861f0146 0x74c14f4123849a) (w 0x8ec11b81671772 0x189431681bd00a6 0x5c04e892c824b 0x7c64b189110a42)) (q (w 0xa061b0836309e9 0xa164b085211255 0x243448c8a590b1d 0x18a430f8069002e) (w 0xa2431683a70c4a 0x7c412683c1024a 0xb1e05180fd0036 0x1a9c1ee858f0509))) (q (q (w 0x1a40f882c7013a 0xe9c31286290c3e 0xf0409282890c5a 0x93405180fd0036) (w 0x12940f089aa83e3 0x1a9c14383dd050a 0x1a407e866b012e 0x1894314861f0036)) (q (w 0x2254170858e850b 0x7c444c888f111a 0xf040928289050a 0x9341c68123074e) (w 0x6c03480fd0146 0x1894314861f0c5a 0x15dc1d5412385fe 0x124c0d74125886e))))) (q (q (q (q (w 0x584231819b03de 0x228c5a488af1752 0x274050809110ce 0x148459e89c11612) (w 0xbfc09187630a3a 0x3f40c380a3007a 0x17f431c41238036 0xb1413f84910552)) (q (w 0x1a643d286e50582 0x129436686d10d42 0xf342328b070436 0x199c317896915ca) (w 0x258c4af80690cd6 0x221400b824d0146 0x25c28f8905013a 0xaec2ad8a2501b6))) (q (q (w 0x6c2448aad03c2 0x7be07e81230a56 0x170c4b385450929 0x19ac0f081ef0c36) (w 0x14ac00d8489155a 0x48c28f896301fa 0xf140f441ef8146 0x584034844b09ea)) (q (w 0x189c4b38545144a 0x232438a8b070436 0x27400b824d03de 0x241444280db012e) (w 0x2ab4051851f12c6 0x48c295801b0912 0x19ac12841e981fa 0x1c54583821b00d2)))) (q (q (q (w 0x5c12681ef1192 0x221406d8097013a 0x28c28f8963120a 0x14ac00d8489155a) (w 0x1c6a0f8c0fd0246 0xd9c1eb87070f62 0x20bc1d0830b0272 0x1804278851314ce)) (q (w 0x164c2f583c507ea 0x1bb43b7878f0b2e 0x7a40f886cf0d2e 0x259c58385450436) (w 0x28c446486270e2a 0x149401e866b03de 0x258c4af895d1206 0x14ac556824d0146))) (q (q (w 0x274442801702c2 0x36c04b851f120a 0x48c2448a250036 0x14ac17e413981fa) (w 0x48c07e84890036 0x28e40fb804483d3 0x1a840ec86030dc2 0xa4437c832b0916)) (q (w 0x26942bc831f04fe 0x19ac10a821b160e 0x25744818883007a 0x934051896312be) (w 0x259c05a852b155a 0x187457289690c46 0x274442801702c2 0x6c06d8097120a)))))) (q (q (q (q (q (w 0x18ac4648489144a 0x147c07e813912c2 0x24d200dc1e90246 0x2845a4403d8bfe) (w 0x58454a4045813a 0xed41d982128147 0x27401981a081b7 0x48e0e6833281fb)) (q (w 0xdea09cc7ab0eb9 0x15142b441e988fa 0x7c6050842083df 0x17742f0820f0b19) (w 0xa260e68300850b 0x9e2154c4b90c71 0x84a13cc27b039a 0x1acc2c8427b8aea))) (q (q (w 0xb8e1178266858f 0x5a17ec0a10849 0x194a17fc8030ff6 0x1c1a19fc6a10f6a) (w 0xe361b380031782 0xe5e32c82b70c31 0x6720e3c1c7002d 0xa5c19143a78106)) (q (w 0xed654b81c48757 0xc221ddc47f0cb9 0x36c1ce430989aa 0xf062a9854681b7) (w 0x107a1e6cb010a75 0xffc27743dd87be 0x39c0c6441189ea 0x17fc4f8443d8a5a)))) (q (q (q (w 0x11fe39f87c6888f 0x122e31286290a91 0xf1e1e383d10719 0xfa2248c2490cb9) (w 0x124e27784ed00b2 0x12561618acb0321 0x1cf224cc1670639 0x18d219fc4db067e)) (q (w 0x1642251c5750bfa 0x16042f144a58b4a 0x127c56f853e894f 0x1154226838c8953) (w 0x12f61748350895b 0x131e3b987890e85 0xf3c268c59709b6 0x15064d3853e8a5f))) (q (q (w 0x15dc26089cb0c75 0xbe617c82668a8f 0x152602c80510841 0x14ea2afc7c70cd9) (w 0x15b626e856194f6 0x15e63368a3f0f85 0x1b922c1c1a7033d 0x6622c7c2c31536)) (q (w 0x103a2ccc083034e 0x19b22d4c53f1656 0x2b2c16145c38f96 0x1ccc4e3853a8b97) (w 0x127456181908ba7 0x1836562818c8bf3 0xf3230cc4c10a75 0x80c0f9463389ee))))) (q (q (q (q (w 0x194e3da864e8407 0x196633687cd0e6d 0x1edc3dc874d0a75 0x1a1628483cc8ccf) (w 0x13fc45d832d103d 0x1ee42af468989fa 0x193632687b70d2f 0xd9a34cc4fd0799)) (q (w 0xd1444e469b8e22 0x158c4f5863a8d43 0x3ac25446a78aee 0x1b2e3aa87368d67) (w 0x1f3a366c3090f9d 0xc3e336830f09aa 0x1b3e2108031083d 0xe72368c9f30c75))) (q (q (w 0x14f21cec41f0d9e 0x10dc29e46cf885a 0x1b8e53d853c8dc3 0x1e1c3c487510a79) (w 0x1bae078818c8dcb 0x1272378c5770ac5 0xd9a37ac74f1582 0x158426d46fd8e16)) (q (w 0xc2c34b86ec8ac3 0x1bb6305865c8d2f 0xe7234cc51d0d31 0x59c51746ff87b6) (w 0x1c3c1b34707968e 0x1d543c585d08e17 0x464079470f8ea6 0x1c4e4e486348e23)))) (q (q (q (w 0x158c2b481fb0afd 0x104c595853c8aff 0x115422683c68e2b 0x103c24d857b0042) (w 0x1c8439785630ad2 0x1d2c3aa87c50ec2 0x19e429c8ae10ea6 0x29ac29f444d870a)) (q (w 0x1c6e3aa874488ab 0x19b2390c16b09e9 0x1a8442146cd8d9a 0x1cb617485788d43) (w 0x1372397c4270ba1 0x103a23fc66d08fe 0x15d431a4733870a 0x1cf62c085dc8e6f))) (q (q (w 0xf023a2c365142d 0x6fc15043c18382 0x185e2ac86168543 0xe7a2a5c1c10a95) (w 0x6fc14f439f86be 0x11a61b18468853f 0x8d2119c1bd0465 0x6f411c4235837a)) (q (w 0x8de0de82368473 0x119a1f3c36107cd 0x6ec0fa446786c6 0x18562ac861483eb) (w 0xfaa11dc1bd0475 0x155c2e043eb86c2 0xfa61b083e88b83 0x28021f6c36107d9))))))) (q (q (q (q (q (q (w 0x155c2e2475386c2 0x16fe2ab85be8b8b 0x1122c6c5550b19 0x7042984045812e) (w 0x1d560de8be48a63 0xe5a3acc1c114d1 0x70424543978902 0x1d7633b89d28917)) (q (w 0x18221ebc35907ad 0x6dc14646098aa2 0x78e0d981e2851b 0xe3a2d7c54f0b5d) (w 0x155c0b8438f86ae 0xb8e04a82e282e3 0xa0a3afc67d143d 0x25c5e940b7816e))) (q (q (w 0x1bae1a286ea8507 0x36a3b1c67b137d 0x288c51940db86be 0x1dbe0da8bc28edb) (w 0x12a224ac3450929 0xd641e344a98a3e 0x1dce34083cc878f 0x12b22d4c5210b51)) (q (w 0x147c57044ad86b6 0x15b628e856c8f0b 0x2842363c1c90d8d 0x19e42a347878cea) (w 0x1ace25b86b28a8f 0x492226c4b50899 0x1a4400141258cfa 0x1a4e34980028d23)))) (q (q (q (w 0xa343c6870005 0x1a34001468b8d16 0x1a3636181c48007 0xd9a0e2c6c50389) (w 0x1c341b346c38e12 0xfee38f83fa86cf 0x1aba336c7cf0cd9 0x1c1435a46af8e0a)) (q (w 0x1a963d886a48d6b 0x1a1a362c7b30f31 0x1ecc0e246878f66 0x1b0e3d986c2838b) (w 0x1a2a382c7a30f35 0x1e8c37e468b8f46 0x1c263bf87668dfb 0xd9a001c77f0005))) (q (q (w 0x1d2434843678efe 0x1c2e3a4870a8d23 0x1b7a355c6f70d55 0x1bdc34946df8dee) (w 0x6ee0dd80168d27 0x5a0e5c1cb002d 0x6c400b41c18382 0x6f60de80168363)) (q (w 0x5a0dfc1bf002d 0x21cc00b41c98392 0x1c3644380168def 0x5a38fc841002d) (w 0x225400b4749911a 0x1dfe44880168ecf 0x5a3c4c81d002d 0x223c00b478b9132))))) (q (q (q (q (w 0x5e3eb80168f1b 0x762004c00903b1 0x4c0ec400f801e 0x76643a81d88027) (w 0x14c22a5c5530a95 0xd943ac453186ca 0xe5e2ac83968eb3 0x702245c3650915)) (q (w 0x21c40d841c186ca 0xd561aa86f68363 0x7622acc9070e19 0x101c0b841d99212) (w 0x1bde425871e82e3 0x1d9a386c90d0e91 0x24543bf471f9232 0x1d9e41387888e93))) (q (q (w 0x1e323bfc91d0f15 0x1f8400b47899222 0x1bae29686ea802f 0x27423b6c6790ed9) (w 0x19cc34c478b8cee 0x1136295844c8d33 0x1c8a399c3cf0e65 0x16342f1478d8e7e)) (q (w 0x1e3e5d68247039a 0x1e460078009037d 0xed23ccc703069d 0x193a1dac57b0afa) (w 0x904199457d95c6 0xc7412082368f37 0x3406687a38646 0x1a3e4ee868e8f4f)))) (q (q (q (w 0x138a3d4cad5082d 0x1541f547ab965a 0x2eb23d8c423083e 0x1ece2ee85e3048e) (w 0x1e0a3dbc1510639 0x42c0e0457d8afa 0x14c11b4783821e 0x1eee2be85ce8f73)) (q (w 0x2d223dec78d09c5 0x1f0600780130012 0x13ba3e1c00702e5 0x127409887c58896) (w 0x1f2e5c387248f8f 0xe2420a47cd8bd6 0x1e3426d47cf80da 0x1f8654584dc8faf))) (q (q (w 0x136c3fdc71b0ec1 0x200e1e783850ac6 0x108a40ec70306a5 0x209e02a8005167e) (w 0x219e1ce884187d6 0x21ae087810b1691 0x1712437c47b0cc1 0x166c2d088718486)) (q (w 0x21d601781ba90e7 0x21de2ff85011481 0x126a3b5c6930ed5 0x77439a487995aa) (w 0x151424d859110fb 0x220622983cf070a 0x1292442c089033d 0x17fc2a2875d16f2)))))) (q (q (q (q (q (w 0x221e0b384f0894b 0x2842444c10f033d 0x28bc508488d968e 0x22462ff88ba911f) (w 0x13b244ac60f0cb9 0x21ca44cc44b078a 0xe142b1487387be 0x239e15b86629137)) (q (w 0x1d0215bc2b70c2d 0x15d42ee48f7970e 0x24262ff868e920f 0xade32e82b70cc5) (w 0x1f02486c3ff0b35 0x145c1bd47c1915e 0x11f41dd45158a2a 0xecc1d785dc8777))) (q (q (w 0x17841dc85de8a2f 0x249e21689e88773 0x25e61fb83f3081d 0x2d2215ec2bd0519) (w 0x66c02a80890192 0x26960ce84ef09e2 0x19424d3c42d0a7d 0x298c29d49ab8cce)) (q (w 0xf9427849ad869a 0xabc30b49b182d6 0xc8c1958236937b 0x1bd637a853a937f) (w 0xa7a483c9070ac5 0xc8c18f89c1855a 0xedc1de8a469387 0x13c40668466938f)))) (q (q (q (w 0x193e2d2864e9397 0x1e9a4e7c3850935 0x274623387a7819e 0x3344e9c3e909e1) (w 0x27b62498467001a 0x37a4f8c4310ba1 0x2fe096812f017e 0xdea096c32b0f81)) (q (w 0x21c2097c5110a1a 0x14362cd85a10812 0x14460a981a51349 0xb1a438c5b90cb9) (w 0x13bc278844b078a 0x26962c2837a858f 0x27ce26484c506f5 0x27ee26784cd06f5))) (q (q (w 0x267623e84051339 0x198a4e5c9cb09d9 0x1982500c5b70656 0xa7a502c611064e) (w 0x282618d831f0196 0x282e3e48b870bd5 0x137a506c2dd0af1 0x157a507c53b14f6)) (q (w 0x28762f88a178e2e 0x19644e7c453139d 0x287e53087748cb3 0x197a511c40506f5) (w 0xac40964a258b76 0xdec2dc86ec825b 0x67222fc45f14ce 0x272a514c091034a))))) (q (q (q (q (w 0x1436439850d06ea 0x21ce20f83b10739 0x17ac2f882a70c11 0x299c44a837a9463) (w 0x28ce25b83cc912b 0x4aa286c3df0a19 0x28d659f80350056 0x127424d8023071d)) (q (w 0x28e60298420871f 0x126a51dc5ff1355 0x272429d4a3d958e 0x28fe07881909393) (w 0x13d20f4c3ff03d1 0x1772525c46502d2 0x10e40bf4a598802 0x1bfe1b786fe82ff))) (q (q (w 0x16c44e383bb06f5 0x109402c819c94b7 0x1e3e200878e94c7 0xa123d9ca590f65) (w 0xa64191478f8f1e 0x277e4ef863a94b3 0x14fa534c6db0519 0xe6c2124a6b896a)) (q (w 0x29d623084ee94e7 0x1e52389c7130a7d 0x1e643cb4a778d96 0x16e415b47978bd6) (w 0xdd42e042b786ea 0x10dc387875e8f33 0x29ee229849c8e1f 0x17e253ec4530935)))) (q (q (q (w 0x66a2fcc0e708a6 0x2cb42504a7f8216 0x1bcc1854a8b89b6 0xec44e387b0952f) (w 0x1b7c34d49c786de 0x2a6e15386df851a 0x2a761e787d70e65 0x284254fc7290ee9)) (q (w 0x1a045084aa18cfe 0x1774322865c9547 0x2a8c4554aa58b72 0xdec23b8492954f) (w 0x2ab606784669553 0x197a3cfc6910f3d 0x14244d54aaf848e 0x1eee33487ba9563))) (q (q (w 0x18a559c2150b25 0x19a429940638806 0x1372201c74d15c6 0x12dc4534ab78276) (w 0x236419688209573 0x1d7a55dc4fd09fe 0x6943ed49e793ce 0x8ac18f4abd9042)) (q (w 0x2b2e0a68ad0958b 0x235a566c4b713d1 0x8b41914ad785d2 0x1cae40e872a95b3) (w 0x1dca56dca5d1179 0xba41a94ae189fe 0x2b2e0a78aca95cb 0xc8a572c70315c9)))))))) (q (q (q (q (q (q (q (w 0x6944104ae78462 0x231257fc7db09fe 0x3e408687ff096e 0x130417489ac9603) (w 0x1f6c13888d2935b 0x5043494b07885a 0xc3452e413d827a 0xc360b384f48283)) (q (w 0x2c2600d86810a7d 0x2c5e18f82ad0645 0x2334009800f15a1 0x2c8621787da963b) (w 0x2c72591c4ff0ad9 0xcb43314b1d8012 0x2cf6196831e9663 0x231c410815709e5))) (q (q (w 0xc7a279c4fd0a12 0x1d142d04b43845a 0x2d3e04c8424969b 0x2d5617c81f504cd) (w 0x2cbe53e8453165d 0x13b23b6c76d1191 0x2d025abc4f1019a 0x2842114b4181ce)) (q (w 0xf042fd862e96b3 0x18be5638ba28783 0xfaa40ec81d0e71 0x2d642128b5b87fa) (w 0x2dce21785a896db 0x1ea61c287a9139d 0x1eae22987ab139d 0x2cb62718b2d0935)))) (q (q (q (w 0x2de60b1815f15a1 0x16842ce840107cd 0x2c661e28b1896f7 0x2c725bec27116c9) (w 0xa6418e4b1d919a 0x18743148adc96ff 0x12dc35b88d69703 0x15dc3684b838982)) (q (w 0x2e162b881f48da3 0x15dc31d89eb0acd 0x12ac08b49eb85d2 0x8240fa4b89806a) (w 0xc7c065831a9717 0x2e3e12285e0971b 0x227452a808f1641 0x4d4294818e94ab))) (q (q (w 0x17cc23d86169643 0x17ce4fa890688f7 0x164a483ca6709dd 0x2e5c2f54b918b46) (w 0x278a5cac5691727 0x1a524f1c4c30f4a 0xb40df4695842e 0x9ac5b04b99818e)) (q (w 0xff42224b9d839a 0x4340b081a0973f 0x91415683329743 0x2e9616983229747) (w 0x288a5d4c0c7037d 0x288e27a84f108f2 0x2c6a5adcb5b0845 0x8ac4e14b1b85be))))) (q (q (q (q (w 0x6f40dd82669387 0xd7c1b082fc9757 0x298e04b8a62975f 0x1b4a5d9c111033d) (w 0x77c2ca46d38436 0x2ede1be8568976b 0x109421083af1445 0x15f62be85cc9773)) (q (w 0x4aa5ddc2490b89 0x17fc31b412b841a 0x2efe2f088ee977b 0x6825e0c7170be1) (w 0x13c25e1c1610192 0x294a5e2c1530a26 0xc725e4c10f0216 0x11e427849bf937e))) (q (q (w 0xf84390c72108ce 0x1400681169797 0x2f3623c8466822f 0x241a10ec3950439) (w 0xa041b8850b10de 0x21be21d8b3e872b 0x2f4e2ff84c11481 0x2cfa5eac5450b25)) (q (w 0x18844ac43b38766 0x2f6e1d88b3e97af 0x99a5eec14f0339 0x3540bc45718ae2) (w 0x15142f64179826e 0x2f8e2c285dc97bf 0x2f962ce84010b41 0x2f9e039807d0fa9)))) (q (q (q (w 0x2f9c426806f0fc5 0x2fa621687e297cf 0x2fae1a383431089 0x2fb64c88685106d) (w 0x12524d3c67d134d 0x1a042bc449581e2 0x16745dd831e97df 0x1b8c26f4bbb97ca)) (q (w 0x1b8e335866909fe 0x1c7a5f8c627116d 0x2fce4b9800f0012 0x23a400780091529) (w 0x3fc04d819e97eb 0xcf619e884497ef 0x104a57dc16115f5 0x2fe633584df0f1a))) (q (q (w 0x2efe2138431177d 0x240de81bb04bd 0x15b25fdc1d9001e 0x14443a4bfd896a) (w 0x15b243ac26304be 0x4c5fa4bff88a6 0x1a865f586a09803 0x13dc280866311b1)) (q (w 0x300e5c6887497d7 0xc7a5fdc01317f5 0x2fec1108c039806 0x2bd2602c84b10ae) (w 0x2c642094af58676 0x1be42d28b2910b6 0x19ac33483530f76 0x11a258cc5ff0862)))))) (q (q (q (q (q (w 0x1bda234c4e708f2 0x4c42b8009001e 0x1a458c44e790ae 0x185a58cc09f109a) (w 0x198c603c65f0902 0x217c58c88631813 0xc6c0f5829704ce 0x218442582dd0d8e)) (q (w 0x9a413587d510ba 0x211c11f8245048e 0xb3c12f46c789ce 0x211c27382210d8e) (w 0x18de5ba86368d8f 0xbac5a383350d8d 0x1b1e57a82ef05e6 0x1b1a58cc26b10e9))) (q (q (w 0x101c5d646c78676 0x6825bac5df0bc6 0x1b8a605c0f902be 0x72a606c3cf085e) (w 0x2e52607c0950136 0x18e25cac38508a6 0x33c27a4c119392 0x10bc1e787149827)) (q (w 0x2dea38ac66b0cd2 0xac418d4c158eb2 0x82c102825e982f 0x16dc6038a009833) (w 0x69c44245b78656 0x301e27f86e49403 0x2ff6334845317f9 0x2c4a60dc9f70e85)))) (q (q (q (w 0xfa260ec0690e2a 0x307e27a84110142 0x3d20c5c18b0c2d 0x1052610c267044a) (w 0x12d41c2842f10f2 0x23ac3ee88e511be 0x21e633588f311c2 0x177c27b812512e1)) (q (w 0x257c4b684b50e76 0x15542ab89770fd6 0x9640098aed0666 0x21e45d383230442) (w 0x1a4315862d0142 0x90419147eb8342 0x1fac51787c1174e 0x69c09080d10896))) (q (q (w 0xb74165819b0346 0xbac19c83350d8e 0x28f2090c2ef05e6 0x16ec5ce47eb870a) (w 0x28f6217845490f3 0xc7a611c09b0341 0x1c32612c2210b16 0x10541c28c278c56)) (q (w 0x12d429f874b1652 0x18b45298a93085e 0x1145a5877f002e 0x1a404d8095011e) (w 0x1b1c33586690342 0x30a609082f30672 0x229c5b4838508a9 0x22c4316866b0cd2))))) (q (q (q (q (w 0x2294455842f00d2 0x66c0d387d9008a 0x48436382f30c56 0x1b1c0d08c290672) (w 0x19a427f8a648243 0x1b1c52a82dd0cd6 0x15ca22ac3370672 0x152c58e88cf0422)) (q (w 0x8b4110825b070a 0x33c2318323118a 0xdf41e284f51496 0x230433584150826) (w 0x2c72525cbb100d2 0xc8c56e822105ee 0x13dc27780cf08c6 0x2ca43a5853d0a7e))) (q (q (w 0x11544638bb11496 0x2c4c52a882114ae 0x66c0d081a30136 0xce4363866b0cd2) (w 0xcdc09088bd138a 0xcdc09088c9066a 0x47c52b819c8243 0x48408080ff01f2)) (q (w 0x47e19b83390d8e 0x15b2090c2ab182d 0xbd41e08add0896 0x9941058b1d0566) (w 0x2db401b839b0732 0x8844688c0d1186 0x4c4334822d062e 0x1f6c04d81631182)))) (q (q (q (w 0x2c7c27f80ff1402 0x5444108b79138a 0xcd445e8167118e 0x115619b811f0d8e) (w 0xcdc19a81211179 0x81412e4a4b88aa 0x10dc5324c178416 0x305c58e8b1911a6)) (q (w 0x2c7c27f84551496 0x231c4108a010fb6 0x57c0a880ff0136 0x22f44608b7902ce) (w 0xb743358669138a 0x47c19b83350d8e 0x62e0c5861488ab 0x18562178437125d))) (q (q (w 0x20f627e84ff1079 0x1154525c1eb04cd 0x208c60688e294cb 0x2c6647688df0fba) (w 0x305e098816302ca 0x4c40af81611631 0x2a546068b0a9633 0x5c3c48b4b0ece)) (q (w 0x2c660988c171632 0x23940b1815f1525 0x13fc37285d0982f 0x208c4718577086e) (w 0x23cc47788eb0fba 0x19a40af814d02c2 0x238a372c3350cd6 0x5942e88823180e))))))) (q (q (q (q (q (q (w 0x2a542bb8437029e 0x23cc47788eb0fba 0x1b9419a866b0cd2 0xb240f68c170636) (w 0x99c2c5826b04d2 0x47c19a8a6504c6 0x1746363845505e6 0x105a372c1d51829)) (q (w 0x23ac1c284530f7a 0x189c31588e111e2 0x1b9447683cf0c5a 0x57c0b088df11c6) (w 0x25403481310cd6 0x47c2e884550142 0x1d22372c6c7066a 0x16ec1e78bf90862))) (q (q (w 0x198432f878909ee 0x21dc48f832b0b6e 0x1d9c0938919095e 0x10431380df0c2e) (w 0xda41b68b0b02a2 0x7243bf8a951696 0x65405086e5002e 0x1a404d8095011e)) (q (w 0xcd416e86690ba2 0xbcc175811f0262 0x1b1c22a810105de 0x229c2298bf08083) (w 0x115438388a90c5a 0x2da206fc339023e 0x13fc06f856d0c5a 0x22a40a8881f1156)))) (q (q (q (w 0x19a40208707145e 0xbcc08f81310672 0x4a020c6c708aa 0x2ff2093c15f11d2) (w 0x257c4a7897309fe 0x2431389771062 0x1be453c84e2832b 0x2dec3c48353079e)) (q (w 0x99c22980a11696 0x6ec58586270e3e 0x18b457681950382 0x2fd40b1816702a2) (w 0x1040ec87c1024e 0xcd416e866b0cd2 0xbac08f81310672 0x1b1c22a82ef05e6))) (q (q (w 0x59c0a881948083 0x49c57681bd17ea 0x15c098833503b2 0x13fc5b4856c824f) (w 0x4c433480df1156 0x54440f81671152 0x10409382210672 0x115417582f305de)) (q (w 0xe4206fc6c7023e 0x28bc11281eb0136 0xbcc177812701be 0x1b1c08f845505d6) (w 0xb3c61040df8082 0xbcc1778127145e 0x10402b845505d6 0x23d20cac11f0d8e))))) (q (q (q (q (w 0x2efc5218bf90a02 0x237c1e786270316 0x1a404780a10fba 0x23b441188e3032a) (w 0x2a54112814d02c2 0x15c0988335145e 0x49c121823f0482 0x115417582f305de)) (q (w 0x37c02086c7023e 0x57c1108b48832b 0x1b1c09380df032a 0xbbc17982eb0672) (w 0x47c020805708aa 0x14fa020c4550c5a 0x19ac334875f17d2 0x47e3348b2281bf))) (q (q (w 0x49e33586691479 0x22d40cac4370a8d 0x1ff43ec88b11156 0x13fc41142259172) (w 0x16c42ef42f391ca 0x11561e7840e8723 0x28822dbc3cf0825 0x25400b45d18c5a)) (q (w 0xbea363c09b011e 0xbee31680410c3e 0xfa2372ca1f0b2d 0x1f6a3dec4f50822) (w 0x444611491f866e 0x118c60f8ba0943f 0x59c1408a1f037a 0x234250fc22d0456)))) (q (q (q (w 0x18b458a4a3d866e 0x26c19b8a5694cb 0x13f42b64b15849a 0x2efe19b88c69743) (w 0xc7a3e0c3390f81 0x1f5c20b4be982ce 0x14244ad47d78cd6 0x24c241ec83d105a)) (q (w 0x17fc3f9403d807a 0x19a46084bf58fee 0x14c18f4bf98cd6 0xc8a603c163033a) (w 0x2e6418e4c11853e 0x182c32f4b99833a 0x174e2e98a7a983f 0x1bd633586690de9))) (q (q (w 0x1f6a5cccc071731 0x10242e04c0780e6 0x303458386e29853 0xe140934b07879e) (w 0x271458a819c9857 0x2dea617c151185b 0xcdc58e4b7b845a 0x30ce19b88209863)) (q (w 0x9944618b07163d 0x28f401a816316da 0x231c0cf8033142a 0x27145bc813102ce) (w 0x30d627f8b1e960f 0x2c546198337160d 0x2c1e6168c2f138a 0x236258ac6230781)))))) (q (q (q (q (q (w 0xcdc2794c2d866e 0x57c0ce44f389ee 0x13cc58f4c2f960e 0x2c7c60e8bbe89e7) (w 0x3243de83ed09e6 0xc8c1168a3d0336 0x284583815f001a 0x2714617808f123e)) (q (w 0xfb45268c2c87db 0x30ca1f6cb0702be 0x17dc3de44f3986a 0xcdc46a45f7801a) (w 0x13cc38a8b1e949b 0x8b451e85f7177e 0x1a4583815f0646 0x23c48f8b130142))) (q (q (w 0xfb61f689c5185e 0x57c1f680c70335 0x20f45b543ed960e 0x197c614866089e7) (w 0x2dd248fc2b30e2b 0x2bd251ec25f045a 0x22c12e43ed87da 0x992583c26d03ce)) (q (w 0x139a589c02d0066 0x146258fc26f04d6 0x120428a840514ce 0x7340e98c0496d7) (w 0x1d625dfc249048e 0x19c42e64c0590ae 0x9940298238983b 0x82c10281cd1832)))) (q (q (q (w 0x30b62bb85cc9853 0x30be139827509cd 0x30ce24d8ad5081d 0xa9615280b90579) (w 0xaf62d888e713f9 0x239e32f8b6b0cc5 0x297a5b5c5810bbd 0xc9c32f4a5f89fe)) (q (w 0x1a0450e4c358c22 0xae42298af504fe 0x190c427885f16a2 0x178c310861f0c36) (w 0x1464241861d10b2 0x214c0bb801b09a6 0x299c28a88511032 0x215c42585e30b0a))) (q (q (w 0x281420483270c22 0x2b32241cc350b62 0x213c57a87f90d02 0x214c310861f05ea) (w 0x17544ce86490036 0x190e42b884b084e 0x2bd43fc86811465 0xf3250ec01b05ea)) (q (w 0x28ce00d8681066e 0x28743248acd895e 0x188430f8845109e 0x287642984f70c22) (w 0x30d432184830bae 0x1922241c611140a 0x17742f186550416 0x13dc56646438b0e))))) (q (q (q (q (w 0x2f9c5694acd90a6 0x183c29e817f0eae 0x1a8432481e10d02 0x30bc58f820b1086) (w 0x21142c388571096 0x12dc5194ad3884e 0x195432482f70ff2 0x2b343218ad30bbe)) (q (w 0x1874422884f10b2 0x6c42986210c3e 0x15fa321c58709ee 0x1e743b48a31091a) (w 0x11cc25983670e16 0x164429e89e907e6 0x27d40ee87170e96 0x1a042e1855f13ba))) (q (q (w 0x192c42a884915ea 0x109c31086310b8e 0x2d442f185df0b46 0xe4442d861b10be) (w 0x147c30e88590b0e 0xfce429861f109e 0x170c1e189f5176d 0x17745a885b906f6)) (q (w 0x11ce42b884b148e 0x2fc1c286b30ff1 0x5fc598884d0356 0x1a0423984270bb2) (w 0x784307801b10a6 0x83442186a10c92 0xfcc6178b1f0416 0x190c2c388571096)))) (q (q (q (w 0x213c31088450c36 0x2fe30e88590c3e 0x6c42982df17dd 0x16e44fd8af50ff2) (w 0x211405f863f0cba 0x190c42b884b0c42 0xfce00d8ace817f 0x285c2f64473869e)) (q (w 0x1a04239448d96a2 0x120c05f84e68d67 0x120e246885e817f 0xe4402d8b1f0465) (w 0x120c2d8859d0b36 0x18744228859050e 0x73c42b86210a62 0x182c42f85fd0b0e))) (q (q (w 0xcf434080bf108e 0x120e00d80bf0c42 0xa1c34080eb0b1d 0xbdc427885f0ff2) (w 0x192430f861b05ba 0xcf442288470906 0x6c05f85870c42 0x2874330448390a6)) (q (w 0x123630886490562 0x4ec55b83090e8d 0x1454428881908a6 0x215c42584f714ce) (w 0x112c5e0430990be 0xdec34084870abe 0x19745a882b50b72 0x147c18489fd0cc2))))))))) (q (q (q (q (q (q (q (q (w 0x214c42f88571096 0xcf4427885f050e 0x188430f861b108a 0x187442c848d0b0a) (w 0x211c24184e70c22 0x120e3208309817e 0x120c50e864309cd 0x7843408b1a891b)) (q (w 0xcf458f80eb1086 0x188442c85e3108a 0x213c3fc88530c3a 0x19742dc89f313f6) (w 0xcf631f88571096 0x6c4298681140d 0xcf44238427095e 0x12342418309017e))) (q (q (w 0x120e308865c867b 0x3ac14382df0b1d 0x186c340884510be 0x214c00d83350c42) (w 0x27cc4fd884f0ff2 0x123419e84830b72 0x212c05f88470612 0x2ccc39640bf90ae)) (q (w 0x211c43083350613 0xc24430433d8ff2 0x2162246c0bf0ff2 0x164c315862716a2) (w 0x12e429d874b16ee 0x214c334885b09ee 0x2bd4147831b042a 0x197c2d185b1091a)))) (q (q (q (w 0x213c19e83270cc2 0xcf63fc80bf10c2 0x2bd2246c3cf09bd 0x110c1bd458f8c5a) (w 0x21842c783088c87 0xc2619e87f9017e 0x158a19ec15d09dd 0x13f4428458f9726)) (q (w 0x1cb636a82528e17 0x5d2346c6d90d19 0xf7c21046d980b2 0x25ac33c89968ed3) (w 0x27dc2e14843966e 0x114c545484b8a8a 0x281e5b488aa93ef 0x285e47984b91001))) (q (q (w 0x18b445c84b9114d 0x287644e87fd0c42 0x28ce46b84b90ffd 0x2b3617f84b90efd) (w 0x2b4e25a84b91015 0x2b4c40a84b712d1 0x24e4260880695a7 0x158c5cb85f09637)) (q (w 0x2cce2d287ba9663 0x2cde0b081650375 0x2b4e5698b1b128d 0x203a58dc62d14a5) (w 0x259a5b4c963096e 0x97a5c9c813096e 0x7942734b9780a6 0x2e5e5cb82649783))))) (q (q (q (q (w 0x114c53d8a770be1 0x83c104826494ef 0x58c0af8b1a97cf 0xfac4d04bef946e) (w 0x96c1914c2f86de 0x42c14a81a1186f 0x2d7604a8b5c9873 0x138a61dc3850951)) (q (w 0x19ac1e785451836 0x306c5bd89109837 0x24643868453070a 0x23e45bc862703da) (w 0x7045298337175e 0x2c2c0af8a650376 0x76c098816702c6 0x8ac5d441c18342))) (q (q (w 0x2312532c31d063e 0x17f415c4c3d866e 0x1a6c03a8692987f 0x3e407f8ad080eb) (w 0xd961b2854a81f3 0x1d62298c5530a61 0x154c245454b8aa6 0x5c612381708917)) (q (w 0x18a066c0cd08d1 0x44c5e44063809e 0x1d6601b8b8488d3 0x7a25c0c62b1701) (w 0x40407c41e986c2 0x2c060858b0081f3 0x2f8a3c8c0130f21 0x19bc2994b858876)))) (q (q (q (w 0x29ee2928a7a8a67 0x21e2500c0ff1401 0x149c399487983aa 0x289e2948a268e67) (w 0x271a4e7c527139d 0x14b451f49c7876e 0x1b3e33e86ce947f 0x124a5e4c6810699)) (q (w 0x19bc43b4493956a 0x117e1b1845e90ef 0x50232cc5270cb1 0xa045114141866a) (w 0x29063348a409447 0x17da1bcc3790729 0x19dc4fc439582c2 0x111e33784468bef))) (q (q (w 0x1eaa297c5270a5d 0x19e44d646778a4e 0x26b62928b2c8f57 0x2ac24fcc5251515) (w 0x14a42fc4a8b8ce6 0xed62a683b48bf3 0x27aa296c52d1681 0x6c11249eb8cf6)) (q (w 0x2cb62958c32844b 0x27b2389c6790e25 0xce436849ed956a 0x200e29588028da3) (w 0x12f24d3c521134d 0x16c1f344bd8cf6 0x1e425a0c59b0b3a 0xd04513479183b2)))))) (q (q (q (q (q (w 0x289e2928a7c8683 0x1b3a51fc345147d 0x19d454645218a42 0x29f60ea8b9c8d9f) (w 0x2cba4e1c00d1385 0x14ac3d44a8d8a4a 0x2a762958a9c8f53 0x2f4a597c0a116d9)) (q (w 0x14944fb4b6d8cde 0x2206295888093ef 0x1052368c67f0da1 0x147c1c2842f00e6) (w 0x17d62fa89bc8a3f 0x28424dec8e91801 0x114c08f4b9d8676 0x1b41c3841497a7))) (q (q (w 0x1a4592406d8cd6 0x1f0e00287c2964b 0x300649a842f0fed 0x30ce3e9842f1051) (w 0x2eb22b3c9a30acd 0xf3c3d44bad86de 0x2ff627e8bfc9883 0x21be0f8886f05f9)) (q (w 0x177a2b3c5750acd 0x260a621c5550aae 0x7ca622c935070a 0x2d82623c1cf0c56) (w 0x1632624c1ed03ca 0x19a45584bad975a 0x53453f4ab18cd6 0x2cbc6178b3e9897)))) (q (q (q (w 0x313e02d8bd0989b 0x1fd2628c05710e9 0x18bc24f4c2b9856 0x19ac33483850aee) (w 0x30ee3348c3a8c5f 0x15dc4cb4c53885a 0x17fc5454c559306 0x315e080819a9517)) (q (w 0x16742cd805b0465 0x316e36481e298b3 0x2eaa507c4ff141d 0x3d262ec10b021e) (w 0x114c4d64c5f87be 0x27c04c86f6935b 0x2f8604f8be098c3 0x1712631c62b10b1))) (q (q (w 0x303a2e2c59d17ca 0x15dc4c94395872a 0x4c5d54c6592fe 0x7ac08782da98cf) (w 0x3c009877e98d3 0x2f42635c9770012 0x2522636c00507c6 0x165a637c9450bfe)) (q (w 0x10bc61d4c71879e 0x19ac3348a0e98e7 0x27264e4863a941f 0x2c2205c40b00c9) (w 0x2ff45484c758126 0x79416d4bfd8e3e 0x178420d859a98ef 0x3140f982da98f3))))) (q (q (q (q (w 0x114c2f54c7b800e 0x16ec0c58a2498fb 0x289637784148317 0x24c263fc28f0f21) (w 0x26323f9c7f30862 0x1732640c9910bfe 0x15142bb85ed1432 0x1a0c21245cd8cd2)) (q (w 0x17fc46b4683813e 0x140c42f4a1991aa 0x8ac060816c9907 0x5b618d831d0572) (w 0x226a519ca331189 0x226e427885916a2 0x21ce439835f083d 0x304e0b48c130639))) (q (q (w 0x1b82539c09f14e5 0x2d1a370c66b0cd2 0x320a642c6f703d6 0x98a641c6270c42) (w 0xa3c18c4c8784e2 0x9b463f4c89864a 0x7ac04582db04ca 0x100c29d408b820a)) (q (w 0x323614b831a9917 0x8b45df8c050b39 0x2d1a5dfc335108e 0x14437b4c05963e) (w 0x324601680c5191f 0x102433086210c2d 0x73c2e0c5c106ea 0x2d32649c627039a)))) (q (q (q (w 0x1a420983c50c56 0x2ca4649822d142a 0x19a421885cf0f02 0x2bd40f286270cd6) (w 0x9bc42e8335108e 0x31822e7c5a3168e 0x211c1168a15171a 0x173c42685c1066a)) (q (w 0x79431381cd039e 0x17065a3826f15ea 0x16fc116854b0b89 0x73419a88470b82) (w 0x16fe5a3826f15ea 0x164c5bb87811839 0x216c2d28b510aee 0x1706431862110c2))) (q (q (w 0x140c2bb830910b9 0x19ac33486390c76 0xacc430804105ba 0xf14212884c8613) (w 0x158c1c183668b9f 0x113c14683b50db6 0x16ac2f585ed017a 0xfd432f88630a06)) (q (w 0x130c2cb85930b46 0xc243d289a316ee 0x139c15182b30562 0xcdc42a883f1092) (w 0x217c42d8221042a 0x8b4315885916a2 0x189c5a38335108e 0x1fe431088610972))))))) (q (q (q (q (q (q (w 0x2bd4316884f0082 0x2d9c397841e817b 0x226c1be87ad109a 0x21742bb86a70c76) (w 0x164c1e285a30bbe 0x19a44d18b770b2e 0x211c5868b5110b6 0x214a184c859066a)) (q (w 0x109c33586690a7e 0x18ec2bb885d0bc6 0x2d1c184874b0f4a 0xb7433482110416) (w 0x189c3158859059e 0x1fe4316884f0972 0x85405e88610082 0xb3e0e9891e817b))) (q (q (w 0x4841808c19168d 0x211c57a8621017a 0x18da05ec041066a 0x19a430c43098cd2) (w 0x2ddc32943678cd6 0x29ea1fac5450b26 0xcac27345ab8972 0x30243cc86168c33)) (q (w 0x4437b46378e2a 0x2c7c12f400b8016 0x1b6e0ac8c888ca7 0x14ca397c62115e9) (w 0x1e0633585010fc2 0x1e0443183270c31 0x213c0f2885f08a6 0xb6c40c88510c4e)))) (q (q (q (w 0x3140aa81690c5a 0x2f45c683230262 0x2bd414a872f10c2 0x1e0230cc335108e) (w 0x18645a3478188a6 0x211c0ac8c848c33 0x32123cccaf5066a 0x218c3c0885102d6)) (q (w 0x217c098872f10c2 0x2bd4316884f0c4e 0x211c19187991032 0x2f023ccc619066a) (w 0x1e645a383270656 0x1e6657a8335108e 0x2d1a3d6c02d191d 0x1e6416d87ad04ce))) (q (q (w 0xc8c30c8af5017a 0x28923ccc335108e 0x1f544f883850862 0x31841368577109a) (w 0x97c42c884f00d2 0x2174315862d04ce 0xcac63f81e50ca6 0x2184335866910ae)) (q (w 0x2bd414786190e5e 0x1eb619a88470f32 0x168c2d2859f10b5 0x2143ea84310f76) (w 0x1864630884d00aa 0x10c4599885a8f77 0x2c1c2a587d51776 0x218c18987bb0dee))))) (q (q (q (q (w 0xa5c42f87ad0a06 0xa3c329885d0e5e 0xcd44238af50f32 0xc4e30c8c61109a) (w 0xc4c63f824504bd 0x211c57a879910ae 0x16942e64313866a 0x2d1450a885910b6)) (q (w 0x2184329885d0626 0x140c431828f04fe 0x1e6414b885f0f5a 0x1cbc19a884715ea) (w 0x15dc53e885c8627 0x17b43c989f50aca 0x21645df824916a2 0x76c0f281ed18fe))) (q (q (w 0x215c3d685030626 0x217c13f872f10c2 0x211c57a8799052e 0x300a189cb47066a) (w 0x2c19a8847163e 0x194e30c8b470626 0xcd4423828f0635 0x194e329831315ea)) (q (w 0x1cbc430857710ba 0x211c189831a8f33 0x91c60447ad866a 0x16fc3ea47bb8c6e) (w 0x31fc2ce887504da 0x2c57a8857177e 0xcd4423831f0c32 0x316a2dfcb470626)))) (q (q (q (w 0x1bc42d38025038a 0xb9c4fa85cd0aca 0x17b4184879305ca 0xce42df885b16a2) (w 0x194c42e87ad04fe 0x20fc2ad87450f32 0x1cbc43082bb10aa 0x2bd41898c8d10be)) (q (w 0x2bd2184c335108e 0xc2463145a78c56 0x114c401430995ea 0x16fc3dd88748b9b) (w 0x171c5a385a70e8a 0xa3c18f86190016 0x217c18485030636 0x2bd4189872f191a))) (q (q (w 0x2d1a184c335108e 0xc2442e8c0510ea 0xc4c18d831f051e 0xcd442386190016) (w 0x13d4428400b95ea 0x18dc2e04309878a 0x8b4110821510ba 0x18840058335108e)) (q (w 0xc4e57a862b10b2 0x301413280270425 0x31fc16a86f70626 0x2f442b828f052a) (w 0x2c115822115ea 0xb6a109c335108e 0x79413282d59922 0x2bd405e84e7180a)))))) (q (q (q (q (q (w 0xcd4423800b0442 0x2f412d82d48b4f 0x173a16ac00b15ea 0x2ddc24f8597070a) (w 0x2c10a866b158e 0x18e40698c3e8b7f 0x16fc35687a50236 0x4143fc82e90972)) (q (w 0x7ac16d80e1006a 0x216c57a80bd0cd2 0xcd44238b47045a 0x5fc42640d38016) (w 0x2dd42f18b950c26 0x5b40ed82570bfa 0x5540b482db10a2 0x34c37b8015018a))) (q (q (w 0x2bd405e88570b4e 0x2c116822b0442 0xcd4423831d05aa 0x31f442845a7968e) (w 0x1bdc3ad81690e2e 0x2bd40ed81eb0aca 0xcd4423800b0456 0x18e42df87a48b9f)) (q (w 0xd43fc82e90972 0x31413e86f70116 0x173c16d826501c2 0x15dc0e787150bfa) (w 0x169c42e83130b82 0x215c109831d05aa 0x88410a80bd0cd2 0x218442f885b0456)))) (q (q (q (w 0x2d44316884f0c42 0x8b457a862b10b2 0x2c19a8847168e 0x5b42fe85ce8117) (w 0x3140aa816905b6 0x2f9c27380d30dee 0x2bd405e831d05aa 0x2c5a3822b0442)) (q (w 0x218442c8335108e 0x168c14240d38aea 0x70c20a8593084e 0xe143b0875b0e52) (w 0x27c034884d1136 0xc4c37b8be70b12 0x34c147829518fe 0x213c5a8808b0aea))) (q (q (w 0x18ac310862d10b2 0x85457a866b10ae 0x8b442d822b0442 0x2c19a8847168e) (w 0x1be41a9408b90be 0x2d4417484b90b7e 0x41442c88610ff2 0x1884070802d006a)) (q (w 0x18b416d884f0c56 0x2bd405e866903d6 0xc445a3822d10b6 0xcd4423800b0116) (w 0x1be41be85be81a7 0x301442e83530d4e 0x8b442d8669064e 0x2c19a8847168e))))) (q (q (q (q (w 0x188443084b905d2 0x16ac428410595ea 0x13dc3d286bf158e 0x218c6418a410c72) (w 0xba425c810502db 0x32407d82650ff2 0x217c33480e105b2 0x8ac06986f70116)) (q (w 0x211c5a3822d16a2 0x1884430800b066a 0x2eb45ba410595ea 0xc9c2e0885d1892) (w 0x215c0f2825709ce 0x211c1168221042a 0x18842ad800b066a 0x19a40b6421395ea))) (q (q (w 0x218425c8335108e 0x165a0b6caf50c42 0x2b1c5bb85ab0612 0x9ea16ac00b042a) (w 0x1e9408e863b0076 0xc9c27382d50d5a 0x96417484b902da 0x32407d81050ff2)) (q (w 0x218410982db01c2 0x2bd405e86690c42 0xc4442f885b0442 0x34c37b808b062a) (w 0x2d1c1168b510456 0x318c0058335108e 0x189c57a862d109e 0x19bc484400b95ea)))) (q (q (q (w 0x2f60b488748117 0xc72069c2870585 0x43c17f4105864e 0x1244330416d8216) (w 0x3c00487888427 0x6f213dc96f0026 0x2a9a161c0130012 0x15142e642d5945a)) (q (w 0x86c5da8a2a8613 0x16440ef82528627 0x23ac2a2834303c2 0xc4a0efc8f1117a) (w 0x77e0ef8253866a 0xa762f6829d049d 0x23ac4718c4111c1 0x116a189c8ed11e2))) (q (q (w 0xf3c4a5445b866a 0xd0c45e4491924a 0x1b4c37344e7866a 0xb060f082870582) (w 0x12dc2fc45898686 0x125446388c90ffe 0x39440344958036 0x19e454740e581e2)) (q (w 0x2a4c27f8a888b4f 0x2454945bf8ece 0x27a22e0c00f0026 0x8e413145cd8cf2) (w 0x23122e7c005005e 0x39607287ff01ce 0x16de46885b71185 0x1c322e0c95f0b81)))))))) (q (q (q (q (q (q (q (w 0x25b400780130012 0x258c16089608bf3 0x139c4b388c911ca 0x139e0098bf28583) (w 0x184e12886d50825 0x186633786730995 0x1b32162c0f10589 0x184459c4637866a)) (q (w 0x1f40c846539506 0x1a9e19d800a8cd7 0x25ea1a3c3470015 0x10542098385079e) (w 0x1b360478c868d5b 0xa22369c3850829 0x2a5c26f428983a6 0x1cbe00d89dc8dab))) (q (q (w 0x294a3cccb990335 0x1a3414647ad82aa 0x1a36047819c851b 0xe9a3ddc4fd0a79) (w 0x4f40c747d5829e 0x21c1f08420827b 0x3840988ae88fc3 0xfce1f9834c9007)) (q (w 0x68241fc3350e5d 0x10bc3f248498262 0x19c421b87ba8fcb 0x1eee00d866c8ce3) (w 0x2f2233ac67508e5 0x276c4704853959e 0x1a044708a5d0df2 0x2e2a42ac01b1272)))) (q (q (q (w 0x11c43044857805e 0x2d94204837a88e3 0x1a0450944098bc2 0x17b423885f08c13) (w 0x226e2d885e088e3 0x1022462c0e5109d 0x224529440988fa 0x167a0ccc1990b32)) (q (w 0x2692123c23f048e 0x16f62f085e30b7a 0x16f4321c4410c85 0xacc158865e8b7b) (w 0x247e2a285f09213 0x67a07dc0fb14a5 0x70c2cb496d8346 0xd024d2c5450abe))) (q (q (w 0x271c42049db80fa 0x28b65d1831e944b 0xc9619283291639 0x24ca520c6a71421) (w 0x14ec29e84b5085e 0xc743cd832294bb 0x1e1e35387868f37 0x172e07885cb0dd5)) (q (w 0x2912375c4fd0ca1 0x27c1334a45870a 0x14ec25a87f4813f 0x30cc5354a5d94ba) (w 0x10b43f84a6b9076 0x1b8230ac6150fc6 0x28ea370c5090806 0x13f42e947e3896a))))) (q (q (q (q (w 0x1a3e27e868e952f 0x10fc2c382750bc5 0x884134826295eb 0x80456b87fe960f) (w 0x39407587f88403 0xce43fe47f98912 0x19ae073866a95af 0x2c3613681e504c9)) (q (w 0x7660ec800f0585 0xb0e38d848f09b9 0x123e19583270b81 0x11b41f8807b00e9) (w 0x137426f8b2108b2 0xf3439f83a90d82 0x13fc2af8a8f0cda 0xb0c4d94075826a))) (q (q (w 0xe3203dc3cd13aa 0x25cc27341358866 0x297427f8a6a8587 0x11b619c88aa8867) (w 0x281a273c3391691 0x29ae2448a5d8672 0x229445b89cf1161 0x13f44aa4b1f9152)) (q (w 0x13f43f34b339322 0x1c2c4314b498fee 0x218e4f087788e17 0x141e28385050d35) (w 0x1b4a4d4c9a91641 0x18d2396c1e10e5a 0x2e7a2a6c5510a9a 0x4fc09a4b4d8772)))) (q (q (q (w 0x12c4259807b151e 0x1cfc1f884de826b 0x4fe27d855f151e 0x21ec49b80751055) (w 0x1d64a288fb1276 0x1a3a258c1590f59 0x31fc082468f98de 0x27944c447ad801e)) (q (w 0x19fe33f896490f7 0x52a4f2c3391545 0x26020a5c68b0d62 0xce4550451f8a3e) (w 0x2400987668d63 0x10a44f44b51801e 0x4c3a444298966 0x254a5bac00f0012))) (q (q (w 0x1a425cac98b09fa 0xf325ccc1470292 0x113c1c64135826a 0x113e1ea84e2871b) (w 0x8fc0ec41438286 0x273c4bd4b9f841e 0x245444bad925a 0x2dd25dac013001e)) (q (w 0x10b42a04b7592e2 0xe144be45418cd6 0x14b603e85410a5a 0x265a2a0c94f1769) (w 0x24d2335c8170982 0x30025dac8290a12 0x2efe29f853b09fa 0x63c21e806f0fa1)))))) (q (q (q (q (q (w 0x10f625b880c80df 0x25644ad840312ad 0x1fd428f89468807 0x251c63786508a3f) (w 0x2b043e34bc19292 0x39c3e3c7c91366 0x19342e4863497e7 0x2fca2e4c7c91372)) (q (w 0x193625b83cd09ee 0x3162296c4b70a59 0x135c6364bf38b62 0x255454b898c980b) (w 0xde45564a979322 0x574289833d063a 0x2b4c34c8936955b 0x111c4c64c1d9292))) (q (q (w 0x10b45da4c3f9322 0x262a5dac53b0a7e 0x251a4c5c8f50436 0x263a620c62d0c42) (w 0x2fd43ae4c3f987e 0x1fb63fa87ed0fe2 0x1f72557caaf0e29 0x23cc47588ef032a)) (q (w 0xbce17988e29893 0x275453085c90a71 0x31663658a7a8b93 0x20242ff84fd0b91) (w 0x205c40a88111026 0x1fc42d28c2c8b93 0x2f7a3f8c7f70fde 0x20564c689851902)))) (q (q (q (w 0x25fc4bd85ff0c9d 0xb1a327c97d1306 0x20e441a82c78a8a 0x2d8e0988b630266) (w 0x27743a58bb517d9 0x20c64188b50976b 0x27a460085091865 0x10dc41b4b51879a)) (q (w 0x12dc47047d38fa6 0x279c4c84bdf9002 0x14243e947f78fee 0x1f4e3fb83cd13d2) (w 0x20c4f3c1650339 0x2216087888497db 0x2002600c5ff0bed 0xcd42234c2d9892))) (q (q (w 0x1c7c3bf8a951522 0x11a42e98a889867 0x312608580e10e3e 0x102a62dc0970341) (w 0x4040b6424b8496 0x102e15d87f882db 0x28aa185c3350615 0x12245f747f9866a)) (q (w 0x14ae29586d29457 0x1152167c2b1059d 0x14a40a144558a4e 0x14a60d287d48287) (w 0x19c21b5c36b0dfd 0xce41a846718a3a 0x1b4e6218b6086a3 0x30e20c5c1d30315))))) (q (q (q (q (w 0x32c63d46ff82be 0x1b5619a86d48fab 0xc3a2e5c3450b95 0x19e44e6430f866a) (w 0x1c3e33e870e939b 0x662356c5250d59 0x7542de4199834e 0x1a5e19a86968b7b)) (q (w 0x2ab228ec51d0ba5 0xcd458c45d3865a 0xb161a282c4955b 0x1baa069c33501a5) (w 0x149c24643458ce6 0x14962928a76891b 0x16f2204cc430811 0xd0c396452784e6))) (q (q (w 0x1dfc5458a908687 0x24ca2dec71f0ece 0x10bc209451f8a3e 0x1cb602a87208dd7) (w 0x6f253bca971285 0x1d72545c10f0216 0x2a5e497892b007a 0x20564c7881512f9)) (q (w 0x274a3f6c4370fd9 0x1ef4233847906ea 0x245c51388fa93a7 0x6fc191491786ae) (w 0x29fc016872d1516 0x59c140819d0336 0x294c5ff871e9633 0x58c0988b0b0b7e)))) (q (q (q (w 0x2c8e09d8b2296c3 0x14641b784050509 0x75c331865f0902 0x146631986608903) (w 0xb6a319c5770e1d 0x12443d44bef83b6 0x1cb2248c9251296 0x15742f54bff801a)) (q (w 0x1d044dc8b870c6a 0x157622984dd151a 0xc622f2c5750bc9 0xb2c18d463584fe) (w 0x285e50b88e09873 0x318647185011045 0xab61568c4705b5 0x3152623cc5913a9))) (q (q (w 0x1bda223c9df088e 0x4c41a384b100de 0x13cc045406f82b2 0x29ec1c28950868f) (w 0x12e44074c59893e 0x16941fa4c639282 0x25144a18941127e 0x14721facc6f1292)) (q (w 0x17fc4bf4c6d89fa 0x2fd464081251306 0x17fc632412597f2 0x27344dc863b18aa) (w 0x1d7e3af84370e9e 0x4960928b491666 0x23ac3ee863311c9 0x2552599c33511de))))))) (q (q (q (q (q (q (w 0x27a43d284fd0fda 0x1fb64ee83cd0fee 0x1fde47084b511c9 0x29a2470c3351666) (w 0x111c6324a698006 0x17fc558444793be 0x2a9c45d88ab103e 0x111c61f49df916e)) (q (w 0x23943428822888f 0x12d44a44c5591ea 0x2724472496b92d6 0x17fc2be49c991e6) (w 0x22dc45985770b4a 0x22d445c88bb1162 0x31ee12c84208afb 0x15dc26084370e25))) (q (q (w 0x200447287dd0bfe 0x17da63ec8f111d6 0x217443088590016 0x31ac25a85c08bef) (w 0x1fdc4794c8395da 0x32162848c8a8fef 0x217c28184b50bed 0x8840ec450390c2)) (q (w 0x15dc28d87f08bef 0x23d463e88ee8a37 0x7945cb47f191e6 0x204c2bb8bbc972f) (w 0x26bc33589b70f4a 0x19ae22389dd0982 0x15f611883390af9 0x2e8c5a38163063e)))) (q (q (q (w 0x9e65a382790a52 0x58c13c857d0645 0x172213cc4e7168e 0x14a4516457d85d2) (w 0xba436849af82c6 0x1b46386874905fe 0x2a5a4dbc4f30799 0x16c40a8bd1124e)) (q (w 0x1c5c4ee87a50462 0xba417f4a2d8abe 0x9e613c8a10977b 0x223263ecbbd088d) (w 0x9e414a82db0216 0xba411242798406 0x277a112cad70672 0x2d1c11285290672))) (q (q (w 0xa0c3f6488d89ce 0x173430a8447177a 0x1bc5e5428395a6 0x275c5de86150506) (w 0x111c2e687d30fda 0x2f2c41e406f95a6 0x58c29483cd176a 0x2c403081a88507)) (q (w 0x14b438540618166 0x1cb45698c1d0b92 0x2b4c0288087152e 0x81e10381f28353) (w 0x1d145dd8aa11029 0x2ed2296c55f0e2e 0x28b429681590a92 0x18410382db04fe))))) (q (q (q (q (w 0x4543d284270352 0xa0c4ee85cd079a 0x2a9c13c806f0da2 0xcca030cad3111a) (w 0xc740e781cd034a 0x29fc16d81f3044a 0xa545a3810b02be 0x45630a85cc80df)) (q (w 0xc7412082370a1a 0x1d143f681690646 0x73c09141a9801a 0xb6c0d281f3063a) (w 0xa54085815f14fe 0x7ce569857c8247 0x81c05981810161 0xf7c16d80a7176a))) (q (q (w 0x13c418e87a70192 0x13dc0f981690d7e 0x111c2e683cd084e 0x6a4091800d04f2) (w 0x184569829500de 0x2034600881280c3 0x111c1748811102e 0x694112406f945e)) (q (w 0x2e9c53f82b10666 0xa245a3888d02be 0x1bc03082dd0cd6 0xca418c406195a6) (w 0xbe4133827d05a6 0x58c04a822b16ba 0x6840ce81af00df 0x4945de809502c6)))) (q (q (q (w 0x193a053c06115a6 0x1d345b38ae30a36 0xf841f280df0ea2 0x5a059c1670e42) (w 0x2b4c0598bbd0ebe 0xf8430a40b3814e 0x1d241748721139a 0x59c0598c811022)) (q (w 0x204a053cad3014e 0x2ce17488170a66 0x18ec6378a7b18c9 0x2b8c4dc80b30c72) (w 0x1d343a78403158e 0x694279853b0e96 0x2b4c0d0819d01c2 0x4960a88b6081bf))) (q (q (w 0x68406f80e114ed 0x97206fcad3024a 0x8ac19182d3135e 0x31740c0c08f0342) (w 0x37c0b382810342 0x1a9c03080a7011e 0x42c37f82da814f 0x1d7c64040df852a)) (q (w 0x23c30a89cd17ea 0x57c16e81a115d2 0x2c05380df0216 0x29e0308ad30676) (w 0x2dbc59f8b590229 0x60c277846706e2 0x6bc3f6828114ca 0x29c569819d0342)))))) (q (q (q (q (q (w 0x2ef43af411580c2 0x2b4c04a86c70e92 0x7240e583328353 0x26dc140818114ca) (w 0x6740d08115034a 0x1840d480a715a6 0x4540b38124822b 0x1d7c5fa411595a6)) (q (w 0x23c30a8c3f139a 0x57c16e81a115d2 0x2b4c08a80df0216 0x202208ac061014e) (w 0x19ac17488170d32 0x1294409418195a6 0x203c3278815102e 0x9fc17487b50e2e))) (q (q (w 0x27742af83c507ca 0x8ac39083230cd6 0x2b4c0c08c7d15a6 0x6040b58c7c8353) (w 0x1d720d4cad30352 0x205c40688130bfe 0x19340e4c7a51022 0x8b41fa850313ba)) (q (w 0x2b4c0c08323042a 0x7cc0b4818083e7 0x29c08a81a9052a 0x312c619406180c2) (w 0xba44118529034a 0x20043f8800b190a 0xcd419d88f511e2 0x722030c06115a6)))) (q (q (q (w 0x2b4c33589dd05d2 0x29fa030c62700c2 0x18b403040a7834a 0x22d437088b680c3) (w 0xce43ec881f1176 0x66c2cc81158346 0x4520c0cb4702c6 0x6042738afd0246)) (q (w 0x4565a381010082 0x1d8c3b386c712d9 0x1c3454885ff190a 0x40406f8b110e3e) (w 0x48e08a86a70082 0x60606f8b110e91 0x10419d800b0202 0x18408a81230353))) (q (q (w 0x48e3168a5c822b 0x2c6a0e4c3391169 0x2c08080df1622 0x45425a81230676) (w 0x2bf208ac0610082 0x45450841f3834e 0x81e44781158c4e 0x238213cc08f0b05)) (q (w 0x2c08082790c5a 0x4541038a110676 0x199c1a2406180c2 0x9e4599411589fa) (w 0x1f1445442078202 0x21ac2d5849d02c6 0x57c092428381c2 0x229c14181a10e0e))))) (q (q (q (w 0xd9c04884f71456 0x10b45638a61114a 0x18ec2a387a50f5e 0x2d1c56b82e9044a) (w 0xce44588577116e 0xa0e38787d8844b 0x69c273816318ad 0x8941418b4703e6)) (q (w 0x48c19c88b10aee 0xcac3d641f38c4e 0x13fc28e4225863e 0xc8c16982668507) (w 0x58c1a2c0950633 0x2eaa1b3c22b1622 0x1b1c2168b4b175e 0x2ef438681950a8e))) (w 0x23c0d743f585fe 0x6840cd832d088f 0x42c252c15f063a 0xd9e1b383f5052a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(5,10603716638),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,95),(28,35063092006408789468790858),(30,9298248997517256466510),(32,12416393279),(34,932332543839166510),(48,41875712499087294454457318150903701598),(49,111611974123661),(54,100948516031621766676881415),(55,4868241349765906957923898216284299),(58,329429556983175502753003077510905947611167),(61,2596388618048186549767325765328922),(69,4612231017210527318078),(79,932341341542989959),(81,66195551528853929433546810),(83,6752224489640446550161),(89,114857251112357602039398457),(91,8486322025257252348046),(94,66195846802871445708161179),(95,9335174030106943537182),(102,133055739748507),(105,11437499272096421175318),(109,569517102945257209550647640198),(111,6899911046515867771027),(114,963870386016215063),(122,8633913992245169733770),(124,716156463526002742),(125,64684283546847403920375894),(126,932336942758183047),(130,1139513522210095258),(131,139104060407989),(138,38690238436157450376405080),(139,963870386017198219),(143,29319808829438024038457370),(144,102816753819818),(145,1116993324579495999),(146,329429556983252264406753929627449437200472),(147,29319698108434588064948238),(149,65288783458239153595138196),(150,76471531802160004332847150),(151,8412710713539151020189),(154,95791294274601008254448141409316267769123038463868934),(156,3449191),(158,67962582286403145329285514144895844358),(159,38689205319406831163392026),(160,70372703944730),(161,12765628834200420605963),(165,1338782645162543749576811622776838),(182,824246153117777944),(183,981886983952629915),(184,130307833077937),(188,10478165015062468829203),(191,8892357580805304344770),(192,4868241350068433632791428345151600),(197,9335169527061702738093),(202,299615645461932319828600889361),(204,529886397297758747085220487254),(212,594267742891346060899615899711),(216,80273610948643),(221,873790146729820294),(222,873792345753075846),(223,873796743799586950),(224,463042471359269038271310643263),(225,3416427),(226,14499591230488700059682),(227,873791246241448070),(228,131953073193023),(229,873797843311214726),(236,1026919682631098536),(238,3481963),(239,4908912632723541230892363903524878),(241,10846928735012546469894),(244,1026942225639629000),(247,13208386729563971436582),(248,936862535503962271),(249,22655951781143670890710759093793738423951187230783),(250,1035927981128999046),(256,136351656902713),(257,1035925232752582790),(259,326709291321961066486146117495018142498879),(265,139104597278893),(270,1085481323139809415),(274,626466575550026988730860126347),(281,837765199746654346),(282,1053944579064430763),(283,1053937981860438154),(284,1053944578930204810),(285,1053944579064422538),(291,129206173704365),(293,130302598029450),(297,3984978645767281827854),(316,788217356233130129),(317,1053941280395296874),(320,14698438810),(321,316947410253449497213042663446),(322,74962293209726508034818248),(324,136351858401432),(326,2028384577732141402395546015252498),(333,42041460303323290825872915304279146648),(334,287236849347363233480283865126),(335,1089971177462849682),(336,1089973376486105234),(338,1378133375638200343),(340,113643749955257344492765209),(342,57128534202868602909147270),(347,9335169527061703000269),(350,1139543212648267957),(352,599233709660911552356982128687),(353,1089970077414260850),(354,11437373169657520111647),(355,7505387898412236316570225952514151),(359,1139542662825058485),(362,102266259095598),(369,1058442130840871051),(377,981886983817895994),(380,96218677321870),(381,14429921343),(382,932356186829086879),(383,684627416971264024),(387,62567777932318713895370895),(388,284758551638698843234070356047),(389,172627285327898),(390,986403780672577695),(391,4722789853673566847002),(393,40213893525859272070707472436092682254),(396,56524034363538295227605134),(402,6973711533059362496566),(414,990912328639144093),(415,316950432973840416405763801162),(416,1288079525166702606),(417,255044061059643080644877475854),(418,463044889506105717253521727627),(419,623987672012947823318153281598),(424,175930450837551),(426,80273610948675),(434,16242262243),(435,2821357358466107606547605610569452348496420958),(437,8671005660219488985293),(444,1139531116543705242),(454,156546505898354161178027518096747805097990),(455,6937391252185562137352696987500616),(456,1139543212648366256),(458,4746626127258535737865814980944015),(459,136355885326525),(462,69521130771167260737863874),(463,1035945575865442438),(467,720663361889640587),(469,1094477526070542490),(473,1049465171377447046),(474,2454431560583041301546289728946210),(476,132506990485680),(477,139104060383445),(480,5030641767175432444328564204421298),(483,2028466290842674116885172300431366),(486,4722803383716721393726),(491,12175256455500821782538),(494,1058466322915647686),(499,981897982156300426),(500,1053955576194228362),(501,1053962173263995018),(502,102816552321087),(505,8590442552),(509,126941195970631135958482956),(513,874061839212789247239491633215),(516,8892326058356624605360),(517,711652309847171095),(520,120410617782426),(532,38689205319404632274444350),(537,58491062362196453627813100680184029271),(542,8486186877131357364311),(547,6457085592759994351759),(548,986406529451376787),(550,1349335297463611990350640413746811213680492578),(551,104576031423285595711160331),(554,12322906976431257542726),(557,3984978645767281827866),(559,626472924476876542457144828104),(563,1089988771796639890),(564,824246153117778006),(566,11677728831),(568,921139219441970303187357696050),(569,1048638),(573,136355885244596),(575,38689094629935189986885658),(576,5132063720829846696806976905978012),(577,1139547610761887925),(581,1859799),(582,12765628834750780792858),(583,1139514622124294240),(584,4422075359652815110169665919967246),(585,8634067138824709456076),(586,36225154660055353910728147742520238094),(588,986391685037965471),(593,13873055053439984148568),(594,626454183728298510609640767635),(595,1121528813870252208),(596,38689205292383034577305622),(598,2028466291749516060052333485178886),(600,7896048723000072126550),(606,175929981124633),(609,3383667),(611,2974043),(613,8053850166),(616,264948790558054204299589271594),(618,3547451),(619,129207784038539),(624,1139543212648317098),(627,783706608773414975),(633,138553096110173),(643,123314123386407213708361757),(648,66499000536422646266601518),(650,9335079443521531822237),(651,132506990485703),(652,626471411289951197278331666494),(654,316947410253454002462005059606),(655,6774938895400274232340153258221615),(656,1585329197751697487),(657,130303873360014),(658,34760233285634986286137366),(659,9187564032778806075537),(660,87421711687819),(661,12322888959833724805134),(663,32342381650910976496230442),(664,2040035),(672,981883686357368922),(675,299615645461932319830211756057),(676,114363102093451),(677,1859767),(678,1693423836756484184),(684,80273610948709),(686,174244678790001011511763133071718060056602),(687,228707009282110),(688,316941969976585272188461531210),(691,1860114746121437222),(694,38689205310399632647012378),(696,1040440927074992270),(700,70375052918840),(703,7302553858654636807934968194465862),(708,34760565381055563587575855),(709,103915594293390),(710,1117020816129196200),(711,35063091988392191936053318),(723,4464548966684787605566),(724,38689205292379186219532358),(725,103367622207080622914215958),(727,13429788193594314162220),(730,1139531663749259406),(731,6774904225824438227951665614864398),(734,41875712504016688118894924851695042648),(735,8043483057952845250653),(736,98967590600800),(737,233105055793214),(738,9298240006267967209642),(741,3209985700644520189978),(742,4464548966684519170110),(743,70729023428980979902242951),(744,14429929535),(745,9335142492817742848157),(754,1085497266528452713),(761,128457260727661745998151750),(762,136355885252787),(763,8412557569709665771688),(764,1035926881885814886),(772,6510329915),(774,232759326963731768409197854742),(777,232756908816962648371078971406),(779,1117027414004367540),(780,8658067510),(791,2454451367623817491130021256298518),(793,36574175471427285135589393),(794,846779545692618803),(795,576512433309761562),(801,8892357580805304238225),(809,16443154561),(812,316947410474810426097557692478),(822,237503102304318),(824,12987070839973862924305),(826,1024062),(827,284757342233196325944452268058),(831,16107184224),(833,932356185352691847),(834,38690238350587407786033181),(835,14499438098204019736582),(836,57128644842754463595454510),(837,14647012050793696149510),(838,788217906391629969),(839,343044839343931070491147884453728218693694),(840,14942159955973048975366),(841,15089733908562725388294),(842,1012667294590698783961849856034),(843,576512433309696026),(844,563003285842886718),(845,15052993570294320398402),(846,3514655),(847,1058466322848465038),(848,100067236364351),(850,3186967),(851,1294399),(853,3350807),(854,827014676888993628745944915982),(855,3547417),(856,7584071727),(857,794686),(858,3547421),(859,16710811702),(863,990912328639144083),(864,3547423),(865,14499591248083033849922),(866,3219829),(869,3514711),(870,1085463728873529489),(871,21475860527),(873,9150670557827942449320),(874,28413151371721600143802394),(875,3547439),(876,8043694749126906568850),(877,6899906541816393212043),(879,16617053857906804222975521130776256530),(881,29319808793404828972982298),(882,1589829498911146026),(885,100948885029553636389298190),(886,1139547611231781084),(887,3023183),(888,13208413754460270772294),(889,2842939),(890,29319845722928921511976982),(891,711649014735487006),(894,14647165200672710262850),(897,3547457),(898,3252597),(900,3285353),(901,9298140884736309698590),(902,1035908187906162790),(904,84025989410114156860948486),(905,36574286156395327020269648),(906,9335151511563211866284),(907,3416435),(909,3514715),(911,1089951383434608754),(912,599229175598864247485581377675),(915,3481935),(916,3514703),(917,22482518072),(918,599229175598796675348692066443),(919,27717009470),(921,100949254004974105169363023),(923,13873000952519625441368),(925,16980418780),(926,1121528814205984976),(927,3416411),(930,16242229475),(932,1080944184179867760),(937,1026940026280878283),(938,1053944579265749130),(940,109413622153383),(947,702641815480746012),(948,1058466322915647630),(949,13318846477486608433158),(950,7139947987026763104421738896293942),(951,2170465435547780508135207559380998),(953,436900847076180030),(959,1116972981198831736),(960,309521584070549423609587408922),(961,1022417731398590602),(962,316941969902780279295553617942),(963,10604224606),(964,1053922586415644778),(965,1657391190909968464),(966,2842959),(967,5111781311226121239412233716981960),(968,1026919683100868776),(971,4722888963654916128830),(972,7158183480144327598234),(973,9298001285247925452954),(975,13761568335255637671942),(977,8633918497494601515146),(980,284757342233196325944452268046),(981,4464548966684787458073),(982,626466575550026989830371754123),(984,8634058125577939419334),(985,9298244509318241714379),(987,846779546229530781),(988,1053937981860438159),(989,28992077886),(990,8634062630277010899082),(992,810743601982406719),(993,981886983818403975),(995,4462672369229669101747392211050518),(996,230906032537662),(997,3039567),(998,1508769654561849426),(999,100949106390483070995275783),(1002,69520023853914703256576147),(1003,227808473316528056540720521230),(1008,986402681496150155),(1009,316950433453550340663367401559),(1010,7895855035226115416143),(1013,124825391327876395779637327),(1017,8929151952371149840465),(1019,1117010367815032890),(1020,1360145915297783822),(1021,2941275),(1025,932341340803653655),(1038,23019388984),(1043,69521130771167260804972683),(1048,810742502202245148),(1054,1135026963334570077),(1055,27717009467),(1056,4746653365566915466453483746058440),(1057,16913465473),(1060,87421241901083),(1061,316947410622438425180156444710),(1065,576514084926111800),(1066,14362820694),(1067,1049465169229701263),(1073,13466420430076284846086),(1075,4746653365566915466453483746033858),(1077,6752292044734167334958),(1079,596756620066319953411897024646),(1080,1139544862318362829),(1081,8486479672687237652682),(1082,7158129430352400441490),(1083,37783396492986990253768733),(1084,9335169526511208620205),(1085,9150639005139001606187),(1086,2974039),(1088,284758853980834210783664201807),(1090,824246703410520199),(1091,990912328102273183),(1092,824246703410495623),(1095,102266259374174),(1096,9297942706013082640430),(1098,626472924218563573681246240962),(1100,120960976576587),(1101,1139543212648169648),(1122,7896026205551489368087),(1139,76473265980763713637466300),(1147,3039579),(1155,76472970792326687394119834),(1156,139104060121269),(1158,1062978719844114637),(1163,12618662935181008764995),(1167,13651108587333000773682),(1171,38689795628729638756933694),(1205,1135024762164027481),(1212,12322848430735546228806),(1221,9298212957725321977899),(1228,196819561537603),(1229,196819561537571),(1230,1026942225639678146),(1231,113813010628689),(1232,113813011112078),(1233,3383655),(1234,316947410622438425180424880170),(1235,1585329197751664719),(1236,4722776344522677002254),(1237,38690238436157450376413272),(1238,34759975017706604842237978),(1240,1058466873409495179),(1241,4722789855321559089174),(1242,38689094625415645897154582),(1243,623987672012961320921486524478),(1244,3449209),(1245,129207784136843),(1246,837768498281513018),(1247,76473192009122789901680778),(1248,1089975025887764626),(1249,8929066404873044705419),(1250,12215238719),(1251,9335137988668561154249),(1252,5030498134089692000425594384236600),(1253,8929215044004330766538),(1254,36574286124868479958515768),(1255,103367400792108542938767439),(1256,73148646126798443791212718),(1257,599233709255209296722970951818),(1258,235304079048766),(1260,4722789855321559056398),(1261,10551947481162623344671),(1262,227057741840446),(1264,14351864145614343323654),(1265,13688060629973029552153),(1266,6510329903),(1267,986376289995833483),(1268,4722803383716452892734),(1269,36574175471422335722242073),(1270,599233709292125307270466224332),(1271,990912328639144095),(1272,13577380161131920351249),(1273,9187505488733838868674),(1274,3481959),(1275,34760011924705551143452694),(1276,27808651550416138681237526),(1277,9187505488733100589209),(1278,1139544862318485724),(1279,15839617219),(1280,87421443252359),(1281,68916778559838786648817806),(1282,1139547609687875765),(1283,1117010367009726510),(1284,8929070911221921120426),(1285,38689906390261073732845630),(1286,101713416273982),(1287,29319808829433625991946266),(1288,8590704702),(1289,8590704699),(1290,1058448728514674830),(1291,9150548933144977547322),(1292,9150675031733708955702),(1293,114363101986887),(1294,783709904019308590),(1295,8080642281020750913695),(1296,12483739711),(1297,8412701700842472407194),(1298,344405803064016111182632503848714100113611),(1299,12618090910408166268998),(1300,932332544577454225),(1303,12483674175),(1304,921139219441970303187357958226),(1305,9150548930945954291766),(1306,569517707961641409315949715604),(1307,968374535870169230),(1308,936862535503929483),(1309,316950433453550340663367401560),(1310,623994626140594960057253593254),(1311,1288077325875011598),(1312,10604249182),(1313,139104596893867),(1314,108202661326189092844003375),(1315,1139543212648366288),(1316,23018848312),(1317,824254950485901447),(1318,133053121708095),(1319,5903674260600472125494),(1320,932341340871843994),(1321,963850593868234838),(1322,55011991501149145550733358),(1323,55011991514685236757053486),(1324,1094477525197996179),(1325,76473450479740094625972418),(1327,38689205319406831364694045),(1328,3514721),(1329,932353985255563403),(1330,58639839069350577686372486),(1331,9335079443522806939842),(1332,1338782651207984607975840436797446),(1333,1116988371072901183),(1334,10604257310),(1335,10201604120),(1336,3449143),(1337,1040445326933483655),(1338,990912328840200339),(1340,3383643),(1341,12618090910408166268950),(1342,9150670557827942441133),(1343,824246703410593939),(1344,12483305530),(1345,2064513),(1346,14630789210),(1347,707150362641645626),(1348,981864992377716826),(1349,7158160953350030549130),(1350,34760011924706101771681818),(1351,4722803383716721328190),(1352,1134987379708313724),(1353,80273610948704),(1354,837749804301860922),(1356,76472970792326687528386754),(1357,19441987887311658655405553198144315410),(1358,264950301641537240492568870991),(1359,2974031),(1361,6510329918),(1362,76473745654662473696542925),(1363,95663820357678),(1364,4746648414411405742712282722926786),(1365,716150962276384814),(1366,4746593926611233867846538387791935),(1367,9335151511563211866289),(1368,4612208489316382924829),(1369,1630397080600928354),(1370,14765744323),(1371,104575551798932480008347677),(1372,7895990143215137570841),(1373,57128644878783260614418486),(1374,6715340009785081954320),(1375,11843088949288445984790),(1376,3449175),(1377,2810143),(1378,846779546028163211),(1379,3383639),(1380,3088727),(1381,6715331001493094449206),(1382,74959009283906837427200087),(1383,176480206962750),(1384,819735405792378934),(1385,136353804386393),(1386,2810191),(1387,95667712679960),(1388,1058448728716075162),(1389,1441254147554803766),(1390,1117010367546597430),(1391,2892119),(1392,3579091738698310991901),(1393,3416445),(1394,238052858339353),(1395,1058448728715903115),(1396,932341340804694166),(1397,932341891634380959),(1398,963869287847886934),(1399,14315123807345938333762),(1400,27918336062),(1401,824254950485975182),(1402,1121528812259319953),(1403,990912325216264334),(1404,788217906391629963),(1405,986376289995923603),(1407,450658839430619424624453533712),(1408,5866744739803985289270),(1409,28723642430),(1410,986391133402873998),(1411,842269349196734606),(1412,193520556769360),(1413,842260551895662682),(1414,824254950418817166),(1415,788217356300238987),(1416,842269348257251467),(1417,96768768532615),(1418,5030641769895663112414069523923122),(1419,102816485294234),(1420,73148092724462486730047647),(1421,824239005419749462),(1422,819754099772031030),(1423,6937183316949163745137512682283054),(1424,10551947471814895312910),(1425,38689205305894383349358621),(1426,87421509361679),(1427,12987084341976316436560),(1428,3383631),(1429,2892111),(1430,26599578134329822517215302),(1431,70730204160225930347012234),(1432,34760454700612563551961138),(1434,2744607),(1435,8080547694432385982598),(1436,2031745),(1437,14362353750),(1438,1139513521471725722),(1439,1035945575462789254),(1440,8707921672962785788108),(1441,1058449279075868826),(1442,1040432130981970062),(1443,11678236735),(1444,9298140877039728304144),(1445,927821796849270862),(1446,72846488436349784127045776),(1447,932356186829086859),(1448,5111677298569826727285816853987390),(1449,1053905541636317280),(1450,8486322025257252274310),(1451,120960977551507),(1452,936862535235526815),(1453,70730204160228680669446282),(1454,842269899086880907),(1455,932347939015483531),(1457,276899939471884560332918084593455772982487469420437531),(1458,132505715417264),(1459,3481969),(1460,1053925882802675799),(1461,1121528814205984944),(1462,37783396492990289057087513),(1464,833263249520951440),(1465,38689205292378636128141329),(1466,1080962878159519856),(1467,3383659),(1468,6899902026121131114550),(1469,71032730812578761746538634),(1470,1085486820698218641),(1471,1094478076094660755),(1472,15502876726),(1473,819708464468508697),(1474,1121528814205788361),(1475,3449203),(1476,896316391606640786),(1477,1049465169229701254),(1478,103366643761299),(1479,1085497266528559277),(1480,1630433364417462314),(1481,1089954680358510679),(1482,9298212975316300472413),(1483,824255500577480843),(1484,122407096840672632358789126),(1485,76171219020309195453202601),(1486,8590704671),(1487,1049464069583937707),(1488,38690238350585758518755354),(1489,1135011021960126620),(1490,6899906535768877908119),(1491,846779546565034131),(1492,873796744135131270),(1493,7158124910807975280774),(1494,6937163509908092047330395982331991),(1495,113812541137055),(1496,102816753819802),(1497,968361891486351495),(1499,1612398074918617126),(1500,68916852324294334302339214),(1503,7140032164530180769848697385869400),(1504,940910601334199779887437021270),(1505,986404327542382734),(1506,1139531115805270173),(1507,113643749955256794804297784),(1508,175928370511928),(1510,1089992620221554834),(1511,7651115062),(1512,8486466158039661658246),(1513,284755528844466903999616098330),(1514,13355960682703672369194),(1515,119859049332826),(1516,1860046026913169450),(1517,1035947225669755014),(1518,720663362090942603),(1519,7896044216647773003834),(1520,936862533691826311),(1521,1121528814205796553),(1522,129207784546474),(1523,128104850071694),(1524,986391685037899935),(1525,71333560152741101678542877),(1526,986376289995858059),(1527,828762948696719399),(1528,100616991817774),(1529,76473450479738993033724076),(1530,9298248963432396005392),(1531,788217906391621767),(1532,36574286124867380446748728),(1533,8412526042313250930856),(1534,343044837964751978963703097362079220752410),(1535,73148092724462484783751307),(1537,7158183480145401471146),(1538,8671005666816961405067),(1539,6715263404610951700495),(1540,9335169527061367193780),(1541,842260551761551502),(1542,264948488215860274008162517009),(1543,7158151948349799022735),(1544,73146911988722732079726738),(1545,986399381686542483),(1546,71032804599555056316268682),(1547,716157561896435770),(1548,101716571013289),(1549,19109822912278910582534009236425588762),(1551,1139547611231781052),(1552,6862977020473640075402),(1553,788217356300238983),(1554,842269349196808334),(1555,824239005419749478),(1556,1053944579802652841),(1557,41208988833452060747970124850833907726),(1558,41210936217145907191265543005888004152),(1559,8634058125027780444298),(1560,819754099772031039),(1562,1139547610761617589),(1563,6899884020519520125071),(1564,846779546699489450),(1565,255044967790932805512935759894),(1566,117659958689855),(1568,12281905238),(1569,16175112368),(1570,9298194954321929101383),(1571,316947410142769032770785624086),(1572,2698686925655476139072497931185599926120448088),(1574,38884584370724171464149310769110007942),(1575,69521130766643865874161798),(1576,7158129430351393734795),(1577,279805582297415733729370300438),(1578,623978000606404402238418567226),(1579,824246703410593945),(1580,6937153602757642903437406078885910),(1581,932332544376094859),(1582,58639654547857848767987850),(1583,542280306608377477140784988298),(1584,8043618171438351753274),(1585,8634040080387332194393),(1587,4624869764775942602002249773301894),(1588,6789226075725204021383),(1589,1116991675178483832),(1590,316950433232108343686622535702),(1591,9298249001915302977622),(1592,13355924648408021327914),(1593,255044967790932804962105868305),(1594,62871780364736984255660168),(1595,6789226075725204103318),(1596,72846488553454369823391887),(1597,7674777890848593273003),(1599,8412557571359201657000),(1600,9298249016208954138736),(1601,9150548929847785488473),(1603,1085463728873414798),(1606,1094478076094898346)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1908857 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e43868633002d 0x10408080df1622 0x5e19d800b06ce 0x40406f8b1114a5) (w 0x18b425a8ad30082 0xcec005801706cf 0xbca00bc06103e6 0x8e45748769029a)) (q (w 0x9a402d81bd1516 0x27ac0ed826504ce 0x237c5ac81f106fa 0x151c0478427085a) (w 0x20041748c2d1392 0xcd4475857711ba 0x28bc103833b0016 0x7ce00b833b0016))) (q (q (w 0x7cc19a862d0fed 0x9b412e4017802e 0x89419682d3035e 0x2545328323033a) (w 0x1d24008822b02c6 0x12920f9c9710216 0x7cc5888749052a 0xcec45a800b0352)) (q (w 0xcd400b88ef0672 0x89c3d6401780c2 0x5c5084061844a 0x14c59e81ae802f) (w 0x6a60d0819b0106 0x217c4278c4710a1 0xc7414a81bc83e7 0x42407d4207863e)))) (q (q (q (w 0x1d603a884e81f7 0x4260af81510ecd 0x2152112c2e910a5 0xfd625a826d8c5a) (w 0xd3400982dd18ed 0x81c07d81050656 0x23f4403893d052a 0xa5419140fb94a6)) (q (w 0x6f419144a5845a 0x1a9407b4503837e 0x2c844d98aef003a 0x24ec415884f027e) (w 0x3de4ea869d126e 0x14aa286c32d040d 0x10d4040451b9656 0x1a2c34d86a30852))) (q (q (w 0x20600e80ed0d26 0x5c45c86b1131d 0x10d631389928853 0x3840808ad30506) (w 0x21843168b11128e 0x10a400b8aa30676 0x14ce62989328a5b 0x2184588852900dd)) (q (w 0x2c1c635406f8676 0x19c43fa808505f2 0x2cf44cb457d8456 0x1bc4ee874b0afa) (w 0x263c296883b0db6 0x1be214822b002e 0x4041f08ad30a65 0x2c444a3872101c2))))) (q (q (q (q (w 0x3419d88610c5a 0x28441158323052e 0x263c4c0806f12b2 0x30aa037c429002e) (w 0x2b4c4998069011e 0x251c0208ae90342 0x218431680df0216 0x1dfc50882978676)) (q (w 0x10a400b898100de 0x1bc50988f280df 0x25451b406f802e 0x14b60858ae88853) (w 0x4d2299c60911e5 0x225c4a389b301de 0x13fc31689751236 0x218441d89590676))) (q (q (w 0x263c0b1815902d6 0x1bc0238131002e 0x251a09ac0170a66 0xcec27f862d00f6) (w 0x5a4430883b12b2 0x1dfc098815f02aa 0x1be0378017026a 0x5e03780170a65)) (q (w 0x1be0af81630efd 0x229c40383390979 0x1c0c563837d093e 0x10fc3ab874b0846) (w 0x40456981af0a76 0x25c0ce81a101c2 0x14ec56f8b1e80f7 0x1f9209aca07114e)))) (q (q (q (w 0x2b4c49081010332 0xce42d383cd096a 0x1ee006807b026a 0x2be43668101035d) (w 0x286a09ac22b1622 0x109c4148a27012e 0x27542e686590d96 0x20ac41c8339096a)) (q (w 0x66627f881f1066 0x12f40d081011011 0x69c0d44533812e 0x10bc07087e70336) (w 0x1b2c299892318b2 0x12d44ea85cd0df2 0x24dc4ab833913ba 0x1ec41e81991152))) (q (q (w 0x18d203dc1350c4e 0x151428e85250d12 0x22c445b88b3114e 0x204c5138806826b) (w 0xd4421182e906fa 0x17343818ac1084e 0x4d419c866d0f92 0x16c0d180e115a6)) (q (w 0x25c5e88bdd0342 0xe141e78b72826b 0x22cc45388a50fb2 0x6a619c88b1140e) (w 0x185c02684850309 0x198418f831d055e 0xf345df84f7065a 0x315a026c9dd0e96)))))) (q (q (q (q (q (w 0x16c18c42af8346 0x2f4409a83198342 0x5c313807b012e 0x1360d4804c826b) (w 0x13411583451621 0xabc5698529026a 0x13600b862700f6 0x135c19182d70341)) (q (w 0x189c3a2804d0462 0xce45678350809b 0x1b6c1358540826b 0x8ac04a8b5d05f2) (w 0x6a409a88a88353 0xabc026880905d2 0x1ec2026c01700f6 0x289c1be8c05056e))) (q (q (w 0x1b2c21384f70e16 0x21344ea85cd079a 0x213c42f84b50cb2 0x134005885910a2) (w 0x18b400b86270e8a 0x6dc0dc85f0809b 0x3b41c1869b0d26 0x114c53d8a2701de)) (q (w 0x4d610a8b9080f7 0x6a64ee87b51781 0x1320dcc96b09fa 0x16c51c404d973a) (w 0x2160428c86868b 0xab21a3c34712b5 0x114c2b042ad9762 0xce445b88a70d12)))) (q (q (q (w 0xccc2d8859b078a 0x1a245b688ba8667 0x2b5c19c82e9116e 0xab4199850d055e) (w 0x81c1918241046e 0xa54085862d0246 0x5c5a384e7002a 0x12d40d443338e8a)) (q (w 0x1b7a0d4c4f3079a 0x282c2f883a30c06 0x1514229849b016a 0x25244ca89831522) (w 0x153427c84fb172a 0xf342e68699122e 0x2e1c4dc89d50d96 0x12d40dc43518f92))) (q (q (w 0x114c48f41b986a2 0x1341998a1086a3 0x10406f85bc8667 0x6840478485835e) (w 0x13cc0058c490336 0x10bc35644d78676 0x2fe4637803d17ea 0x2b8c034808f0166)) (q (w 0x1d340d08ae91652 0x2c29d8c490e96 0x1a4093403d8676 0x6845a48935188a) (w 0x2a4408580a70a5a 0xabc01e84fd1292 0xd9c19d800b09ae 0x2d2a01ec33b0016))))) (q (q (q (q (w 0x1c3438f8a53139e 0x23c0d7804101be 0x684574819b158e 0x2ce29d8c490e96) (w 0x29fc0d08041088d 0x2cc2df810b01be 0x22042d1865e8167 0x23e418e85f50e1a)) (q (w 0x23f45d789111232 0x1434196836d002a 0xf419d800b0166 0x1a9a00ac333009a) (w 0xccc00a803d86ce 0xd840df40158c5a 0x129411683230b42 0x1ec416e80da8167))) (q (q (w 0x20a41a6826f03ca 0x19644188703084e 0x20cc082866d0b9a 0xadc14a882b1072) (w 0xf3427b85bf09fe 0xaec18181b910f2 0x1d1400b80b3002a 0x146206dc333009a)) (q (w 0xcb41b6831d0bea 0x540dc80db0a1a 0xc0c02687450166 0x3ea06dc3330576) (w 0x36c25a84c1159e 0x5418182bb0372 0x1343a283330166 0x1f9a00ac6270c5a)))) (q (q (q (w 0xe14034808f024e 0x42c49b89230342 0x22a431683670a5a 0x284419d83390016) (w 0x540268a8912a2 0x20045728738802b 0x114c0708101093a 0x25442a87f70342)) (q (w 0x23c419d800b0852 0x2132026c335145e 0x216206dc9cf00f6 0x284207dc92b13b6) (w 0x12b2026c015009a 0x1274449838b0746 0x29ec4bf8a7b093e 0x224c04083408667))) (q (q (w 0x1b2c34e807b11e2 0x13e43e48b8713aa 0x21b21b3c3cd09f6 0xc3e0da81b7061e) (w 0x1321b6c015111d 0x128c523404d8c4e 0x26e427b842713fa 0x128e3e483cd0b9a)) (q (w 0x2a6a26bc26f172d 0x289c2f88a0b0746 0x2e1c4ea86cb08a6 0x12f407944fb8f92) (w 0x8c1d18aef0d4a 0x245c2a68a7b144e 0x7ce4da81f28a33 0x2eb406d81431099))))))) (q (q (q (q (q (q (w 0x24c2299c453139e 0x14ce299885f13b6 0x1a4513834110bd 0x15f63d88bd106fa) (w 0x5b207dc53301f5 0x9040c54225844a 0x4520c5cbf309c2 0xcd447888f50bfe)) (q (w 0x237c0348312822b 0x2c296810b0342 0xc4e19a8a950676 0x2d427dc54509f5) (w 0x23ac54a88f111da 0xddc20082848a67 0xa163d8841f06de 0x215425a83131421))) (q (q (w 0xc4e00a804d06da 0x68446f80690f51 0x2c1e2852d0216 0x23c42d8833b0b36) (w 0xcd408a88eb152a 0xc4c50884b50e8a 0x54026836d10aa 0x31e4132404d802e)) (q (w 0xf9c189c26f03ca 0xaf439d82b70026 0x1321b6c5b10b36 0x87c185404d8c5a) (w 0x136313804c87cf 0x97a2c1ca1311c5 0x160a2ccc26f03ca 0x1c8200ac015009a)))) (q (q (q (w 0x2fa4103805b001a 0x2b14103404d8502 0xf7c0528bc28b4f 0x2cc1f287208b7b) (w 0x278c2f545bf894a 0xcf4157844b15ae 0x2ac44d5881f09ee 0x22ec45885450bfe)) (q (w 0x2c19c88b71166 0x15418c433d8676 0x317218cc00d0e42 0xff43c74197832e) (w 0x13c41f4836f06ee 0x2c6418c819715d2 0x60c24243778502 0x65c0d0808f06ee))) (q (q (w 0x2c64026833d0632 0xa0400b833b0016 0x139a19eca11002a 0x13bc27885110b7a) (w 0x2ac427b881f1362 0x22dc45d85ff1356 0x16fc5088339168e 0x18b400a8745067a)) (q (w 0x48e0918a10867b 0xf45084377867a 0x226a01ec33d06ee 0x2c1405280ad0156) (w 0x8c45458b1907be 0x16c4270862d0b36 0xec357811c814b 0xba413a80b10e72))))) (q (q (q (q (w 0x2b5c0d7849f084e 0x38408083851876 0xf8402781a1114a 0x229c00687210e5a) (w 0xee5a38b190672 0x2ae4df829509cd 0x22bc03085d30075 0x22c4055862d0672)) (q (w 0x1d145a380a50672 0x5401e8a110502 0x140a01dc123002e 0x23c0d7804101be) (w 0xc6458c81970342 0x2844140833b0016 0xa042d3862d065a 0xee00a803d0076))) (q (q (w 0x278c400403d911e 0x208c22582af0bd6 0x28ec27b850909de 0x23b400585ff0a8a) (w 0xcec47588f111ea 0x1f72052ca11066a 0x21541c285a9085e 0x2a5431688df014e)) (q (w 0x208c1e283e507be 0x28ec27b850909e2 0x23ac47888f50016 0x29450883350676) (w 0xec1fa80150076 0x29e5728756814b 0x2ae5878ae907d1 0x29e05388010202)))) (q (q (q (w 0xee454582590341 0x29c2d884e107ca 0x13d448384f70a76 0x12d414084ef0822) (w 0x16c13340a791d2 0x32416c8a9500aa 0x2b627882b70156 0x21bc3a587eb11bd)) (q (w 0x23ac27b84e50a76 0xaf423d41238896 0x29c09180ad13fa 0x12d43a283350d4e) (w 0xf4052862d10aa 0x29e01d8015002e 0x2b65b1832f0309 0x30c0c7806304f6))) (q (q (w 0x1e2403480930b32 0x24b41f084230472 0xe1416388ed10b6 0x48e1be84f109de) (w 0x119c4f0846b15dd 0x1c620c2c00d008e 0x108c1c78069027a 0x3b40c283e9081a)) (q (w 0xd5c44588eb10b2 0x127424d802306fa 0x2b4009413d8896 0x30c2cc818f00c6) (w 0x1c7c11c80690126 0x217c49883e10846 0x4f41c2812311e2 0x3841be83a30156)))))) (q (q (q (q (q (w 0x1cec225849d0936 0x153427784f1056e 0x70c27b842707ee 0x1e9434e86cb170e) (w 0x157c25183cd13d2 0x29c4ee89d50f92 0x18b442a84b510f2 0x5400b803d014a)) (q (w 0x38463940158076 0x189c00a403b8fba 0xf60bf841e802b 0xf3425a862d00e9) (w 0x5645a3883d154e 0x139c34c406382c6 0x26da03aca891522 0x1d40af8155168e))) (q (q (w 0x12c419c81a880eb 0x18b403a84b5140e 0x223c00a8063002a 0x2f443538b5080c7) (w 0x58c0ac80850c5a 0x5402c805100ae 0x294a031c01700c6 0x1a9a03aca8917fa)) (q (w 0x1d6098807502be 0x6e44ab8a87068d 0x296316830300ea 0x18e00a82bb00c6) (w 0x58c316878712d5 0xaec0528063002a 0x4544714063802a 0x18c052ca11066a)))) (q (q (q (w 0x22a031c06307ea 0x1c7c54885090676 0x5a40b587670dee 0x20d2045c15d02ce) (w 0x1a5c10d898b0d0a 0x109c2a440a798aa 0xb5404289e916a2 0x5940ad86a7014e)) (q (w 0x1a9a053c13100ae 0x2844051c3350146 0xfd404580a7015b 0x5400b80630116) (w 0x294c2298ba080c7 0x22e544871f1522 0x4c40458155136d 0x24da045c7451376))) (q (q (w 0x22c4b584b50d1e 0x18c4dd862d00ea 0x1f8a03ac0150e8a 0x1c7c5488a530a12) (w 0x5740b487670c5a 0x1d1400a89bb00ea 0xfd4052807580c6 0x26ec056408b80ea)) (q (w 0x18c03a808b0e8a 0x1ec40c4063802a 0x245c41c882b1066 0x165a03ac4f909fe) (w 0x1dbc03e871d07ae 0x3bc07680810d16 0x15144d9818f0a0a 0x254c428882d126e))))) (q (q (q (q (w 0x23fc43f895112ae 0x2754365869d00ea 0x157c0e187c9170e 0x1d61e689e907ee) (w 0x15e417382e50c5a 0x1a9c4ee87a50a9a 0x4c4023816302b2 0x13e40a1807a8117)) (q (w 0x4fc365871b170e 0x1f241e684530dee 0x294c09286a713aa 0x1c7c2ac83550e1a) (w 0x22c3c48a890c5a 0x6f203dc0150262 0x13844dd859b06c2 0x5400b807b0b62))) (q (q (w 0x20d203dc0630e8a 0x20e4415883309f6 0x22e1fb84f909fe 0xdf41c287b11245) (w 0x255c4a989371096 0x76c000808b12a2 0xb9431682db00ea 0xadc2bc82dd05ce)) (q (w 0x1e9427b84270a9a 0xaec4ee83cd13d2 0x635380b50606 0x138418a84811811) (w 0x55400087450b62 0x1ec06580c502be 0x18c00a8131002e 0x1c6c05d84dc8003)))) (q (q (q (w 0x275407b84ff1366 0x24dc47d882b109e 0x56403ac6a70c5a 0x4c415d8b1b02c6) (w 0x12ec26084b5002a 0x1d203dc001097e 0xaec03d815f02aa 0x130425a80150262)) (q (w 0x600084bf0976 0x6fc0dd82dd05b5 0x38427b8ab50af2 0x1a9c25a89b3079a) (w 0x5a40b586f71636 0x54098800102ce 0x2d3c4d18bb68003 0x14ec55681db0e96))) (q (q (w 0xbcc04282670a8a 0x28bc47588f111da 0x15c0288059066a 0x2140f8843280eb) (w 0x5c42a85830332 0x40b9805700b2 0x1d2c213862d002a 0x1d44ee83cd13d2)) (q (w 0x400b801502e6 0x126c1be828480eb 0x114c5a586cb084e 0xcd432c89d513d2) (w 0x2a5438f870d1636 0x5403a814f1512 0x24aa03ac001002e 0x2eb406d84e3079e)))))))) (q (q (q (q (q (q (q (w 0x3ec1b3407b88a6 0x1ec4bf885f11e2 0xccc27c891717a2 0x1b6409888550b06) (w 0x540ba8051008e 0x275438d86cb0d3a 0x27a41fb87c9170e 0x27743d2854d079a)) (q (w 0x18b400080750d4e 0x208a03ac00107ea 0xcd447888e317a6 0x13e428c8838810b) (w 0xfdc42a858309fe 0x27a437c87a50d96 0x2144ee89d5079a 0x534316818710aa))) (q (q (w 0xfd405a81310576 0x216000801500ea 0x15f2045c001111d 0xa1459f836f07d6) (w 0x2eb4227807a814b 0x1dc040407b88a6 0x1ec42f89310682 0x245c29981f3014a)) (q (w 0x1b2c34e830f09f2 0x1f245c389d50e36 0xf344f483f7084e 0x1de4ee87a50a9a) (w 0x17f42b484971415 0xbac13382b903b6 0x1514197880900d2 0x150425e89b3031e)))) (q (q (q (w 0x25444ab885112a6 0x21e411c859900ee 0x1a7409c808b049a 0x27744ea87c90df2) (w 0x3403181310576 0x1a9c0b783f50182 0x5403a80cb010a 0x18b40008855002e)) (q (w 0x150448482da80eb 0x29e436984df04ae 0x14ec5a0874b0626 0xdb425a84f707fe) (w 0x6f442a80cb018a 0x29f41e283610c5a 0x13840c589bb0b36 0x5409880750b62))) (q (q (w 0x400b80630e8a 0xb7459b82da80eb 0x18dc1a68ab504fe 0x277427b86f9044a) (w 0x5940518a95079a 0x1d400a8a410262 0x80c2f140778002 0x32c3ea82db0412)) (q (w 0x1ee2bc82dd018a 0x1f1c0c780490101 0x208c42389a50a0a 0x236c47588f111da) (w 0x275434e84f7061e 0x284c1e689e907ee 0x15341e2807b049a 0x13dc3d2842716ae))))) (q (q (q (q (w 0x28c1e689dd13d2 0x1dc006816102ae 0x1d400b80150262 0x2f4203bc00110aa) (w 0xcc2028c05900a2 0x18b403b407b8562 0xcc203bc00107ea 0x6f415e866302ae)) (q (w 0x166c53e836109d2 0x16c4270818b1376 0x18c000807500ee 0x189c00a80170e8a) (w 0x4045698a7a8003 0x147c04b81a101c2 0x2b04393862d128e 0x25644c987c90b86))) (q (q (w 0x445c83390efe 0x2b4c57040158c4e 0x14a40d38a371076 0xce400a83a70106) (w 0x43bf89591172 0x23cc19a89d4802b 0x13f4365899700c2 0x135c4bb851d14f6)) (q (w 0x3840808ad3086a 0x542148b0f128e 0x44ac80170efe 0x95416e8bee802b) (w 0xa541918215069a 0x62c43d40618672 0xce43678251132e 0x1be436b80611172)))) (q (q (q (w 0x5c3a289dd0cda 0x5408581a100d2 0x189c00088b90672 0xf3c39486ea80c3) (w 0x2cc14b898913aa 0xe941e34063801a 0x13e437587cf082a 0x275454789e90e52)) (q (w 0x1d1403188f3066a 0x260405a8975112e 0x1fd4313842f0002 0x184296808f1266) (w 0x5408581a100d2 0x22e200ac00112b2 0xe32030c00113ca 0x12741c5838308ae))) (q (q (w 0xf3436583f7093e 0x23cc19a89d513d2 0x246c44b89930632 0x251c023898112ea) (w 0x2c3c0808ad301c2 0x1dfc03086270852 0x283200ac0150002 0x9b2031c0df052e)) (q (w 0xcd44ea87290a56 0x2604034806311e6 0x68404787f5085e 0x18429689330216) (w 0x565208001002a 0x17da030c43f0fc1 0x18e13282670416 0x1c8203ac22b0645)))))) (q (q (q (q (q (w 0xf0a03bc00d02d6 0xd8420f4081807e 0x58453a408386be 0x1e3c2aa87b2810b) (w 0x28e11682768117 0x1772052c2e910ed 0xc8a053c5550aae 0x152427840ad85ae)) (q (w 0x135418540b387c2 0xf8403b40bb8eee 0x36e20588c48183 0xfa076c891116d) (w 0xfe2f183c3041a 0x1774107823f0145 0x1d62051c5e10b3a 0x3be07a8239039a))) (q (q (w 0x3de0af81630e91 0x2d0207dc2dd0c91 0x4ec36a41158b62 0x1bcc18541238036) (w 0xcd400d8772824b 0x4fe00d83cc827b 0x9920a1c2010695 0x16c41dc415584e2)) (q (w 0x56600d86b082af 0xc7414982210f21 0x6c547415b863e 0x5be11581bc82bb) (w 0x11fa0bac01b0f91 0x111c0d041858036 0x161c2ee418b8336 0x63600d818c8333)))) (q (q (q (w 0x126a0c8c01b0321 0x6c29f41a98036 0x6ee00d853a8373 0x137a0c7c01b031d) (w 0x6c26e41f38036 0x82600d84da8407 0x14e2107c01b0a79 0x6c24f42258036)) (q (w 0x95600d84a084a3 0x138a12bc01b0939 0x6c209426d8036 0xa0600d841484f7) (w 0x105a142c01b081d 0x6c4ec42938036 0xade00d833e852f 0x26ca15cc01b0a8d))) (q (q (w 0x6c3e742bb8036 0xb6600d8978858f 0x2a9a172c01b0f55 0x6c26842e78036) (w 0xbce00d89e885d7 0x212a185c01b156d 0x6c389430f8036 0xc6600d89cc8627)) (q (w 0x16da0cac01b0329 0x6c30943338036 0xb5600d82d48677 0x297a19ec01b0b99) (w 0x6c4d2433f8036 0xd0e00d83428683 0x31621a3c01b0ab9 0x6c375434b8036))))) (q (q (q (q (w 0xd5600d8a3a869b 0x5a000c01b0001 0x6c49340178036 0xd9e00d860c86bf) (w 0x521b6c01b0ac1 0xb413340158036 0x6e14a82d3037e 0xe721bbc68112cd)) (q (w 0x39c1b343838e7a 0x1b2c12840e78cd2 0x39406d884486cf 0x396561825481b7) (w 0xf0a040c39f0101 0x7d2013c031004e 0x98a017c263005e 0x642018c25f10ae))) (q (q (w 0x21c211438b80e2 0xe3659a8280810f 0x66a1c7c5bb171d 0x2b9a1cfc151034a) (w 0x3462843a382c6 0x10e1df8042874b 0x10b40dc8b2b0501 0x5660ac88b6874f)) (q (w 0xe8a183c3070341 0x152c5bd8b1105ae 0xefe5ad84248747 0xf360b480c90f79) (w 0xf5e2f888f704d9 0xc8a1f2cac90551 0x2e8c12e42cb8596 0x309417c800e84bb)))) (q (q (q (w 0xa9c14643f58456 0xa3619a85f10bd6 0xc8c14a872d037d 0xfde0b3804d0482) (w 0x10bc1078b2b0699 0x2b544e7440b8cd2 0xa942f7440f8a56 0x1a445e386010dba)) (q (w 0xf443348335078e 0x47e25a811e854b 0xa5410382ad0f35 0xab60f581c0840f) (w 0x17f4213857b0625 0xf2c58a81f1095a 0x283c22583c507aa 0x47e24484b5023e))) (q (q (w 0xaa21e5c3cf0fad 0xf1420543d58bfe 0x114c0c2440b89ee 0x110c2208894830b) (w 0x104e14385ca8823 0x218220ac45304d9 0x9bc17340bf817e 0x107e30e839c882f)) (q (w 0x16ba219c9d113dd 0x2f0c233443590c6 0xa43ac83c2888f 0x226412a444f83ea) (w 0x1ba439386cb050a 0x24633447b8dce 0xe341c54009801e 0x92a1c5c66900e2))))))) (q (q (q (q (q (q (w 0x13e21080b1009e 0x17021c6c27118e9 0x1a04160447f8d02 0x1206122847e8583) (w 0x2322242c6810cfd 0x25844b189670b12 0x1276173849b8d02 0x75c0e881d508fd)) (q (w 0x12863408962893f 0x11fa251c6811209 0x2a0c61a865f0656 0x12c630f8b38895b) (w 0xd141f58c7b046d 0x24240ec44bb847e 0x5fc30786490416 0x12fe11f85db0bb2))) (q (q (w 0xdbc2dc83ff0705 0x127c25184bf0976 0x21c21c1ca83090a 0x16e42ee84c18c7a) (w 0x134654184bb090a 0x2a0c24f84a3097d 0xe0c2688485097f 0xc2a268cb390962)) (q (w 0x20bc229813b024a 0x2a04092c68112ce 0x16ec12084ad183e 0x2a0c3078215039a) (w 0x264627430b89ee 0x136e11a8239000a 0x177c26ec5870959 0x1cfc098820289bf)))) (q (q (q (w 0x64413f86b9063a 0x28405f80db092a 0x2a0c334826500d2 0x12c459d8a8508a6) (w 0x1ee40028c4e892b 0xbdc23f44e3846e 0x2f4412d849505ea 0x138c5af83eb0d06)) (q (w 0x186c1bb864905ba 0x137c32d85d50c42 0x13dc28a830b09b6 0x2cec21c843b0c62) (w 0x18743078a850962 0x134462184a302fe 0xc2e59c84851506 0x199224ac68112c1))) (q (q (w 0x2da227cc5bb0482 0xdda27dca7b17aa 0x2b0427d85038c36 0x64435c86bb0386) (w 0x2f4405f80db00d2 0x1924341886f05ee 0x168c2ea862107d6 0x281426f8b5f17f6)) (q (w 0x125427c84db09c6 0x5fc307861d0616 0x310c2518b3b150a 0x2a0c33484850872) (w 0x85459c86310962 0xfac1ce40bf89a2 0x20c1a285b90b0a 0x121425385e10bc6))))) (q (q (q (q (w 0x12c459c84d1017e 0x1cf41b540bf9506 0xc2e5c2817f06f6 0x2a0405184bf09bd) (w 0x14c42cd83c50246 0x13dc28a882f150a 0x854185860f13fa 0x12c459c8681170a)) (q (w 0x2a0c24285b113fe 0x12fc05340a3817e 0x2ce424280a31886 0x242424088e68147) (w 0x5c42ed86490416 0x492053c4a31506 0x186c01882e70436 0x128454286690c42))) (q (q (w 0x127c541851509ee 0x104c46440bf8946 0x1972092c68112ce 0x177c2588b3b017e) (w 0x2a0c30784df1502 0x183c053861d0146 0x2a0c251843906f6 0x2fe59c849f0876)) (q (w 0xd240f080eb157d 0xb9c34084cb1016 0xac423f8c1905ee 0x16ec2ea864905ba) (w 0x28c3188669017e 0x125430784b11676 0x10ec21c837b0c3a 0x2a0c59c84a3093e)))) (q (q (q (w 0xb040908a08817f 0x48616e86210c36 0xb0632485d511cd 0xb9c60c802f04bd) (w 0xbe33486210242 0x28c05380bf0582 0x10e41bd861d0c1e 0x2ce4251849f0876)) (q (w 0x14c427040a79506 0x28c59c8a83014e 0x161c10585e2814f 0x16e42c28866817f) (w 0x226c2f084a70bc6 0xac423f42c18106 0x197a185ca83071e 0xd2616085d70c8e))) (q (q (w 0x28453681450249 0x1d6418d82671502 0x11fc3d886210556 0x186c2dd85b904ee) (w 0xc2c1a48a470bba 0xb040518b3b150a 0x2fc16e8a830962 0xdda155cb39014e)) (q (w 0x12542c983498a8a 0xdae54084a10436 0x784209c6811191 0xdac3bb86d7049e) (w 0x125413782e70436 0x2824540847f0942 0x188430e86110cae 0x16ec2d885d70c92)))))) (q (q (q (q (q (w 0x2a0c30d86690b46 0x41c1c7847e8903 0xffc25fca830cc6 0x161c41384e107d6) (w 0x1cf42ee839d0e8a 0xaac30d8481170a 0x2a0c05380830582 0x12140518b390962)) (q (w 0x1e840db86948107 0x17c42c98551054e 0x2e4c2a285eb1462 0x70c38b8ac104ae) (w 0xb9c0c686b90d76 0x221c05e8a6d01b6 0x2a0c3258669062a 0x28e0988b3b0946))) (q (q (w 0x19a45408c290939 0x112c05140a785ba 0x128c5418a991446 0x13ac06e84868147) (w 0x11844e040dd82d2 0x99406e89070f46 0x174c06080a30836 0x7dc17b8205014e)) (q (w 0x176432482b108fe 0x186c31086310baa 0x11ac258861d092a 0x22542d182130cc2) (w 0x127c251837506e2 0x2ce430789fd0942 0x28e5418083090a 0x3762c380bf0c91)))) (q (q (q (w 0x6741be80db04a9 0x36c0c841b78846 0x1a404e81f794da 0x188433481af036e) (w 0xaae2588b3b1672 0x27401681ab0251 0x2b041558a350846 0xdac3bb87710d82)) (q (w 0x118427582e70396 0x136c24380310896 0x281415a832f0bae 0x374185847f0c92) (w 0x168c05180b3073a 0x2254330821313fa 0x19a41b883750c1e 0x12c430d861d0c42))) (q (q (w 0x1214251849f1672 0x1922016ca830106 0x4aa018c65305ea 0x178c018847f017e) (w 0x7741a485908147 0x111c0d681b70e6a 0x324051803f083a 0x112c23380c3000e)) (q (w 0x125459d862109de 0x12841e2817f0c3a 0x16ec2d1858507be 0x272c1ec837b170a) (w 0xb424f84b10c36 0x2a0c59c80830946 0xb7409240a3890a 0x2a043aa8a6d0902))))) (q (q (q (q (w 0x2ce09886bf02c2 0x11fa061c0270439 0x2cc06181cb038e 0x16ec2f180a309d6) (w 0xf7c1bd8b850b0a 0x272c0bf83d907c2 0x2ce430d8621005a 0x121459d84a3093e)) (q (w 0xb62588a830106 0x15241a2809900b9 0x34c410405d87c2 0x49435d813314e2) (w 0x36c0348a810322 0x7c44d08c1314da 0xddc59d86210cd2 0xbd416e865b0c36))) (q (q (w 0x9dc02e81cb0c92 0x144c28780670bc6 0x195406e847f0962 0x16140618b850b76) (w 0xb4533843b1672 0x127c54180830946 0x2ec407a4099890a 0x17404c84e9083a)) (q (w 0x113c13b82f5007e 0x19c06e864908fe 0x19542d885e30186 0x2e1421d85850b76) (w 0xb4533850f0a26 0x1874242849f0946 0x2a0c59c80830c42 0x11fc1298416805b)))) (q (q (q (w 0x19a4197832d1502 0x18fc330403f9506 0x2d94289803f00bb 0x16ec1e280690b46) (w 0x2a0c1db83bd0bba 0x2a0a01fcb39090a 0x1760168b3900ba 0xb9a033c66903ed)) (q (w 0x19c050879903be 0x15142c887770d82 0x19a41bb861d092a 0x6bc1e280690b46) (w 0x280c1ee84a1007e 0xec41b4837306e2 0x188427484cf0962 0xedc2ee8b3900ba))) (q (q (w 0x186c01683bd090a 0x2fc185403f9672 0x10cc0ef405d9672 0x1b0403380a105ce) (w 0x12542a285910eee 0x188430d861d06ee 0x1284267803f0cb6 0x12c433483c51672)) (q (w 0x1a41de85dd0b46 0xdcc1b884851406 0xedc1ee8a8306d2 0xf44e3802d0762) (w 0xdc41b983b1090a 0xfe0168a8306d2 0x27405081c704ed 0x178c0348067010a))))))))) (q (q (q (q (q (q (q (q (w 0x299c1f084b10846 0xdec54183bb0b76 0xf641b089fb007e 0xb9a041c02d093e) (w 0x2a0426d845b10ea 0xf14334808513de 0xf7c250813106c2 0x29b406d818c810b)) (q (w 0x188404185d9010a 0x16ec2d184b10cd2 0x27ec48381310776 0x2a0c53384770c3a) (w 0xfc1ec849f06f6 0xb4320802d06c2 0x16442a285028107 0x125404186b90386))) (q (q (w 0xf7c1e2861d0942 0x127c1bd83bb0b46 0xb41b0803f07b2 0xb9a041cb391506) (w 0x2a0411c845b04ce 0x216250866913de 0x21453680e714dd 0x2cec30e8bdb006e)) (q (w 0xdf420e8b3913f6 0x16ec48381310106 0xdec1dd84770b46 0x12bc258849f14ce) (w 0xf14541803f005a 0xf7c1f083d906c2 0x117c2334083890a 0x299c54c8b5708ee)))) (q (q (q (w 0xfc01684b10946 0x121424f80831506 0x128c20f40839672 0x216258803f1672) (w 0x95a011c0230f3d 0x202c07582df1492 0x12bc33486810996 0x2cec1bb8453005a)) (q (w 0x18c40418a850962 0x214251843913f6 0x186c016849f1672 0x1212042c4851672) (w 0xb454183db14b6 0x8a04cc08506c2 0x29ec5138a3101c6 0x8e2298ac1170e))) (q (q (w 0x1dc42c885a30775 0x186c1bb85450046 0x13341f5880b008e 0x192c3a9843908d6) (w 0x19ec1e284af1506 0x12c459d84851672 0x240c24a8083150a 0x258c01680851106)) (q (w 0x8e340849f0132 0x8c4138aa507d5 0x121424f81e90132 0xb42588a831672) (w 0x8e0428083007e 0x8c016c61d1671 0x116c1c682e68047 0x184276824b078a))))) (q (q (q (q (w 0x9c4130403f8b46 0xb9c02180290126 0x13bc098845b007e 0x24406d403f8b46) (w 0x95c1be8a030c42 0x12bc22584770352 0x10c01f8a248087 0xf142c887711582)) (q (w 0x27cc59d887309b6 0x128c39d866913f6 0x281454085b90b46 0x186c1bb8545065e) (w 0x187424a85b10942 0x16ec23f86530cc2 0x121457a8a83097e 0x108a01fcb390046))) (q (q (w 0x72c046804f0056 0xb04243882708c2 0x175c30f837b073a 0x187401f86490b0a) (w 0x198402e832f056a 0x16ec2dc847f0ca6 0x12142518af5097e 0x2a0c39d80231672)) (q (w 0x8c21f84848057 0xb9c2718120807f 0x196c32a82710c92 0x149c30e85e3148e) (w 0x299c2858585170a 0xfc0118a830cd2 0x1214251849f1672 0xe0c09086488087)))) (q (q (q (w 0xb9c2d8865b0bae 0x194c30e866904e2 0x10c160827308fe 0x8c57a8a83007e) (w 0x1382023cb39090a 0xffc3a283eb0466 0x30d41ce861b104e 0x11fc30e8047170a)) (q (w 0x10c160827304e2 0x128c01f802b1506 0x2ce4011848515ea 0xc82021cb390c3e) (w 0x72c1298a810522 0x13a4034808d0f72 0xf45018087078a 0xdec25083b1138e))) (q (q (w 0x168c2dc85b10cb6 0x149c23f849f1506 0xb9c59c8af508fa 0x128c021840904e2) (w 0x1214011803f0056 0x19042ee40238cd2 0x2ce424280430046 0x1c6c2464023807e)) (q (w 0x1a04492402b8eea 0x17cc39a403d8046 0xe1444089cf0b46 0x10ac3f4403f8a8a) (w 0x11bc29a835b0dfa 0x11c4182848d04da 0x9ac382847f0546 0x16bc173877b04e2)))))) (q (q (q (q (q (w 0x115463882190436 0x1ca438d81c30e2e 0x19a42b187610eb6 0x2ce43188a830c96) (w 0xf41e784850b8e 0x9b2021c54f0a8a 0x1df44f08b9908b2 0x87c10c85af0ef2)) (q (w 0x1c6c0e18c71036a 0x11e1e787610eb6 0x13e22c828b07ad 0x17610f82190869) (w 0x13c02e80bb18e1 0x17aa030c3cf0c96 0x1dc42978b8708ea 0x1745778c7108a2))) (q (q (w 0x1840a4814713c2 0xe041c480471336 0x192c2a7804306ae 0xf424285c71506) (w 0x11d401c40438a8a 0x1dc45c384d91462 0x1a044ae40398b22 0x1760a483e6808f)) (q (w 0x822027c147009d 0x1a6c228826d0072 0x17402786930f42 0x15942b180250702) (w 0x4e438d89991336 0x1ddc3b8877509aa 0x15d42c380430b22 0xfbc2dc85e10bba)))) (q (q (q (w 0x151401f8b3b13e6 0x12142578a830c96 0x2ce431884a3093e 0x140c01e83cf008e) (w 0x2aa2012cb39150a 0x301a01fca67154a 0x1b5c09c87f9148a 0xb9c1b587770ee2)) (q (w 0x1214334827504de 0xddc2a28303007a 0x1daa021c4a1092a 0x7c0d9835b08ae) (w 0x93c0d4857f00f2 0x1b5c56081390ff2 0x86c1b587770ee2 0x171c59c86310cd2))) (q (q (w 0x15141818047090a 0x12541c284a106ee 0xe540cf401f807a 0x712027c0e101b6) (w 0x6cc0fd87650432 0x158c2b4857f0b26 0x94439a89f503ba 0xa8c5be81af009e)) (q (w 0x128c310804308fe 0x11c24285c70c62 0x133c25083770a8a 0x144c01e8495070a) (w 0xdc41b7802313da 0x2cec00f82e71506 0x12bc1d08b390992 0x2f8c2d185bb0cd2))))) (q (q (q (q (w 0x9430d803f16ca 0x2ce40118a830942 0x1254251849f090a 0x7c3208a46803f) (w 0x7e2428b391506 0x291c0cc86450959 0x121459c8a830b62 0x177432284dc804b)) (q (w 0x140a021c4851672 0x2ce42578a851102 0x71202ecb3b007a 0x6cc0fd8765042e) (w 0x158c2b4857f0b26 0x2c12030c9f503ba 0x38406d8be90f72 0xb9c030873504a2))) (q (q (w 0x9fc23840618cd2 0x1d9410a86c50636 0x77438b857f0b26 0x94439a873113ea) (w 0x1845be81af009e 0x12bc011864b0546 0x12142e386310946 0xf459d8385008e)) (q (w 0x2a0c2e986210742 0x2ce430d83770a8a 0x16c03b404f8942 0x28241378061846e) (w 0x27b432d804f08fe 0x168c01186210c36 0x16e44f989fb0b76 0x2ce42518a83090a)))) (q (q (q (w 0x27b2027c371093e 0x2d9203bc60b0caa 0x27cc02e803f009e 0x128402185a30b72) (w 0x125400f8a81004a 0x121459c80231506 0x2ce430e84a3093e 0x9630d8b38803f)) (q (w 0x19a40f082870539 0x10e34087e8807f 0x1972027c03d00e6 0x128c4ce85d90c7e) (w 0x2ce42428a83093e 0x103c5424073803e 0x1bb4208849506ee 0x121459c8a8316d6))) (q (q (w 0x109c01e84a3093e 0x20e30e849480f3 0x110452d84a100ba 0x2cec03c85a31506) (w 0x1cc59c8643098a 0x12bc24f84a3133a 0x296c249801f090a 0x2a0c321844108ee)) (q (w 0x7c4ce84850046 0x177a02ec49f0946 0x1114203865d0c8a 0x8c541807300ba) (w 0x128c4ce84851672 0x17600f83b7093e 0x12bc2d188810105 0x12842628b3b007a))))))) (q (q (q (q (q (q (w 0x110452d8493150a 0x186c1bb8023133a 0x7c251864308ee 0x2a0c59c849f090a) (w 0x127c00f86430776 0x1ce2428a830946 0x11fa02ec05d009e 0x2a0c135826f0906)) (q (w 0x21c203cc4851672 0x101c03c85df0c8a 0x1741738073088a 0x128c00f899d076e) (w 0x19a459c8485093e 0x2c5200fc0231506 0x212202ec5fb0a96 0x1ce3d4867700d2))) (q (q (w 0x114c39985450f99 0xa143c682088107 0xe2a042c38508a6 0x12c459d408781e2) (w 0x2cea049c453011b 0x140c59c40998c3e 0x2a7c29540938126 0x149c5a640a38b26)) (q (w 0x183c198838f048a 0x2a0c32e81070cc6 0x124a059c4a30046 0x54c05985b90b62) (w 0x8c27684ef13de 0x13c1a140b39506 0x194c48486488177 0x125205fc01f1506)))) (q (q (q (w 0x187c30e8b3b0176 0x19a413780bb85ce 0x151401f40c3890a 0x128430e821b092a) (w 0xfe33482e706ee 0x34e2f687cb04f5 0x13842cf8543078a 0x197c02785fd007e)) (q (w 0x9ac122823f05ce 0x110c14380c308fe 0x2f8c1dc8413084e 0xddc3348a810c42) (w 0x299c2c280bf0c36 0x2a14251849f0166 0x112c0498b391506 0x8a43de40db890a))) (q (q (w 0x13d41958be900b6 0x16c60840dd82ce 0x110c06140e7801a 0x1ef45238157084e) (w 0x11fc310841301ce 0x36c0b384f501ba 0x161430d8023017e 0x128c24f80b314ce)) (q (w 0x112c0498b39150a 0xb9a06dca83090a 0x15409081a1016e 0x19a427483e900b6) (w 0x1884541850f0046 0x1764227826681d7 0x11fc01782e7181e 0x2a0405382390936))))) (q (q (q (q (w 0x13d40b0816702ca 0x192431082dd01d6 0x16c432d86550c3a 0x161430d80db0b76) (w 0x128c54280b314ce 0x112c0498b39093e 0x121400f8a830cd2 0x113c60780f48127)) (q (w 0x29c17385d908fe 0x1924090802f0c42 0x196c32a82390c3a 0x186c25186690b76) (w 0x2a0c59c801f0b0a 0x197c2fe803e805f 0x30c23f824504d6 0xee420984270886))) (q (q (w 0xbc05f862117c6 0x2cc53385850c36 0x2ce424284a3093e 0x2a040b281611506) (w 0x14c42cd402f82ce 0x13d401785b101b7 0xbe5418b39090a 0xa1c027854301a5)) (q (w 0x2a0417384e10bfa 0x374135823f0cbe 0x104c061847f048a 0x2fc31084270886) (w 0x19a42d88a4702ae 0x161430d83770046 0x128c24f80b314ce 0xf145418b39090a)))) (q (q (q (w 0x13c19d40c3805e 0x86c5f184270886 0x2cc53386691502 0x128c24f84851672) (w 0x128401783c51506 0x188407340d38186 0x2ce405984e90c36 0x9ac137800881bb)) (q (w 0x37406983b905ce 0x299c2c28669017e 0xfa402a84a3093e 0x2ce4059850f0186) (w 0xbc0118a83090a 0x187407586488013 0x30c004865b0caa 0x2cc5338585005e))) (q (q (w 0x2ce4242801f1506 0x119a004c4a3093e 0x2ce430d83710c3e 0x16c42dc83e9001a) (w 0x29a017c0231506 0xac4310847f01ce 0x183c30e83790c92 0x13ac1f4802f06f6)) (q (w 0x16ec251849f0046 0x7c30d85b10b72 0x1922017ca831672 0x183c443866100f6) (w 0x2ce400f837b14ce 0x2a0c5e284a3093e 0xb9c018818a80ab 0x8e4053812108fe)))))) (q (q (q (q (q (w 0x196c00680c91826 0x187c4f68467019a 0x19a430e86490c42 0x7c30d85b10046) (w 0x1541b88bc51672 0x1ee54185bb0b72 0xdc403d861f00ed 0x2ce4011802f00aa)) (q (w 0x2a0c2d885b90b76 0xe141438b30805f 0x15142098b3b1502 0x188422e8377140a) (w 0x299c22f847f092a 0x16142c3858106f6 0x16c4250802f0aea 0x24c24285bb0b72))) (q (q (w 0x2a0c251849f1672 0x299c260402f8012 0x127c59c8585112a 0x177a02aca830946) (w 0x29e331807b848a 0x2a0a059ca830a1e 0x91c01f40a7814e 0x18841dc841304d6)) (q (w 0x139403d865f0bfa 0x127c0598895014e 0x2a0c59c861b0946 0x36c01f407b9502) (w 0x197c1dc85fd04de 0x299c27285130662 0x104c54084a3093e 0x186c03d847f0c42)))) (q (q (q (w 0xfe59c8a83017e 0x1e413d804f05cd 0x17742ef84270c86 0x2f143c983c50e4e) (w 0x17f430783310bde 0xa1c01f865d0cc6 0x2a0403d86210826 0x2fc251849f0cd2)) (q (w 0xbc02a861b06ee 0x2ce424280930012 0x1e405d403f9506 0x17742ef84270c86) (w 0x128c24f84850cd2 0x2ce4541865d0c1e 0x121402a86210826 0xc8a027cb39005e))) (q (q (w 0x111c4e880cf04b2 0x14c430f859b08ce 0x13c272850b0bbe 0x15430d803f02ce) (w 0x12145418009005e 0xea42bf40099672 0x22041c287330e12 0x187c01c8b3b0f3a)) (q (w 0x1ca438d826d0412 0x16443b887750272 0x12142e3864b0a8a 0xddc1e78631008e) (w 0xbe5418b390c36 0xff41ff8199097d 0x8c541859b022a 0x17942c740399672))))) (q (q (q (q (w 0x17f423f8385048a 0x198c32e81071676 0x15140498a830c3e 0x179c3a280390942) (w 0x2ce4281802d092a 0x20a01fc4850012 0x187c32e8b3b0bfa 0x2a0c01f8427008f)) (q (w 0xe42508495150a 0x140c2f3802d0e8a 0xfe24280091672 0x125454280471505) (w 0xb43a280390942 0x2459c85030bce 0x109c2ee4047890a 0x2ce401f8587008e))) (q (q (w 0xafc265403f890a 0x289c2b485f10a6e 0x27e44fa8ac1170e 0x1d0c3a08385153a) (w 0x13dc30f82091676 0x12841e78545007e 0x2a1431880930072 0x179c0168745092a)) (q (w 0x12140048b390a06 0x16c401784a08073 0xb424a80390b46 0x12145418009150a) (w 0x1fec13640098126 0x16ec5f1402d8ac6 0x9b40c48254805f 0x1c8c392873f1582)))) (q (q (q (w 0xe61e783850e66 0xdda01fc5310229 0x12841e7861b010a 0x101430e8495007e) (w 0x2ce40118a83084e 0xfe27b8485150a 0x128430d830906ed 0x178c44d84950aea)) (q (w 0x2a0c27b803f094e 0x12141388a851672 0x114c2a2802c807f 0x2a04012814506ee) (w 0xe1423f83cf140a 0x15d42c385bb0942 0x178c2f0889b092a 0x2ce42428a83094e))) (q (q (w 0x140a012c00914da 0x1254250803908a6 0x190c307861d13fa 0x9c401f8025084e) (w 0x1f403882e70086 0x127c2518a6d150a 0x242428a830cd2 0xb12012c08d1672)) (q (w 0x11ec2ea860f01f6 0x3c421384110c86 0x2fec50285ce805b 0x178c44d85871716) (w 0x2cec0ed8385005a 0x16d41328413092a 0x1a4310861d0c3e 0x10c13884a3093e)))))))) (q (q (q (q (w 0x29b403e82e700e2 0x2a0c00f8b39004a 0xb624286690012 0x299c32185850bc5) (w 0x10c138802d0a16 0x29b403e807105ce 0x19a4012849f0946 0x2ce400484851506)) (q (w 0x4840308234804b 0x2fc324865b0c3e 0xb9c30e847f0ca6 0x19a4138827304ea) (w 0x16142f1861b148e 0x127c287850b06f6 0x7c2428b390946 0x1dc28b402d9506))) (q (q (w 0x83432483c30c3e 0x291c011827716e2 0x142c1bd85850bc6 0x2ce4251849f0a1e) (w 0xb4541801f090a 0x143c285837b005e 0x121459c84a3093e 0x70c559402f9506)) (q (w 0x19c01386b904ce 0x125430f85450102 0xc4310861d089e 0x9ac5f1847f0b46) (w 0x178c016802f04de 0x240118a470942 0x161430d8377004a 0x127c287850b06f6)))) (w 0x2ce400f84850946 0x1f9506 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,74961887142613322904313953),(1,14794586003383372562438),(4,10671366223),(5,10603716638),(7,1026919682631073931),(9,1026919682631073939),(10,74961887142624318423302241),(11,74962256289190918019350625),(13,480377259277109102104450097290),(15,995415928131821647),(18,8657690639),(21,13392818133256905547802),(29,30907613902407310180356840959578202170),(30,1056846),(32,12416393279),(33,9664733200),(34,932332543839166510),(38,4908885406505379406583762569609350),(40,8486466158036507517062),(46,614092012926716688527108096178),(49,68915671633582329186009230),(54,100948516031621766676881415),(55,9150427321111833264248),(57,3225274543752818964565806073634890),(58,842270998598467723),(67,319414827224039603759212650513),(69,623996742093032377856596467912),(76,16711163990),(79,932341341542989959),(81,2190765187496243285937433220562958),(82,37783396492986990253547545),(85,70729687633364822512582806),(86,842273747041992855),(91,8486322025257252348046),(94,66195846802871445708161179),(96,8929210537655454359691),(111,6899911046515867771027),(114,1292580927314640918),(118,9298248979925070422062),(119,579416089308092343225110610058),(122,8633913992245169733770),(123,8855279415932480438384),(124,716156463526002742),(126,932336942758183047),(130,1139513522210095258),(131,139104060407989),(132,6899798441129537486876),(138,76473450479738995181469900),(139,963870386017198219),(143,459517972565505779339008836716561442153692088023865320142437690932790655440863238),(145,3394610777814538207261),(147,29319698108434588064948238),(150,76471531802160004332847150),(151,8412710713539151020189),(154,1630433368712503394),(156,3449191),(158,53332488683579),(159,576514084792107070),(160,70372703944730),(161,11807033199947460640830),(165,1338782645162543749576811622776838),(170,1085463728604979342),(172,133052584837233),(173,73450656103665879947215002),(174,576514084792041534),(182,824246153117777944),(183,7158178969948368552070),(184,130307833077937),(186,28186771518),(188,10478165015062468829203),(192,4868241350068433632791428345151600),(194,38689869393186286123597850),(197,6457076583911337951382),(199,1288063580369010702),(202,36574175471427282584936465),(203,58639654547858948816560266),(212,1540279456911474758),(216,80273610948643),(220,1585337444088873040),(221,1585337444088905816),(222,873792345753075846),(223,873796743799586950),(224,463042471359269038271310643263),(226,14499591230488700059682),(228,131953073193023),(236,1026919682631098536),(238,3481963),(241,10846928735012546469894),(247,13208386729563971436582),(248,936862535503962271),(249,1558296054712582170),(250,1035927981128999046),(256,136351656902713),(257,1558296054712647706),(259,343036863428467489912269571095365558550662),(260,1558296054712647754),(263,1585337444088905808),(274,12987084341976316444752),(283,1053937981860438154),(284,1053944578930204810),(285,1053944579064422538),(296,1540279456911376406),(298,1540278906820018198),(302,623978908149531051570102501518),(310,1558295504352788506),(316,788217356233130129),(320,1504246261309030414),(321,316947410253449497213042663446),(322,1504246261309063238),(324,136351858401432),(326,503637012723911955489638223225871143288850),(329,1504245711217672206),(331,576494839244439566),(333,42041460303323290825872915304279146648),(335,1089971177462849682),(336,1089973376486105234),(338,154696009351144016668524345124043164013844877895416968382597185542),(340,113643749955257344492765209),(342,463044889506092206454371106879),(343,824246153520562329),(347,38690238400125904376971338),(348,36574175471427284195803161),(349,576494839244472342),(350,1139543212648267957),(353,1089970077414260850),(355,12322888955985366491143),(357,842274847426166938),(359,1139542662825058485),(362,12483674158),(364,1504253408134668358),(369,1058442130840871051),(370,544988887400300569),(371,11677450286),(373,32342381650910976496189482),(377,576514084523606078),(380,96218677321870),(381,14429921343),(382,932356186829086879),(383,684627416971264024),(387,7637668204628749254806),(390,986403780672577695),(391,38689869460746876463071270),(393,4464634540575601393744),(396,4464634536726706651192),(402,6973711533059362496566),(409,827014676003959742973000204302),(414,544988887132012606),(415,4722803382066648408093),(416,38689869460746876731506730),(418,114363102224523),(419,21270102391357545350548015330831818778),(421,846820508149126327687409426454),(422,12322861933837510909966),(424,111829881547431942942285874),(426,38690238458685344319242328),(431,4722875442959758254142),(434,16242262243),(435,1932092624492609558),(438,38689205310399632647012426),(443,16241401970),(456,1139543212648366256),(459,136355885326525),(462,69521130771167260737863874),(463,842260552030011537),(465,71032435610619941236367519),(466,873795096478441611),(467,38689795628726339617996814),(469,1094477526070542490),(473,1049465171377447046),(474,2454431560583041301546289728946210),(479,8634058125027579117706),(480,5030641767175432444328564204421298),(483,2028466290842674116885172300431366),(485,264946977058599275319421034510),(486,70730241049204429214081162),(490,930969599781064652067789275161),(491,34760233285631686878838810),(498,103670111943436653801439257),(500,1053955576194228362),(501,1053962173263995018),(502,102816552321087),(505,8590442552),(506,68915671611061580860604555),(507,40213589250093881487463612610918867078),(509,126941195970631135958482956),(513,874061839212789247239491633215),(517,66800641348694786772705294),(519,284757342233196325944519417870),(521,12214870070),(522,12765664862997775466522),(532,7932924206644854997131),(542,8486186877131357364311),(547,73148092724476232504434830),(548,986406529451376787),(550,1349335297463611990350640413746811213680492578),(554,12322906976431257542726),(564,824246153117778006),(566,11677728831),(569,1048638),(578,1966209),(581,1859799),(582,12765628834750780792858),(583,1139514622124294240),(584,4422075359652815110169665919967246),(586,15436095590),(588,986391685037965471),(591,1876097),(593,1597569),(594,8670811988390866796691),(596,38689205292383034577305622),(605,70730204164734479723012267),(606,175929981124633),(609,3383667),(611,2974043),(619,1085468127255666827),(621,70730646913613845308473515),(624,1139543212648317098),(627,783706608773414975),(633,138553096110173),(643,123314123386407213708361757),(646,626456299680560257235109888134),(653,13023865234634687766542),(654,316947410253454002462005059606),(656,1585329197751697487),(657,130303873360014),(658,34760233285634986286137366),(660,87421711687819),(661,12322888959833724805134),(676,114363102093451),(677,1859767),(684,80273610948709),(691,1860114746121437222),(694,38689205310399632647012378),(696,1040440927074992270),(709,103915594293390),(710,1117020816129196200),(716,1085468127255675049),(723,58639839069354977142194310),(724,38689205292379186219532358),(725,103367622207080622914215958),(730,1139531663749259406),(738,9298240006267967209642),(743,70729023428980979902242951),(744,14429929535),(764,1035926881885814886),(780,8658067510),(791,2454451367623817491130021256298518),(826,1024062),(827,284757342233196325944452268058),(835,14499438098204019736582),(836,57128644842754463595454510),(837,14647012050793696149510),(838,788217906391629969),(841,15089733908562725388294),(845,15052993570294320398402),(847,1058466322848465038),(848,100067236364351),(851,1294399),(853,3350807),(855,3547417),(857,794686),(858,3547421),(859,16710811702),(864,3547423),(865,14499591248083033849922),(869,3514711),(870,1085463728873529489),(881,29319808793404828972982298),(882,1589829498911146026),(887,3023183),(888,13208413754460270772294),(890,29319845722928921511976982),(897,3547457),(902,1035908187906162790),(904,84025989410114156860948486),(906,9335151511563211866284),(909,3514715),(911,1089951383434608754),(915,3481935),(917,22482518072),(919,27717009470),(921,100949254004974105169363023),(923,13873000952519625441368),(927,3416411),(930,16242229475),(932,1080944184179867760),(938,1053944579265749130),(947,702641815480746012),(948,1058466322915647630),(950,7139947987026763104421738896293942),(959,1116972981198831736),(960,309521584070549423609587408922),(961,1022417731398590602),(962,316941969902780279295553617942),(964,1053922586415644778),(965,1657391190909968464),(968,1026919683100868776),(971,4722888963654916128830),(972,7158183480144327598234),(973,9298001285247925452954),(977,8633918497494601515146),(987,846779546229530781),(989,28992077886),(990,8634062630277010899082),(992,810743601982406719),(993,981886983818403975),(1003,227808473316528056540720521230),(1017,8929151952371149840465),(1019,1117010367815032890),(1025,932341340803653655),(1038,23019388984),(1055,27717009467),(1056,4746653365566915466453483746058440),(1057,16913465473),(1066,14362820694),(1077,6752292044734167334958),(1083,37783396492986990253768733),(1084,9335169526511208620205),(1086,2974039),(1088,284758853980834210783664201807),(1090,824246703410520199),(1091,990912328102273183),(1092,824246703410495623),(1100,120960976576587),(1139,76473265980763713637466300),(1156,139104060121269),(1158,1062978719844114637),(1231,113813010628689),(1233,3383655),(1235,1585329197751664719),(1236,4722776344522677002254),(1238,34759975017706604842237978),(1244,3449209),(1245,129207784136843),(1246,837768498281513018),(1248,1089975025887764626),(1249,8929066404873044705419),(1250,12215238719),(1255,103367400792108542938767439),(1257,599233709255209296722970951818),(1267,986376289995833483),(1271,990912328639144095),(1272,13577380161131920351249),(1274,3481959),(1275,34760011924705551143452694),(1276,27808651550416138681237526),(1280,87421443252359),(1283,1117010367009726510),(1287,29319808829433625991946266),(1290,1058448728514674830),(1291,9150548933144977547322),(1292,9150675031733708955702),(1294,783709904019308590),(1295,8080642281020750913695),(1296,12483739711),(1297,8412701700842472407194),(1299,12618090910408166268998),(1300,932332544577454225),(1303,12483674175),(1305,9150548930945954291766),(1307,968374535870169230),(1310,623994626140594960057253593254),(1311,1288077325875011598),(1313,139104596893867),(1315,1139543212648366288),(1317,824254950485901447),(1318,133053121708095),(1319,5903674260600472125494),(1320,932341340871843994),(1321,963850593868234838),(1322,55011991501149145550733358),(1323,55011991514685236757053486),(1324,1094477525197996179),(1328,3514721),(1329,932353985255563403),(1330,58639839069350577686372486),(1331,9335079443522806939842),(1332,1338782651207984607975840436797446),(1333,1116988371072901183),(1334,10604257310),(1337,1040445326933483655),(1340,3383643),(1341,12618090910408166268950),(1343,824246703410593939),(1345,2064513),(1346,14630789210),(1348,981864992377716826),(1349,7158160953350030549130),(1350,34760011924706101771681818),(1353,80273610948704),(1354,837749804301860922),(1358,264950301641537240492568870991),(1359,2974031),(1365,716150962276384814),(1367,9335151511563211866289),(1372,7895990143215137570841),(1373,57128644878783260614418486),(1374,6715340009785081954320),(1376,3449175),(1379,3383639),(1381,6715331001493094449206),(1382,74959009283906837427200087),(1384,819735405792378934),(1385,136353804386393),(1387,95667712679960),(1388,1058448728716075162),(1389,1441254147554803766),(1390,1117010367546597430),(1391,2892119),(1393,3416445),(1396,932341340804694166),(1397,932341891634380959),(1398,963869287847886934),(1400,27918336062),(1401,824254950485975182),(1403,990912325216264334),(1404,788217906391629963),(1405,986376289995923603),(1407,450658839430619424624453533712),(1408,5866744739803985289270),(1409,28723642430),(1410,986391133402873998),(1411,842269349196734606),(1412,193520556769360),(1413,842260551895662682),(1414,824254950418817166),(1415,788217356300238987),(1416,842269348257251467),(1417,96768768532615),(1419,102816485294234),(1422,819754099772031030),(1423,6937183316949163745137512682283054),(1425,38689205305894383349358621),(1426,87421509361679),(1427,12987084341976316436560),(1428,3383631),(1429,2892111),(1430,26599578134329822517215302),(1431,70730204160225930347012234),(1435,8080547694432385982598),(1436,2031745),(1437,14362353750),(1440,8707921672962785788108),(1441,1058449279075868826),(1442,1040432130981970062),(1445,927821796849270862),(1449,1053905541636317280),(1450,8486322025257252274310),(1452,936862535235526815),(1459,3481969),(1466,1080962878159519856),(1467,3383659),(1468,6899902026121131114550),(1469,71032730812578761746538634),(1471,1094478076094660755),(1472,15502876726),(1473,819708464468508697),(1475,3449203),(1476,896316391606640786),(1478,103366643761299),(1485,76171219020309195453202601),(1487,1049464069583937707),(1490,6899906535768877908119),(1491,846779546565034131),(1492,873796744135131270),(1493,7158124910807975280774),(1495,113812541137055),(1496,102816753819802),(1497,968361891486351495),(1500,68916852324294334302339214),(1504,940910601334199779887437021270),(1505,986404327542382734),(1507,113643749955256794804297784),(1508,175928370511928),(1510,1089992620221554834),(1511,7651115062),(1512,8486466158039661658246),(1513,284755528844466903999616098330),(1515,119859049332826),(1516,1860046026913169450),(1519,7896044216647773003834),(1520,936862533691826311),(1522,129207784546474),(1523,128104850071694),(1524,986391685037899935),(1525,71333560152741101678542877),(1526,986376289995858059),(1528,100616991817774),(1531,788217906391621767),(1535,73148092724462484783751307),(1537,7158183480145401471146),(1541,842260551761551502),(1542,264948488215860274008162517009),(1546,71032804599555056316268682),(1547,716157561896435770),(1548,101716571013289),(1549,19109822912278910582534009236425588762),(1552,6862977020473640075402),(1553,788217356300238983),(1555,824239005419749478),(1559,8634058125027780444298),(1560,819754099772031039),(1563,6899884020519520125071),(1564,846779546699489450),(1566,117659958689855),(1568,12281905238),(1574,38884584370724171464149310769110007942),(1577,279805582297415733729370300438),(1579,824246703410593945),(1581,932332544376094859),(1582,58639654547857848767987850),(1583,542280306608377477140784988298),(1584,8043618171438351753274),(1585,8634040080387332194393),(1588,6789226075725204021383),(1590,316950433232108343686622535702),(1592,13355924648408021327914),(1599,8412557571359201657000),(1600,9298249016208954138736),(1601,9150548929847785488473),(1606,1094478076094898346)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1908857 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125459d8385010d 0x188430e861f0826 0x10c0048a6d1672 0xdec00f84270886) (w 0x143c285849f0946 0x2ce200fca83090a 0x226414940238c42 0x1af4560872704aa)) (q (w 0x9e51f80f10d76 0xe1401380230825 0x9459c861d092a 0x2640048a6d003e) (w 0xe14072401f9672 0x2cec51f80f108a6 0xddc310861f0826 0x2453680250c36))) (q (q (w 0x187424a801f150a 0x131c10140099672 0x2401e401f8b26 0x952011c3f30013) (w 0x24239402588a6 0xb64e282e6804f 0xbe2cd83fd1681 0x63a018c337004d)) (q (w 0x24581403980d2 0xfe0048796807b 0x9a01ec6cb0079 0x13f40dd40438d4e) (w 0x2461e8472808f 0x15621b820e809f 0x1382030c4ff03e5 0x14241aa4067845a)))) (q (q (q (w 0x236446b88c915ba 0x1c6421882111aa 0x1de19a83ed1179 0x1e61ce83ff1081) (w 0xe6c35080390849 0x13a4568884514e6 0xc7c5c68be90262 0x1ee37c84bc8073)) (q (w 0x1bd40dd85e90dc9 0x235a03ec669096e 0xb94040c8cf0c3a 0x1f446a80090682) (w 0x232427b8a1f009e 0x1f610a88d5078a 0x7d446c861d1431 0x3d458981cd1486))) (q (q (w 0x1f42fe87550472 0x28407080f90ffe 0xfa446884e90156 0x1d2a03ec3ff00b6) (w 0x234c02a85a517b2 0x24420d87db0bc2 0x236406386730342 0x90c11f8a43053e)) (q (w 0x8ec11b87a303a6 0x232427b85fd00fa 0x85446884e9078a 0x1561ff805b07d2) (w 0x1d2c05089c50e5d 0x13dc46480090376 0x1cdc2b9407d9702 0x299401c803300aa))))) (q (q (q (q (w 0xd9446b84e91182 0x1b041ff83e90c46 0x6ec3a789b90eae 0x3e451980091192) (w 0xe627b86290c3a 0xe40c1829b00e1 0x187446088cd0846 0xffc1f486230c52)) (q (w 0x4bc038403981f2 0x271401c839314ce 0x23044668335117a 0xfa431186290c3a) (w 0xe627481a107fe 0x3e4519813f1191 0x13dc0d0819d0072 0x1874004862909d2))) (q (q (w 0xe61ff83e900fa 0x4fc51089c31389 0x13dc01c88c91702 0xe6004862309d2) (w 0x285456c80331751 0x4344e18ad080ab 0x2da038c6250222 0x1f611589c30c46)) (q (w 0x174626839713dd 0x17605086230c36 0x29844648b010375 0xf142cb84f70eea) (w 0x31345e8854513de 0xc8c10a8009119e 0x2b44064805d11aa 0x23440388a651752)))) (q (q (q (w 0x2ba4050807d00aa 0x2ee2041c8c116f2 0x21646088cd0072 0x21446382831191) (w 0x21e0ce81831042 0x27bc463881d14f5 0x18745198201010e 0x32402e88d50106)) (q (w 0x3e45688ba90012 0x1f4532804f00aa 0x2de457480e100e2 0x9f202ec0a11182) (w 0x15ca03ec5db17ce 0x6e2041c62306ca 0x1dd453088c9096e 0x13c46a85450b2e))) (q (q (w 0x233c00484270ffe 0x6bc192815a810f 0x2322046c8cd04de 0x80404688d3032a) (w 0x233c043861b11ae 0x154468807d0106 0xf143ff8ae91182 0x67405787db084a)) (q (w 0x29843b6407d8142 0x109c46b81430e02 0x2b7c53d40838012 0x2324043c4b70372) (w 0x24041861b11aa 0xcd421387ff009e 0x22f407a869f118e 0x27c11f821500fa)))))) (q (q (q (q (q (w 0x3fc01a8b1317c2 0x67407e80e10222 0x1f600280a115d2 0x2410a81310281) (w 0x14597822d117a 0xd4019809f00fa 0x2840b38c5e8107 0xd42128083011b)) (q (w 0x1f400280a10066 0x20e0048140806b 0x27c50a8215117a 0x246050807d0262) (w 0x232427f86e302b9 0x231c21383c50262 0x208434f84250012 0xdc5ac807d02a2))) (q (q (w 0xbca049c0a10122 0x68c46487ff1706 0x2404981731442 0xdc5ac869f084e) (w 0x1f400380050122 0xd60508035033e 0x246339850902b9 0x2c742e78171020d)) (q (w 0x1407a81e70b6a 0x236404888c88127 0x109c0a988210126 0x10945ac83bf09d2) (w 0x22f407a8335006e 0xd4050807d000a 0x186c08f88d68127 0x29e4101845311aa)))) (q (q (q (w 0x1864048820f0e96 0x239c5f588d91192 0x232c466842702e2 0x4c400c88691182) (w 0x231c0a88821185e 0x2841328399009e 0xc54468839b119e 0x2cbc01b809f062e)) (q (w 0x24c01a800502ce 0x186c045409180fa 0x15142d288d511a6 0x1d0c0ee85970b2a) (w 0x198c5f581f311b2 0x108403c8401078a 0x85418a80910976 0xdc467809f04ca))) (q (q (w 0x30bc41083990736 0x59c0a888c7165e 0x4c401a88d10126 0x284460800500fa) (w 0x2842b88b54806b 0xdc02d80ee806f 0x1e605084230842 0x2e0400484ff0f09)) (q (w 0x13c0d188211192 0x12ac5c484db118e 0x88c57c8a2301c2 0x3bc006805718b6) (w 0xdf41d780370832 0x1e421380a1119a 0x7d203ec03500ba 0x73459b8af7010a))))) (q (q (q (q (w 0x8e456880f507d6 0x10941fe88c100b6 0x17403c80a100fa 0xe457b4085806a) (w 0x2c8a01ccad107d6 0x114c41088c91702 0xf8408b88c70346 0xe402c8a6318b6)) (q (w 0x18a446a8009009e 0xff40428b550c46 0x28403c807d084a 0xe601a805d117a) (w 0x67403cc0af04f9 0x16742ec852305f2 0x2d641338b550ade 0xe4050803715d6))) (q (q (w 0x1e40cf407d806a 0x1764568807d018a 0x2d642ce83e30a46 0xbe401b856f084a) (w 0x2845758b5504ce 0x20a01bc039006a 0x85402e88bd0262 0xbca03cc035006e)) (q (w 0x22f419a807d8012 0x2ba44648b010107 0x2b4402e842700f2 0xd401c8037045e) (w 0x18609d806080f3 0x2364523856b0765 0x2421b804711a6 0x1844108a290fb6)))) (q (q (q (w 0x1cc4563873f0e96 0x2c0402782510106 0x22f40708193021a 0x11e463837d15a2) (w 0x231c41084ff0245 0x11c0ce40619192 0x2324030814d15d2 0x2b4410a805d117a)) (q (w 0x1da42118035045e 0x28403c8421078a 0xf9201ac039006e 0x8041e082510bfa) (w 0x2446088d71466 0x31c201bc04f0ffe 0xcd4013403990fa 0xe141b38b02808f))) (q (q (w 0x18603b803c80bb 0x20203cc4650f79 0x114c12a85ab070a 0xd446187ff00c2) (w 0xa0c2178abc80c3 0x20653d8adf0372 0x2f22041c2a51605 0x13dc3308abb1442)) (q (w 0x23641e385fd0412 0x38c1ea8bc70552 0x21a446587ff0402 0x21646b84530012) (w 0x15b41b681370105 0x2140d1882109fe 0xdfc1c3861d11ae 0x26e44e78a27119e))))))) (q (q (q (q (q (q (w 0x1c0c5638a790986 0x1d5c3a5874f14c2 0x114c43488bf1196 0x2bfa040c0090102) (w 0x2040dc81bb085e 0x26ec4e140818012 0x2a7445e88d116f6 0x1f6c27f842f067e)) (q (w 0x1ffc0d181a71042 0x2e045c188cf0e8a 0x230c26984530102 0x179c4648009006a) (w 0x13c423c84468103 0xf14034816709ea 0x20fc142852b117a 0xe1424485e71652))) (q (q (w 0x840f788d08107 0x33c12a80f315b2 0x295c5608139016a 0xa1458287250136) (w 0x270c22583c501f2 0x9340b389ef110e 0xe143ff85e7030e 0x1aac56d80351186)) (q (w 0x1d2c59384f70a0e 0x1f6c21780830df2 0x1ffc0d181a71042 0x2e045c184b3119e) (w 0xd446188bf1196 0x20446388c90012 0x13bc034840a8043 0x31c0678b0509ea)))) (q (q (q (w 0x59c5a18ad91382 0x1a6c3008312810b 0xf4c2b986930aea 0xdf41bf825b0792) (w 0x1a40d48323069a 0x2d45e1844b019e 0x23444e983650f7a 0x270c397806d010a)) (q (w 0x232c41f88bd02ce 0x12242f38869117e 0x187446b8ac71652 0x6e43a58083119e) (w 0x204463842f0042 0xd446188c90012 0x1541e689d28043 0x1560b38b051386))) (q (q (w 0x23c02a8a210d65 0x20446380210fb6 0x179c46480351182 0xd7c46940218912) (w 0x1ffc5898b8304e2 0x67c06280f915a2 0x230c047868d17da 0x1dc4648009006a)) (q (w 0x10bc03b807c80ab 0x230c01080550fb6 0x2b42036c8c9006a 0x2bec5fb8a5713ce) (w 0x9340368b830ffe 0x612036c0211192 0x4c4565882109fe 0x2be407c819a80fb))))) (q (q (q (q (w 0x23240048bf700fa 0x8403688c700ee 0x66c04d807c8103 0x20403080e1033e) (w 0x2324004806d118e 0x231a010c02100ee 0x295c45e8161067e 0x67c5bc882114aa)) (q (w 0x293c0818bf71596 0x13c4648009049a 0x231c02a87da80c3 0x4f40dc84ff085e) (w 0x2e0c00480351186 0x15646480610ffe 0x6740cd810d14ad 0x20fc3a5805480c3))) (q (q (w 0x2b2c5bc8821117a 0x13c004824d00c2 0x26c5d940558042 0x156010804f00aa) (w 0x85446986cd0fb5 0x2bc42cb8521181a 0x29e439f81dd0e96 0xf3c2a2848d0e86)) (q (w 0x231c5bd84ff11a2 0x2402388bd02ce 0x18a4467848b1192 0x4c400280351186) (w 0x8402781110342 0x10bc19e40618136 0x1ffc51087db1706 0x20840d18151034a)))) (q (q (q (w 0x26c08881a100c2 0x13c35b88d71192 0x15401a88c30042 0x197c2a2813480c3) (w 0x19c19688d1063e 0x2ddc41f88d9117a 0xc643a585fd1432 0x65421788d30372)) (q (w 0x1ffc10087db1706 0x240d181a51596 0x235c24585e71192 0x13c31488cf0d6e) (w 0x15401a88c30042 0x118c4f7405580c2 0x19e27b84ff118e 0x11244638b7b0665))) (q (q (w 0x1d2c594834d078a 0x23c3ed8067041e 0x2b440d0806914aa 0x22f45bc89c300e2) (w 0x18402a8821008e 0x179c010804f0916 0x2401a88c3049a 0x2cac11240219192)) (q (w 0x32401b40478e66 0x295460581a101c2 0x1e44638abb008e 0xa645bf822d11a2) (w 0x934006815f14b2 0x186c56e88c90012 0x188c46783850c4a 0x2f3c01a88c311aa)))))) (q (q (q (q (q (w 0xdbc03240378042 0xcc2c680b1073e 0x178c56881e70052 0x1b34138822b04ca) (w 0x10b43ed88d3160e 0x9342138a55085e 0x188c46480351186 0xdc01088d50c36)) (q (w 0x11342a18b7a8053 0x20841e784ff11a2 0x232c0d081510b52 0x23240048869117e) (w 0x189430d8add11ae 0x235431188cf070a 0x845e780351186 0x2b4404d88c70052))) (q (q (w 0x242544033806e 0x3845888032808f 0x186c56e88c9008e 0x188c46783850c4a) (w 0x2f3c01a88c311aa 0x2b42019c0290042 0xdc5888b050136 0x38425440338066)) (q (w 0x232400480290066 0xe14312861b15ba 0x230c46a8623119e 0xa60108bcf006a) (w 0x2401a805d1185 0x2b7431188cf179e 0x8446a86250c36 0xce01488bd066a)))) (q (q (q (w 0x178c03d81db0acd 0x69c13887ff04ca 0x10b40cf87db11a6 0x9342138a55085e) (w 0xe1430d88d71192 0x230c46a8623119e 0xcd40108bcf006a 0xcc0708029117a)) (q (w 0xcc19a82f28067 0x186c56e8029117a 0x2401088d50c4a 0x2abc60140219192) (w 0x15145c385ed0bfa 0x24353898502ea 0x26343a280590b42 0xc6c646874904fe))) (q (q (w 0x3dc0f6897d171a 0xa60f589150b4e 0x255422985450f2d 0x1a9c0b48943131a) (w 0x18b431385fd0012 0x8ac4c287150e92 0x25f4014822d0442 0x24542d380f703da)) (q (w 0xcac5ba402983d6 0xa60f28029064e 0x1514068844b0f2d 0x2b6411589850e92) (w 0x1e5a019c97d0646 0x151418782bb092e 0x4c418a85c5130a 0x60442e86a70066))))) (q (q (q (q (w 0x250c4c7898d1902 0x2431086270a96 0x2dd415882b50c5a 0x7940ed897118fe) (w 0x7b44be802903d6 0x1a44d489548067 0x91448a858b017a 0xca441b80090482)) (q (w 0x7ac07b885d0d4e 0x19d44c840358066 0x140422983ca806f 0xfdc4978955070a) (w 0x684574894300d2 0x261401b86a70c5a 0xeac4c687450b3a 0x9041948837006a))) (q (q (w 0x7ac48a80330492 0xa44c881ed12fa 0x7ac48a85a68067 0xa401b40338066) (w 0x7ac01980f70d4e 0xce58880428053 0x97c60c824516e9 0x188418040358562)) (q (w 0xa401a40378562 0x11e1e78072806b 0x68404d800112c9 0x263c3158035062a) (w 0x104353803705e2 0x26c35340358cd2 0xa54188874904ce 0xcc014803505b6)))) (q (q (q (w 0xf3c2a283d6806b 0x24bc4be8131130a 0x27c5a281a1142a 0x9fc14a87490136) (w 0x2fa44aa84530066 0x26343168943006a 0xb6a01bc0290c4e 0xd401480371872)) (q (w 0xc5c6118748806f 0x2642019c033052a 0x25540318877059e 0x59c25c809b106e) (w 0xc744c780f702a2 0xb7402086211022 0xdc116803305b6 0x25c4353862d1286))) (q (q (w 0xd40148627131a 0x1d2014c00908e6 0x42c087874901ee 0x1a9c14b40338052) (w 0x1a9c15d403590ba 0xc8c098885d0012 0xce01480e10066 0x1a404a80090069)) (q (w 0xcc16982670036 0x6e01480e1122a 0x6c1158a8b0085 0x1eda00dc029122a) (w 0x10b415c4029865a 0x109c1be84a88067 0xde1358790806b 0x252a027cb5312c1)))))))) (q (q (q (q (q (q (q (w 0x1564b389390a4a 0x2ae2012c3850049 0x16656b846d0672 0x13e4b3804f00a9) (w 0x15604b822b04cd 0x147202ec1591319 0x2445580590d12 0x1672030c8a705ce)) (q (w 0x10c41404065845a 0x8145d881d880cf 0x5445e9881e80db 0x1c619a889f0262) (w 0x1c4039c62114d5 0x59c454862d114e 0x21a038c335113e 0x1ff402d88a9133e))) (q (q (w 0x40443588a7009a 0x68451b80e1021e 0xc7c18e8295008a 0xcd444f866900e2) (w 0xc1a026c8a5116e 0x52030c06101c2 0x27431580778c42 0x1e633481010342)) (q (w 0x22dc03c862d00c1 0x18619a889f065a 0x18b4060886b060d 0x22e203cc335113e) (w 0x68404e86210002 0x22a403c81010c56 0x227c196866900c2 0x22940268071066a)))) (q (q (q (w 0x13631388ab116e 0x229c45c80ed068d 0x22c43168621140e 0x22dc45d85010cd2) (w 0x22a40a8881f0c4e 0x227c44e813102ce 0x2274315800b066a 0x11b402c8c6c80c3)) (q (w 0x179c06088a90cd2 0x38445d8335113e 0x22744358113114e 0x2038c89d17e2) (w 0x11b431088b90c56 0x19a403881a1013a 0x81c0224071913a 0x40462d81a1013a))) (q (q (w 0x1340308071055e 0x227c44e88a51146 0xce419b800b066a 0x1474401856c808b) (w 0x13633484b708a6 0x11419b80210015 0x1c61568a1480c3 0x2f4403cc05b15e5)) (q (w 0x58c11580ac80f7 0x8ac5d2805480fb 0x2ebc0308c5d02c6 0x156022800b0142) (w 0x2845d7807918b9 0xbf401a81f080f3 0x21545ef80790cd2 0x44c080805511ca))))) (q (q (q (q (w 0x2c030833501c2 0x140284035808a 0x73c2ec827c80ab 0x1da404682a10b36) (w 0x31a413280f51842 0x400381eb0f86 0x189c310854b11e6 0x1040d1862b00aa)) (q (w 0x67c5748669066a 0x16c447740558142 0x23d41748663032a 0x13431084fd11e6) (w 0x3d4475862711e2 0x2eac47181eb0c56 0x5340a9817d02f6 0x1540d78801029e))) (q (q (w 0x67c5748baf10aa 0xcd43ee88e50142 0xc5c634404d8c5a 0x6bc0f5809f0082) (w 0x2c440af81511756 0xd4574819f009a 0x2c0508baf00c2 0x2d140284035808a)) (q (w 0x2bc132404d80ae 0x1ec5a281ed068a 0x44c62e804d14a2 0x1360508baf021e) (w 0x1461d280af0a91 0x238c507862d17bd 0x70459b8c171046 0x156098833503d6)))) (q (q (q (w 0xcd460b8621002d 0x29e40f940798cd2 0x13cc0dd874b0806 0xacc15880710e2a) (w 0x234569830102e6 0x19a463486270c42 0x2ba41e280550262 0x1ee0038baf0142)) (q (w 0x20626d83df02e5 0x252c4b38ad31359 0xc5c03d86211272 0x4c404081670c4e) (w 0x15403c800704ce 0x2ebc0508ae9078a 0x2ba41be80790732 0x9c40f88b590c56))) (q (q (w 0x9e45868269015e 0x2840cf8051034a 0x1465d7804d15d2 0x1541e2862d17a1) (w 0x14413281ed03d6 0x2ba413c819f034a 0x2ebc0508035009a 0xd603080450016)) (q (w 0x242427b85a3003d 0x12e443b89350cc2 0x201415985451266 0x104031892b0c42) (w 0x31a4315845305ba 0x85418b83151262 0x20a40f582670c4e 0x57c0a889231756)))))) (q (q (q (q (q (w 0x24a447c813102ce 0x1c4496862d1242 0x114030833511be 0x2c0d080350016) (w 0x24cc0008aaa803f 0x7c04d862b0c42 0x2c01a824d0cd2 0x2c5888061008a)) (q (w 0xcd401a88df008a 0x42c03e8b4a803f 0xd446f801f021e 0xcd4005804500c2) (w 0x2c0c386a68017 0x7e25a81ba8017 0x68201ac42d0f15 0x13604d8045821e))) (q (q (w 0x58c084405182ce 0x18609682d480ab 0x2a03cc7d70015 0x19e4000407b824e) (w 0x1f633783d48003 0x2a040c62f0015 0x306c005408398a6 0x21e0b183f4810b)) (q (w 0xe9a000c6310001 0x5ac5ff408b8cfa 0x21e04a8086811b 0x177203ac16b00e9) (w 0x16cc01785e1173e 0xa4a017c11517ca 0xda048cc71153e 0xe140d4403784de)))) (q (q (q (w 0x25e0d288848127 0x2662788bcd09e9 0x2764d38adf0125 0x27e1c285450de1) (w 0x29e1f883f90b21 0x2ae0fe81f90ac9 0x2be476854511d5 0x2c62d8890d0229)) (q (w 0xa9c059c0b914d1 0xb6c31382a0816b 0x42c0878766816f 0x2ee21e89608173) (w 0x207c3fe80a51171 0x2f619c8bf0814b 0x18ac05fc0211389 0x1a9a060c3370d4e))) (q (q (w 0x6fa05fc337017e 0x12941718a150136 0xf440a540c395b2 0xdb42b680e301d2) (w 0x164062c4530a3a 0xcd431388b708da 0x5dc0c3800b0cd2 0xabc3fe88651142)) (q (w 0xce44538a2f02a2 0x2be404d8a9480b3 0x26c44440c7833a 0x21544e788f08193) (w 0x18843168627142e 0x10bc107874b158e 0x1f740d188e509fa 0x2c3348097033e))))) (q (q (q (q (w 0x53c54a810f0136 0x25e353814d066a 0x682066c0451529 0xcd435380cd0216) (w 0x146c10740cd812e 0x2c33484fd085e 0x1f74316885511ca 0x1a9c0668069011e)) (q (w 0x288419a80c111d6 0x14a45ef803a819b 0x215400582af161e 0x33419a88e50852) (w 0xcd44758a21012e 0x13a01dc0c10d4e 0x18840618ad3002a 0xc8c070827f05a6))) (q (q (w 0x8ac1d582af161e 0x54433480050022 0x12dc06240158c5a 0x26c3348076809f) (w 0x30401d81510342 0x188456940778d4e 0x258c49c89670922 0x1d140348b7b00ee)) (q (w 0x2c20686270342 0x134c06080150c5a 0x1a9c01d8151055e 0x27dc27e8a9280ef) (w 0xe143c4871f079e 0x1e0c2348b7b0c4e 0x1dc070810b021e 0xec00a800b081a)))) (q (q (q (w 0x5626986a70182 0x1a9c03bc3370041 0x13c313897e812f 0x19a419a896109fa) (w 0x24fc35381870016 0x2034060888b1216 0x25c3168015055e 0x1a9c0bb803b02a2)) (q (w 0x2c944fc40158182 0x2ac1a9403b80f2 0x27d45c38179051a 0x1d0c3a087030d6a) (w 0x82415b823d0e8e 0x140419b866905d6 0x114c00583cf0a8a 0x2dec31387890e3e))) (q (q (w 0x11a40b681b10ab2 0x1034269870d0f06 0x43c08580c10016 0xb4c12e404f8d4e) (w 0x8ac0b185a70646 0x1a9c0878011012a 0x4402780b88023 0x4600a864b0d4e)) (q (w 0xf3c3ca871b0411 0x1c7c3c4835108a6 0x9fc14a870d14a6 0xb6c12d81a0809f) (w 0x13c191879b1762 0x134c313874516f6 0x1a9c316800b081a 0x1e04310877e809f))))))) (q (q (q (q (q (q (w 0x57c52986270e3e 0x54060804f0262 0x4432586a70c5a 0x114c4c3404f8a02) (w 0x2b8c24682031782 0xd4c37c86fb14f2 0x19a416d862105ba 0x7ac313862d0016)) (q (w 0x4c4353809b00e2 0x1e418b826680f3 0x13c04d81eb0a02 0x68432586a70022) (w 0x44353804f0136 0x134c279803a809f 0x114c1c2864b0d4e 0x2dec41a800b079e))) (q (q (w 0x134c31387451072 0x18b44158b11081a 0xee00588330d4e 0x17c402486070165) (w 0xa4c63882550bd6 0x1c9c0ee8ac1170e 0x151413687430e82 0x20e441a8453079e)) (q (w 0x6404d862700e2 0xe1401d813100aa 0x20cc40d88251056 0x18b40088b11009e) (w 0xcdc353800b066a 0x1a9c01080150182 0x18844794011866e 0x189c47885ff0077)))) (q (q (q (w 0x13e19a80111442 0x23cc42a801f11c9 0x1efc53086210c5a 0x2884334804f0ca2) (w 0x44269833518c2 0x29fc0634011802a 0x1e0431088b8802b 0x18b462b88a70262)) (q (w 0x1a9c31388b7103e 0x13e0088339005a 0x114c02ac62d114d 0xe04034828080f3) (w 0x4c409b83c70342 0x181403c82030412 0x29e457182c70ca2 0x83c3a5874d1652))) (q (q (w 0x69c23687d9085e 0x40431388b7009e 0xb4353800b0cd2 0x219445680c11162) (w 0x4419c881f0a02 0x188450e80a4809f 0xce4027802d066e 0x2f4016404f8022)) (q (w 0x13e008804f0672 0x15619c80550059 0x16400884fd08d9 0xb402780550912) (w 0x4635383390022 0x25a2027c6ef13e1 0x1cac2954017802e 0x37c4bf894505ba))))) (q (q (q (q (w 0xcdc46a862b0c5a 0x24c438f87f3004e 0x28404d8095011e 0x169a02ac00900d2) (w 0xcdc46a80451232 0xba425c8080808b 0x2a2c02a81a080b3 0x17419b807511aa)) (q (w 0x23c419185c71232 0x26540088957066a 0x154031405d8d4e 0x8ac0f28a8b05b6) (w 0xce419b88b711aa 0x17408281d90d4e 0x25cc18e83230482 0x15619a88f11232))) (q (q (w 0x23542d3809b0089 0x1a9c19c8337116e 0x17619a88f11232 0x1e604d80950e3d) (w 0x25fc4c980591025 0x2d1407081010c42 0xa544a280790342 0x22dc18888d50c5a)) (q (w 0x23c419c805d066e 0x1563538055066a 0x235438f80791495 0xce419b8163116e) (w 0x23c406583170d4e 0x17602a8059866a 0x265403882cf00c5 0x4408781eb18d2)))) (q (q (q (w 0x23544ab871f00f2 0x59c0b1815f116e 0x25cc3538339066e 0x1542e3833511e2) (w 0x2e6c161405580ba 0x2f0c1208bb104b2 0x1ef44e9832301be 0x444ab849900ea)) (q (w 0x18b4005840d132a 0x2634353833711aa 0xce445b8ad900aa 0x259a02ec33511e2) (w 0x188404d89930002 0xc8c0438a8b0342 0x25cc315805d020a 0x1a9c19b88d51232))) (q (q (w 0xce445b833511e2 0xae27b802a80bb 0xf3c33085a30b2a 0x85418a82b31212) (w 0x1c41338063130e 0x31740f58c69132a 0x255c03c871f0022 0x4c40b3816302be)) (q (w 0xcdc45b88d500ba 0x2c48c89730672 0x176353833511e2 0xc44131405980b2) (w 0xa3c03c8037008a 0xcd44788973052a 0x263402c805d0d4e 0x22da01bca4d00aa)))))) (q (q (q (q (q (w 0x1eec01bc0370672 0x1c0c01b834e808b 0x201bc009008a 0x19a022c1eb03da) (w 0xc446b404f809e 0x10a02cc3ab00ab 0x1c02c89c1009a 0xa5402a4059863e)) (q (w 0x1a9a02ac0590efe 0x25dc02a8b17010e 0x156191800908e6 0x1ba02cc08f0341) (w 0x28f400b405d8136 0x14340c540178012 0xac40ec8211002e 0x15412c825b174e))) (q (q (w 0x42c020862b0512 0x1dfc19b88d701be 0x1a9c04d809500ba 0x11cc00bc91d12ee) (w 0x2344e940558012 0x19e00888f480bb 0xd4a01bc627006d 0x2431c406f8012)) (q (w 0x1e6004863a80eb 0x16a2040c5e70e89 0x179c58f40878012 0x25e2f389d2811b) (w 0x26200fc009003d 0x2402740998bce 0x13e2f3805c8013 0xc7424782ef0315)))) (q (q (q (w 0x42c14a815f0052 0xa604d80951526 0x15202ec23d0769 0x22a2011c02305c2) (w 0x15645d82e70022 0x19e19a806711c5 0x12d400f8adf144d 0x1b2c4e7401f89fe)) (q (w 0xfc2f5800b0f2a 0xfe22988eb015e 0x1d2043c42d010d 0xa9c53440758bfa) (w 0xb6315802c8143 0x10543c483cf1695 0x296098815f1616 0x187401083370045))) (q (q (w 0x1dc01340218c56 0x2a52011c02d0c56 0x11a016c16102ca 0x43c028894f1906) (w 0x25dc576896f0002 0x188431680650bf2 0x1f0435380370c56 0xcd400588e91862)) (q (w 0x154c0eb895f004e 0x1462ab81d503a2 0x14400740138026 0x1960288c14801f) (w 0x1b2031c05100c5 0x144017406d80a2 0xd5c01e81a8805f 0x188448d403d86b6))))) (q (q (q (q (w 0xc445f8051896a 0x8b42cb890e80ef 0x1f7c0ee86cd042a 0x21c21787351226) (w 0x23ec03b8b2d0352 0xce446d88a10c5a 0xd641ab83350016 0xc445f835b06ba)) (q (w 0xc445f8051007a 0xf431688fa807b 0x10c4818031117e 0x6e00d88ee8063) (w 0x1e6201ec0890341 0x722021c1510346 0x22f200dc3350036 0x14619b83350c42))) (q (q (w 0x1a9c00a80c90059 0x28bc19b8335117a 0x22600088e480ef 0x43c54a8057168a) (w 0x54479819f0216 0xcd45178337117a 0x18ac04440158d4e 0x22f451780150136)) (q (w 0xcd447986a7066e 0x31c4300805c802b 0x2bc01f88810ac6 0x27d41c2886d11da) (w 0x114c049873503ba 0xc419a88eb0016 0x15e05882bc807f 0x24c39a8b670069)))) (q (q (q (w 0x14400a40358016 0xfc053845480bb 0xa8c02b88ed015e 0x28bc2068879137a) (w 0x134c03383850102 0x273c39a81dd0e4e 0x18c419a88eb0016 0x6c04e88e4807f)) (q (w 0x114c19b88bd007e 0xec19a88eb0016 0xfe19a8337117a 0x23c0aa80450075) (w 0x1d2c584842f0fba 0xcdc45e800b158e 0xee51786a7066a 0x55402c81eb0059))) (q (q (w 0xcd445e86a7011e 0x6ba016ca2f066e 0xc0a986a90e22 0x1ac034801d0342) (w 0x38401687dd00f6 0xec0d4825108ae 0x21b40c3833711ca 0x2c19a88eb070a)) (q (w 0x262016c0310d4e 0x238a01dc26700b6 0x6ba016c335005a 0x1fc07980a90232) (w 0x68435186a902a6 0x74025868b0006 0x21c22b806901c2 0x239404e808b0106))))))))) (q (q (q (q (q (q (w 0xfc471802d0036 0x61c19c800b070a 0x21b419b88bd0d4e 0xc419a88eb00ba) (w 0xfe19a87f68007 0x174442a80030c42 0xdc19a8337117a 0x18ac19b8335117a)) (q (w 0xe19b8335117a 0xcdc19a862b1179 0x2540b2803a808b 0xc0f286a7001a) (w 0x28bc19b8335117a 0x1a400487dc801b 0x2dc0b081a100b2 0x6c2bb800d032e))) (q (q (w 0xfc1c288e3005a 0xdc00a885508a6 0x2374353800b0c5a 0x22f400181e5039e) (w 0x23cc4758a2f066e 0xcc472400d866a 0x238c03b802d0036 0x23cc475800b08a6)) (q (w 0xbbc50b880105ba 0xcd40018337117a 0xdc00682fb10aa 0xcd445e804500a2) (w 0xd4472400d866e 0x23cc3168855007e 0x6c02288eb00a2 0x3419b8335117a)))) (q (q (q (w 0x134c0178066801b 0x152c42a803f005a 0xdc3168051002a 0x73c005840d008a) (w 0x166426b81cd0472 0x22f40018a2f001a 0x1a9a001c335066e 0x31c2006c003160a)) (q (w 0x5639a88a903ba 0x14016c0011155 0xce431088b90c56 0x1a403d88aa800b) (w 0xe1401e81a10fb2 0x2c458862d114e 0x139c353886b0c56 0xce419b8a1d000a))) (q (q (w 0x1e9403a8660805f 0x2a3418a8ac709ee 0x1544548065011a 0xba4017813102ce) (w 0x1a9c2068ad7143a 0x229c1c28003066e 0x2c31588b10c5a 0xce401b86211172)) (q (w 0x7c455402f800a 0x7e19c88a9103e 0x15400f832d0085 0xce445180030d4e) (w 0x281c03d846c803f 0x1f6400f8b0500d2 0xe14001802f1402 0x18ac458862d114e))))) (q (q (q (q (w 0xdc31088b90016 0x139c19c86a710d6 0x13c582401f800a 0x1a9c005840d02ce) (w 0x281c023402f8006 0x7c459802f1152 0xdc310800510d6 0x18b445386a70016)) (q (w 0x1631583391162 0x1c310802d1171 0x163158339000a 0x188400b80011525) (w 0xc06f8b110c56 0x1e00286a70136 0xc133831705b5 0x1a9c00381a1000a))) (q (q (w 0xc3538007055a 0x151401c4007800a 0x25c3c489010696 0x5bc234870d159a) (w 0x2b6405682150456 0x18b4315800b081a 0x384001800501be 0xdc3538101021e)) (q (w 0x7e00382d70c42 0xe8c33b83cf0f11 0x2c2c234870d159a 0x7c098816302ce) (w 0x43c08080370c42 0x18ac00280df000e 0xc353800b081a 0x12407180a0800b)))) (q (q (q (w 0x9541a885eb003a 0x2b045c3829318e2 0x1d0c3a0872703ba 0x29422983cf0a8a) (w 0x2c2c0d882ff0f12 0x58c19b840d066a 0xe14353800302be 0x2d2003c0310016)) (q (w 0xd4414985eb0092 0xcd41e7854518e2 0x114c0058385066e 0x18844c4401d8062) (w 0x1402082fb18c6 0x7745c3801c803f 0x6cc3a187410e4e 0xe141e78085082a))) (q (q (w 0x258a00ec4530016 0x7441a801f17a6 0x1c00c81510262 0x58c2ad808116f6) (w 0x103400186a702ce 0x7600280410016 0xf3c41a84ff12c5 0x1cc439f826d0406)) (q (w 0x4c4229801d004a 0x156c0408b7b02a2 0xc353816702c6 0xfea00ec00b081a) (w 0xf4c16c80a70b5a 0x1a1c36181c500be 0x3541d681e30d92 0x158c0ff80d701b2)))))) (q (q (q (q (q (w 0x77408e811b0ad2 0x2b04357872713ea 0xcdc1a587390e6a 0x2c1c2855b0672) (w 0x2f5a00fc0310a8a 0x1402088090972 0x9600186a702ce 0xb600282dd00dd)) (q (w 0xf4c14980490b2d 0x7ec0f186c90d0e 0x268c5bb85690ac6 0x38c01686f91652) (w 0x254c2a28025003e 0x21fc4a6882d1012 0x2dec0038019003a 0xce419b840d0102))) (q (q (w 0x58c002804105ba 0x1a9c001815102ce 0xc400583850ab6 0x2f4c4554007806e) (w 0x207c01b80730672 0x4c419c80071152 0x1a9c001815102ce 0xce401188b0800f)) (q (w 0x258200cc0070d4e 0x254441983cf141e 0x26c038862b12f6 0x59c098800b021e) (w 0x76353800302a2 0xc0af8163184d 0x18ac05d401f8d4e 0x10400c801f003a)))) (q (q (q (w 0x31c2003c007000a 0xacc10a86610056 0x2c0318267064e 0x250449f85450006) (w 0x1c431580371292 0x24dc04d81eb0022 0x1c4538a5308d2 0x4c40b1816702be)) (q (w 0x1a9c17d80030672 0x1343534007800a 0x449c4011800e 0x229c008855b1882) (w 0x24fc00282fb0672 0x6600282fb0c56 0x2a2400ec3cf0121 0xd8c2a283850f7a))) (q (q (w 0x10340de87890e1a 0x85400c80070016 0x7600e800a803f 0x109c21885e30035) (w 0x2c3f78c63081e 0x64002804105f6 0x8c2a2801c8047 0x8e0058019070a)) (q (w 0x2600585770011 0x178c2d184270145 0x1514004801b0bbe 0x641c289530fce) (w 0x28f2011c0230016 0x1400186a70052 0x1d843658092804b 0x1fbc3e8809f0972))))) (q (q (q (q (w 0x112c012801b0012 0x10341c280230f7a 0x1a400c80410016 0x188400b8001011e) (w 0x4c10880110042 0x1c00186a71762 0x5c0008961000a 0x964010801f0c42)) (q (w 0x4410a86a700d2 0xc116822b0442 0x2ec40014001806e 0x40318007000a) (w 0x52000c0050006 0xdc006808d0a8a 0x22c400c800b081a 0x12e431582d10672))) (q (q (w 0x10456b82150032 0xc11888b3000a 0x3a004c0010672 0x2445c82f105da) (w 0x140018339044e 0x21ac0d040098002 0x1c35383390012 0x15dc03c40098002)) (q (w 0xe44563801b0f4a 0x2c2068055011a 0x22c400c800505ba 0x22c455400d8672) (w 0xc32007c3390016 0xa4c04983c50896 0x1f43d28b29158e 0x3c00d83911176)))) (q (q (q (w 0x82c10888b9001a 0x1a9c11487c105e2 0x140208ad705ba 0x22c41c28003006e) (w 0x3600580190672 0x745d3804f1151 0x22cc11b85450482 0x85400282fb081a)) (q (w 0x24029803700d2 0x1c00180010672 0x2e0058019070a 0x1f0425c82f11171) (w 0x22c40058229001a 0x10456b80190006 0xce40048069000a 0xc3158bb10002))) (q (q (w 0xa000c007000a 0x416540098646 0x600380050006 0x1a9c0088c370381) (w 0x1400082cd0592 0xc72005c0070006 0x1c001833900c2 0x1400082c9040a)) (q (w 0x904036400d8016 0x2400680550932 0x1c00082c90016 0xc19c86a7000a) (w 0x27017e 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h16 h24 h30 h32 h55 h59 h61 h111 h112 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u95 := (R u127 (R u123 Z3259 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1908857 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3924,(R u1 Z14 1),(R u1 Z14 1)⟩,(R Z995 u24 24),(R u98 Z1937 98),Z2968⟩,⟨⟨Z323,Z3998,Z323,Z323⟩,Z1236,(R u98 Z2160 98),(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z544,Z4084,Z544,Z544⟩,(R Z1446 u96 96),Z2339,Z3618⟩,⟨⟨Z711,Z4156,Z711,Z711⟩,Z1752,Z2678,Z3826⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3944,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1051,(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z346,Z4020,Z346,Z346⟩,Z1286,(R Z2196 u59 59),Z3341⟩,⟨⟨Z603,Z4103,Z603,Z603⟩,(R Z1498 u125 125),(R u63 Z2390 63),Z3680⟩,⟨(R (R Z776 u95 95) u111 111),Z1799,(R (R Z2752 u119 119) u125 125),Z3849⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3962,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1107 82),Z2053,(R u123 Z3105 123)⟩,⟨⟨(R u65 Z437 65),Z4037,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1363 u59 59),Z2242,Z3467⟩,⟨⟨Z632,Z4119,Z632,Z632⟩,(R u63 Z1569 63),(R Z2461 u16 16),Z3737⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1841 98),Z2802,Z3879⟩⟩,⟨⟨⟨Z275,Z3979,Z275,Z275⟩,(R Z1178 u119 119),Z2097,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z512,Z4054,Z512,Z512⟩,(R u32 Z1401 32),(R Z2301 u61 61),Z3572⟩,⟨⟨Z657,(R Z4135 u112 112),Z657,Z657⟩,(R u98 (R u65 Z1692 65) 98),Z2610,Z3791⟩,⟨Z935,Z1893,(R (R Z2909 u119 119) u128 128),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3930,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1000 82),(R u98 Z1948 98),Z2991⟩,⟨⟨Z331,Z4004,Z331,Z331⟩,Z1251,Z2170,Z3320⟩,⟨⟨Z548,Z4090,Z548,Z548⟩,(R (R Z1470 u30 30) u61 61),Z2345,Z3633⟩,⟨⟨Z735,Z4160,Z735,Z735⟩,Z1765,Z2692,Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3949,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1058,Z2016,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z353,Z4024,Z353,Z353⟩,(R u18 Z1308 18),(R u123 Z2212 123),Z3427⟩,⟨⟨Z614,Z4107,Z614,Z614⟩,Z1534,(R u63 Z2398 63),Z3686⟩,⟨(R (R Z826 u96 96) u112 112),(R u34 Z1810 34),Z2761,Z3860⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3967,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1120 82),(R Z2063 u112 112),(R Z3123 u128 128)⟩,⟨⟨(R u65 Z447 65),(R Z4041 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1369,Z2257,Z3500⟩,⟨⟨Z638,Z4123,Z638,Z638⟩,(R u32 (R (R (R Z1627 u16 16) u24 24) u30 30) 32),Z2538,Z3756⟩,⟨(R u82 Z902 82),Z1855,Z2871,Z3883⟩⟩,⟨⟨⟨Z300,Z3983,Z300,Z300⟩,Z1211,Z2115,(R u63 Z3236 63)⟩,⟨⟨Z521,Z4058,Z521,Z521⟩,(R u32 Z1413 32),Z2311,Z3578⟩,⟨⟨Z663,(R Z4139 u112 112),Z663,Z663⟩,(R u98 Z1730 98),(R (R Z2620 u55 55) u59 59),Z3799⟩,⟨Z950,Z1901,Z2920,(R Z3909 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3936,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1011 82),(R Z1981 u55 55),Z3004⟩,⟨⟨Z335,Z4010,Z335,Z335⟩,Z1267,Z2177,Z3325⟩,⟨⟨Z556,Z4094,Z556,Z556⟩,Z1478,Z2364,Z3641⟩,⟨⟨(R Z749 u16 16),Z4164,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1777,(R (R Z2721 u55 55) u61 61),Z3837⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3954,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1069,Z2021,Z3071⟩,⟨⟨Z402,Z4028,Z402,Z402⟩,(R u82 Z1325 82),Z2224,Z3445⟩,⟨⟨Z618,Z4111,Z618,Z618⟩,(R Z1547 u96 96),Z2436,Z3718⟩,⟨Z830,(R u98 Z1827 98),Z2781,Z3866⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3971,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1153 u24 24) u55 55),Z2070,(R (R Z3200 u30 30) u61 61)⟩,⟨⟨Z455,Z4045,Z455,Z455⟩,(R u123 Z1377 123),(R Z2275 u112 112),Z3539⟩,⟨⟨Z647,Z4127,Z647,Z647⟩,(R u32 (R (R Z1631 u16 16) u24 24) 32),(R u34 (R u18 Z2561 18) 34),Z3761⟩,⟨(R u82 Z909 82),Z1867,(R (R Z2884 u24 24) u55 55),Z3895⟩⟩,⟨⟨⟨Z309,Z3990,Z309,Z309⟩,Z1218,(R u34 Z2125 34),(R u63 Z3266 63)⟩,⟨⟨Z531,Z4062,Z531,Z531⟩,Z1429,(R (R Z2326 u111 111) u125 125),Z3594⟩,⟨⟨Z668,Z4146,Z668,Z668⟩,(R u98 Z1736 98),(R u123 Z2640 123),Z3805⟩,⟨Z965,(R u34 Z1906 34),(R (R Z2938 u59 59) u61 61),Z3914⟩⟩⟩,⟨⟨⟨⟨Z88,Z3940,Z88,Z88⟩,Z1032,Z1985,Z3017⟩,⟨⟨Z342,Z4014,Z342,Z342⟩,Z1280,Z2188,Z3333⟩,⟨⟨Z565,Z4098,Z565,Z565⟩,(R Z1494 u95 95),(R Z2377 u112 112),Z3651⟩,⟨(R Z771 u95 95),Z1790,Z2736,Z3843⟩⟩,⟨⟨⟨Z139,Z3958,Z139,Z139⟩,Z1074,Z2040,(R Z3094 u59 59)⟩,⟨⟨(R u1 Z420 1),Z4032,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1337,Z2233,Z3462⟩,⟨⟨Z626,(R Z4115 u112 112),Z626,Z626⟩,(R u63 (R u32 Z1562 32) 63),Z2456,Z3724⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),Z2793,Z3875⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3975,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1158,Z2083,Z3222⟩,⟨⟨Z472,Z4049,Z472,Z472⟩,(R u123 Z1387 123),Z2283,Z3553⟩,⟨⟨Z652,Z4131,Z652,Z652⟩,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2587 82) 98),Z3784⟩,⟨(R u82 (R Z916 u66 66) 82),Z1880,Z2901,Z3900⟩⟩,⟨⟨⟨Z316,Z3994,Z316,Z316⟩,(R Z1232 u96 96),(R u98 Z2148 98),(R u63 Z3270 63)⟩,⟨⟨Z539,Z4080,Z539,Z539⟩,(R Z1442 u96 96),Z2330,Z3614⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4152,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u98 Z1742 98),Z2654,Z3810⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),(R u123 Z2954 123),Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3927,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z997 82),(R u98 Z1938 98),Z2969⟩,⟨⟨Z328,(R Z3999 u112 112),Z328,Z328⟩,Z1239,(R u98 Z2161 98),Z3317⟩,⟨⟨Z545,(R Z4085 u112 112),Z545,Z545⟩,Z1447,Z2341,Z3619⟩,⟨⟨Z713,Z4157,Z713,Z713⟩,Z1754,Z2683,Z3827⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3945,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1052,(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z347,Z4021,Z347,Z347⟩,Z1288,(R u123 Z2199 123),Z3385⟩,⟨⟨Z608,Z4104,Z608,Z608⟩,(R (R Z1499 u95 95) u125 125),(R u63 Z2392 63),Z3682⟩,⟨Z804,(R u34 Z1800 34),Z2753,Z3854⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3963,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1109 82),Z2056,(R u123 Z3106 123)⟩,⟨⟨(R u65 Z441 65),Z4038,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1364 u59 59),Z2245,Z3488⟩,⟨⟨Z633,Z4120,Z633,Z633⟩,(R u63 Z1571 63),Z2488,Z3738⟩,⟨(R u18 Z890 18),Z1850,Z2804,Z3880⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3980,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1179 u95 95) u119 119),Z2103,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z516,Z4055,Z516,Z516⟩,Z1404,(R Z2302 u61 61),Z3574⟩,⟨⟨Z658,(R Z4136 u112 112),Z658,Z658⟩,(R u98 (R u65 Z1694 65) 98),(R (R Z2615 u55 55) u59 59),Z3793⟩,⟨Z938,Z1894,(R (R Z2910 u119 119) u128 128),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3931 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1007 82),(R u98 Z1950 98),Z2992⟩,⟨⟨Z332,Z4005,Z332,Z332⟩,Z1254,Z2171,Z3321⟩,⟨⟨Z550,Z4091,Z550,Z550⟩,(R (R Z1471 u30 30) u61 61),Z2361,Z3635⟩,⟨⟨(R Z745 u16 16),Z4161,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1766,Z2695,Z3831⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3950,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1063,Z2018,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z387,(R Z4025 u112 112),Z387,Z387⟩,(R u82 Z1316 82),(R u123 Z2216 123),Z3430⟩,⟨⟨Z615,Z4108,Z615,Z615⟩,Z1535,(R u63 Z2399 63),Z3688⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 Z1813 34),Z2762,Z3861⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3968,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1121 82),Z2064,Z3177⟩,⟨⟨(R u65 Z449 65),Z4042,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u123 Z1371 123),Z2258,Z3510⟩,⟨⟨Z639,(R Z4124 u112 112),Z639,Z639⟩,(R u32 (R (R Z1628 u24 24) u30 30) 32),Z2539,Z3758⟩,⟨(R u82 Z903 82),Z1860,(R Z2880 u55 55),Z3884⟩⟩,⟨⟨⟨Z304,Z3984,Z304,Z304⟩,Z1212,Z2117,(R u63 Z3246 63)⟩,⟨⟨Z522,Z4059,Z522,Z522⟩,Z1423,Z2320,Z3589⟩,⟨⟨Z664,(R Z4140 u112 112),Z664,Z664⟩,(R u98 Z1731 98),(R u123 Z2628 123),Z3800⟩,⟨Z960,Z1903,(R (R Z2933 u59 59) u61 61),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3937,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1021,(R Z1982 u55 55),Z3010⟩,⟨⟨Z336,Z4011,Z336,Z336⟩,Z1268,Z2181,Z3327⟩,⟨⟨Z557,Z4095,Z557,Z557⟩,Z1479,Z2365,Z3642⟩,⟨⟨Z751,Z4165,Z751,Z751⟩,Z1778,(R (R Z2722 u55 55) u61 61),Z3839⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3955,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1070,Z2025,Z3085⟩,⟨⟨Z404,Z4029,Z404,Z404⟩,(R u82 Z1329 82),Z2228,Z3452⟩,⟨⟨Z621,Z4112,Z621,Z621⟩,(R Z1552 u96 96),Z2437,Z3719⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),Z2782,Z3868⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3972 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1154 u24 24) u55 55),Z2076,(R (R Z3201 u30 30) u61 61)⟩,⟨⟨Z459,Z4046,Z459,Z459⟩,Z1381,Z2276,Z3540⟩,⟨⟨Z648,Z4128,Z648,Z648⟩,(R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32),(R u98 (R u82 Z2577 82) 98),Z3762⟩,⟨(R u82 Z910 82),Z1868,(R Z2885 u24 24),Z3896⟩⟩,⟨⟨⟨Z310,Z3991,Z310,Z310⟩,Z1224,(R u34 Z2128 34),(R u63 Z3267 63)⟩,⟨⟨Z533,Z4063,Z533,Z533⟩,Z1430,(R Z2327 u125 125),Z3595⟩,⟨⟨Z669,Z4148,Z669,Z669⟩,(R u98 Z1737 98),(R Z2643 u119 119),Z3806⟩,⟨Z966,(R u34 Z1910 34),(R u123 Z2941 123),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3941,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1038,Z1988,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z343,Z4016,Z343,Z343⟩,Z1282,(R Z2191 u59 59),Z3335⟩,⟨⟨(R Z588 u16 16),Z4099,(R Z588 u16 16),(R Z588 u16 16)⟩,(R (R Z1495 u95 95) u125 125),(R Z2381 u112 112),Z3661⟩,⟨(R (R Z773 u95 95) u111 111),Z1791,(R (R Z2747 u119 119) u125 125),Z3845⟩⟩,⟨⟨⟨Z141,Z3959,Z141,Z141⟩,Z1075,Z2043,(R Z3096 u59 59)⟩,⟨⟨(R u1 Z421 1),Z4033,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1341,Z2235,Z3463⟩,⟨⟨Z628,Z4116,Z628,Z628⟩,(R u63 (R u32 Z1563 32) 63),(R Z2458 u16 16),Z3726⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1838 98),Z2794,Z3876⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3976,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1167,Z2086,Z3223⟩,⟨⟨Z489,Z4051,Z489,Z489⟩,(R Z1388 u95 95),(R Z2297 u61 61),Z3559⟩,⟨⟨Z653,Z4132,Z653,Z653⟩,(R u34 (R u1 Z1668 1) 34),Z2594,Z3786⟩,⟨Z917,Z1881,Z2904,Z3901⟩⟩,⟨⟨⟨Z317,Z3995,Z317,Z317⟩,(R Z1233 u96 96),(R u98 Z2151 98),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z541,Z4081,Z541,Z541⟩,(R Z1443 u96 96),Z2331,Z3615⟩,⟨⟨Z700,Z4153,Z700,Z700⟩,(R u98 (R Z1745 u66 66) 98),Z2655,Z3813⟩,⟨(R u18 Z974 18),Z1929,(R Z2963 u125 125),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3928,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z998 82),(R u98 Z1942 98),Z2971⟩,⟨⟨Z329,(R Z4000 u112 112),Z329,Z329⟩,Z1247,(R u98 Z2163 98),Z3318⟩,⟨⟨Z546,(R Z4086 u112 112),Z546,Z546⟩,Z1464,Z2342,Z3620⟩,⟨⟨Z722,Z4158,Z722,Z722⟩,Z1763,Z2690,Z3828⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3947,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1053,(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z349,Z4022,Z349,Z349⟩,(R u18 Z1290 18),(R u123 Z2204 123),Z3422⟩,⟨⟨Z610,(R Z4105 u112 112),Z610,Z610⟩,Z1532,(R u63 Z2394 63),Z3683⟩,⟨Z805,(R u34 Z1801 34),Z2755,Z3858⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3964,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1113 82),(R Z2059 u112 112),Z3111⟩,⟨⟨(R u65 Z443 65),Z4039,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1366 u59 59),Z2252,Z3489⟩,⟨⟨Z634,Z4121,Z634,Z634⟩,(R u63 Z1572 63),Z2499,Z3739⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,Z2805,Z3881⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3981,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1180 u95 95) u119 119),Z2109,(R Z3229 u128 128)⟩,⟨⟨Z518,(R Z4056 u112 112),Z518,Z518⟩,(R u32 Z1407 32),Z2307,Z3575⟩,⟨⟨Z659,(R Z4137 u112 112),Z659,Z659⟩,(R u98 (R u65 Z1695 65) 98),(R (R Z2616 u55 55) u59 59),Z3794⟩,⟨Z948,Z1898,(R Z2911 u128 128),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3934,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1008 82),Z1958,Z2997⟩,⟨⟨Z333,Z4006,Z333,Z333⟩,Z1256,Z2172,Z3323⟩,⟨⟨Z551,Z4092,Z551,Z551⟩,(R (R Z1472 u30 30) u61 61),Z2362,Z3637⟩,⟨⟨(R Z747 u16 16),Z4162,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1768,Z2697,Z3833⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3951,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1064,Z2019,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z388,Z4026,Z388,Z388⟩,(R u82 Z1319 82),(R Z2218 u111 111),Z3432⟩,⟨⟨Z616,Z4109,Z616,Z616⟩,Z1536,(R u63 Z2401 63),Z3697⟩,⟨(R (R Z828 u96 96) u112 112),(R u34 Z1815 34),Z2763,Z3862⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3969,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1129,Z2065,(R Z3198 u61 61)⟩,⟨⟨(R u65 Z450 65),Z4043,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1375,Z2265,Z3536⟩,⟨⟨Z645,Z4125,Z645,Z645⟩,(R u32 (R (R Z1629 u16 16) u30 30) 32),(R u34 (R u18 Z2557 18) 34),Z3759⟩,⟨(R u82 Z906 82),Z1862,(R (R Z2881 u24 24) u55 55),Z3885⟩⟩,⟨⟨⟨Z307,Z3985,Z307,Z307⟩,Z1214,(R u34 Z2119 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z525,Z4060,Z525,Z525⟩,Z1424,(R (R Z2323 u111 111) u125 125),Z3591⟩,⟨⟨Z666,Z4142,Z666,Z666⟩,(R u98 Z1732 98),(R u123 Z2634 123),Z3801⟩,⟨Z961,Z1904,(R (R Z2934 u59 59) u61 61),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3938,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1023,(R Z1983 u55 55),Z3013⟩,⟨⟨Z340,Z4012,Z340,Z340⟩,Z1273,Z2183,Z3328⟩,⟨⟨Z560,Z4096,Z560,Z560⟩,Z1481,Z2374,Z3644⟩,⟨⟨Z752,Z4166,Z752,Z752⟩,Z1779,(R (R Z2724 u55 55) u61 61),Z3840⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3956,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1071,Z2029,(R Z3092 u59 59)⟩,⟨⟨Z406,Z4030,Z406,Z406⟩,(R u82 Z1331 82),Z2229,Z3458⟩,⟨⟨Z622,Z4113,Z622,Z622⟩,(R u63 (R u32 Z1557 32) 63),Z2449,Z3721⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),Z2787,Z3873⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3973,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1155 u55 55),Z2077,Z3220⟩,⟨⟨Z460,Z4047,Z460,Z460⟩,(R u123 Z1382 123),Z2278,Z3542⟩,⟨⟨Z650,Z4129,Z650,Z650⟩,Z1659,(R u98 (R u82 Z2583 82) 98),Z3763⟩,⟨(R u82 Z912 82),Z1872,Z2897,Z3897⟩⟩,⟨⟨⟨Z314,Z3992,Z314,Z314⟩,Z1227,(R u34 Z2134 34),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z534,Z4064,Z534,Z534⟩,Z1436,(R (R Z2328 u111 111) u125 125),Z3596⟩,⟨⟨Z670,Z4149,Z670,Z670⟩,(R u98 Z1739 98),Z2647,Z3808⟩,⟨Z967,(R u34 Z1911 34),(R u123 Z2942 123),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3942,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1039,Z1997,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z344,Z4017,Z344,Z344⟩,Z1283,(R Z2193 u59 59),Z3337⟩,⟨⟨(R Z590 u16 16),Z4100,(R Z590 u16 16),(R Z590 u16 16)⟩,(R (R Z1496 u95 95) u125 125),(R u63 Z2385 63),Z3665⟩,⟨(R (R Z774 u95 95) u111 111),Z1796,(R (R Z2748 u119 119) u125 125),Z3847⟩⟩,⟨⟨⟨Z158,Z3960,Z158,Z158⟩,(R u18 Z1083 18),Z2044,(R u123 Z3099 123)⟩,⟨⟨(R u1 Z426 1),Z4034,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1344,Z2236,Z3464⟩,⟨⟨Z630,Z4117,Z630,Z630⟩,(R u63 Z1566 63),(R Z2459 u16 16),Z3733⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1839 98),Z2795,Z3877⟩⟩,⟨⟨⟨Z244,Z3977,Z244,Z244⟩,(R Z1176 u95 95),Z2091,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z506 u66 66),Z4052,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1394,(R Z2299 u61 61),Z3560⟩,⟨⟨Z654,(R Z4133 u112 112),Z654,Z654⟩,(R u34 (R u1 Z1669 1) 34),Z2597,Z3787⟩,⟨Z926,Z1886,(R (R Z2906 u119 119) u128 128),Z3902⟩⟩,⟨⟨⟨Z320,Z3996,Z320,Z320⟩,(R Z1234 u96 96),(R u98 Z2154 98),(R u63 Z3272 63)⟩,⟨⟨Z542,Z4082,Z542,Z542⟩,Z1444,Z2332,Z3616⟩,⟨⟨Z701,Z4154,Z701,Z701⟩,Z1746,Z2656,Z3816⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),Z2965,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3929,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z999 82),(R u98 Z1943 98),Z2972⟩,⟨⟨Z330,Z4003,Z330,Z330⟩,Z1248,Z2166,Z3319⟩,⟨⟨Z547,Z4089,Z547,Z547⟩,(R (R Z1469 u30 30) u61 61),Z2344,Z3632⟩,⟨⟨Z724,Z4159,Z724,Z724⟩,Z1764,Z2691,Z3829⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3948,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1057,Z2011,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z352,Z4023,Z352,Z352⟩,(R u18 Z1297 18),(R u123 Z2210 123),Z3424⟩,⟨⟨Z613,Z4106,Z613,Z613⟩,Z1533,(R u63 Z2396 63),Z3684⟩,⟨Z808,(R u34 Z1802 34),Z2757,Z3859⟩⟩,⟨⟨⟨Z194,Z3965,Z194,Z194⟩,(R u82 Z1115 82),(R Z2061 u112 112),Z3112⟩,⟨⟨(R u65 Z446 65),Z4040,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1367 u59 59),Z2253,Z3496⟩,⟨⟨Z637,Z4122,Z637,Z637⟩,(R u63 Z1573 63),Z2537,Z3741⟩,⟨(R u82 Z901 82),Z1854,Z2859,Z3882⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3982,(R Z299 u66 66),(R Z299 u66 66)⟩,(R (R Z1181 u95 95) u119 119),Z2114,(R u63 Z3235 63)⟩,⟨⟨Z519,Z4057,Z519,Z519⟩,(R u32 Z1412 32),Z2309,Z3577⟩,⟨⟨Z660,(R Z4138 u112 112),Z660,Z660⟩,(R u34 (R Z1729 u2 2) 34),(R (R Z2619 u55 55) u59 59),Z3797⟩,⟨Z949,Z1900,Z2912,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3935,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1009 82),(R Z1979 u55 55),Z3003⟩,⟨⟨Z334,Z4008,Z334,Z334⟩,Z1262,Z2174,Z3324⟩,⟨⟨Z555,Z4093,Z555,Z555⟩,(R Z1473 u61 61),Z2363,Z3639⟩,⟨⟨(R Z748 u16 16),Z4163,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1769,Z2707,Z3835⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3952 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1065,Z2020,(R u123 Z3068 123)⟩,⟨⟨Z399,Z4027,Z399,Z399⟩,(R u82 Z1323 82),Z2223,Z3439⟩,⟨⟨Z617,Z4110,Z617,Z617⟩,Z1545,(R u63 Z2402 63),Z3716⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1826 98),Z2779,Z3863⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3970,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1151 u24 24) u55 55),Z2067,(R (R Z3199 u30 30) u61 61)⟩,⟨⟨(R u65 Z452 65),Z4044,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u123 Z1376 123),Z2269,Z3538⟩,⟨⟨Z646,Z4126,Z646,Z646⟩,(R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32),(R u34 (R u18 Z2560 18) 34),Z3760⟩,⟨(R u82 Z907 82),Z1866,(R (R Z2883 u24 24) u55 55),Z3886⟩⟩,⟨⟨⟨Z308,Z3986,Z308,Z308⟩,Z1215,(R u34 Z2122 34),(R u63 Z3265 63)⟩,⟨⟨Z530,Z4061,Z530,Z530⟩,Z1428,(R (R Z2325 u111 111) u125 125),Z3593⟩,⟨⟨Z667,Z4144,Z667,Z667⟩,(R u98 Z1735 98),(R u123 Z2635 123),Z3803⟩,⟨Z962,Z1905,(R (R Z2935 u59 59) u61 61),Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3939,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1027,(R Z1984 u55 55),Z3015⟩,⟨⟨Z341,Z4013,Z341,Z341⟩,Z1274,Z2185,Z3331⟩,⟨⟨Z562,Z4097,Z562,Z562⟩,Z1490,Z2375,Z3647⟩,⟨⟨Z755,Z4167,Z755,Z755⟩,Z1781,(R (R Z2726 u55 55) u61 61),Z3841⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3957,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1072,Z2031,(R Z3093 u59 59)⟩,⟨⟨(R u1 Z414 1),Z4031,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1332 82),Z2230,Z3460⟩,⟨⟨Z625,Z4114,Z625,Z625⟩,(R u63 (R u32 Z1560 32) 63),Z2452,Z3722⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1836 98),Z2788,Z3874⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3974,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1156,Z2080,Z3221⟩,⟨⟨Z471,Z4048,Z471,Z471⟩,(R u123 Z1383 123),Z2280,Z3543⟩,⟨⟨Z651,Z4130,Z651,Z651⟩,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2586 82) 98),Z3764⟩,⟨(R u82 Z914 82),Z1874,Z2898,Z3899⟩⟩,⟨⟨⟨Z315,Z3993,Z315,Z315⟩,(R Z1229 u96 96),(R u98 Z2145 98),(R u63 Z3269 63)⟩,⟨⟨Z536,Z4079,Z536,Z536⟩,Z1440,Z2329,Z3613⟩,⟨⟨Z671,Z4150,Z671,Z671⟩,(R u98 Z1740 98),Z2652,Z3809⟩,⟨Z970,(R u34 Z1916 34),(R u123 Z2952 123),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3943,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1043,(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z345,Z4018,Z345,Z345⟩,Z1285,(R Z2195 u59 59),Z3339⟩,⟨⟨Z597,Z4102,Z597,Z597⟩,(R (R Z1497 u95 95) u125 125),(R u63 Z2388 63),Z3674⟩,⟨(R (R Z775 u95 95) u111 111),Z1798,(R (R Z2750 u119 119) u125 125),Z3848⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3961,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1103 82),Z2047,(R u123 Z3100 123)⟩,⟨⟨(R u65 Z434 65),Z4036,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1355,Z2240,Z3465⟩,⟨⟨Z631,Z4118,Z631,Z631⟩,(R u63 Z1568 63),(R Z2460 u16 16),Z3735⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1840 98),Z2801,Z3878⟩⟩,⟨⟨⟨Z255,Z3978,Z255,Z255⟩,(R (R Z1177 u95 95) u119 119),Z2096,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4053,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u32 Z1400 32),(R Z2300 u61 61),Z3561⟩,⟨⟨Z656,(R Z4134 u112 112),Z656,Z656⟩,(R u98 (R u65 Z1689 65) 98),Z2598,Z3789⟩,⟨Z934,Z1892,(R (R Z2907 u119 119) u128 128),Z3904⟩⟩,⟨⟨⟨Z321,Z3997,Z321,Z321⟩,Z1235,(R u98 Z2157 98),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z543,Z4083,Z543,Z543⟩,(R Z1445 u96 96),Z2333,Z3617⟩,⟨⟨Z710,Z4155,Z710,Z710⟩,Z1751,Z2673,Z3823⟩,⟨(R u18 Z986 18),(R u98 Z1936 98),Z2966,Z3923⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
