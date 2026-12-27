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
private def s2540917 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 133054732320846) (lf 155655) (lf 155655)) (lf 61026049777679) (lf 63228026200147) (lf 3506479)) (node (lf 113811198713999) (lf 12416622771) (lf 127558517047462) (lf 3342697)) (node (lf 102264984453258) (lf 95509714816837451367415836) (lf 132506990739664) (lf 12214255640)) (node (lf 11342766215) (lf 12101532530700077023240) (lf 1139544861982818492) (lf 16241680498))) (node (node (node (lf 10134560903) (lf 15705350250) (lf 10134560903) (lf 10134560903)) (lf 35737416622121) (lf 104576584825608357357961242) (lf 3522875)) (node (lf 1812127763) (lf 65424633258007) (lf 109412288176133265261412394) (lf 3391859)) (node (lf 10551960966121102950414) (lf 139100905971869) (lf 111830139851395168316571698) (lf 102265050841116)) (node (lf 12416589993) (lf 7315628109) (lf 3162371) (lf 102266795671606))) (node (node (lf 2885804043) (lf 106114751766673) (lf 14832730268) (lf 3424585)) (node (lf 30238650343447) (lf 11511025036863824265240) (lf 110016382146554406048989228) (lf 3473789)) (node (lf 53330676293661) (lf 11806492703664571351072) (lf 1135041812513980596) (lf 13825064990)) (node (lf 129204361732267) (lf 100949364644900102929465414) (lf 3244303) (lf 12483035194))) (node (node (lf 1171471) (lf 133603213615283) (lf 13060808269526108487714) (lf 3539291)) (node (lf 17044376608779) (lf 103916399648939) (lf 7584211051) (lf 102264245534736)) (node (lf 434217) (lf 11953940565911115726914) (lf 8255266875) (lf 12886237248)) (node (lf 11879686315) (lf 53331750412305) (lf 3195173) (lf 138551351017536)))) (node (node (node (node (lf 1335431) (lf 1876058) (lf 1335431) (lf 1335431)) (lf 11142328842320922066958) (lf 16242073746) (lf 3162419)) (node (lf 927837190414786698) (lf 12416622741) (lf 62129453998121) (lf 3506539)) (node (lf 121506840682651) (lf 106115557187741) (lf 132506722107568) (lf 13825064984)) (node (lf 6715398561535624495238) (lf 50033081278475) (lf 1007735) (lf 102266258800686))) (node (node (node (lf 11208351879) (lf 16242221170) (lf 11208351879) (lf 11208351879)) (lf 62125695688721) (lf 53332555817045) (lf 3375425)) (node (lf 10403094675) (lf 11437512781245968597014) (lf 130307900137643) (lf 3277173)) (node (lf 18144022470673) (lf 9298010295745849426076) (lf 134156727894194) (lf 10469769244)) (node (lf 15637749897) (lf 13758980237) (lf 3260675) (lf 12214550582))) (node (node (lf 5033517067) (lf 132504104607913) (lf 6510338079) (lf 3359055)) (node (lf 12282159251) (lf 12953526453) (lf 132507057873101) (lf 3383707)) (node (lf 106113677893777) (lf 12953559217) (lf 16443580601) (lf 1875998)) (node (lf 129204361715851) (lf 100949364644899552838074382) (lf 3490073) (lf 131953878499386))) (node (node (lf 25840603766799) (lf 133603213598867) (lf 827491) (lf 3440993)) (node (lf 32437673615379) (lf 1548349) (lf 7449960495) (lf 9664413712)) (node (lf 1876137) (lf 43435608825863) (lf 68726792364093) (lf 13825761358)) (node (lf 15906250925) (lf 62128917192777) (lf 3326245) (lf 827459)))) (node (node (node (node (lf 89070240874630) (lf 16912449626) (lf 89070240874630) (lf 89070240874630)) (lf 11879702671) (lf 1728711) (lf 3408183)) (node (lf 82209907429036952849072140) (lf 31339772796967) (lf 1908905) (lf 3285391)) (node (lf 8117414155484147122316) (lf 103916399599773) (lf 64329148555347) (lf 1875992)) (node (lf 7046766631) (lf 99740291233316286277107722) (lf 909407) (lf 11677679662))) (node (node (node (lf 40133852209159) (lf 133056611369066) (lf 40133852209159) (lf 40133852209159)) (lf 62125695639569) (lf 68725718605853) (lf 3522881)) (node (lf 12013756563) (lf 828762948696850582) (lf 129758144315562) (lf 3252619)) (node (lf 35736342749209) (lf 1532087) (lf 68727329415253) (lf 138548935098396)) (node (lf 58827026571307) (lf 15906611405) (lf 3449251) (lf 128655075131446))) (node (node (lf 11476787339) (lf 8855301943827497320616) (lf 12987084341976450695248) (lf 3539279)) (node (lf 31338296188951) (lf 33539064487963) (lf 130307900154029) (lf 3506559)) (node (lf 352291) (lf 869298094524989600) (lf 8389615731) (lf 16912449566)) (node (lf 8633913990596238000266) (lf 114363102478478) (lf 3522845) (lf 113262583201856))) (node (node (lf 43432789794827) (lf 1482805) (lf 1876195) (lf 3539297)) (node (lf 50031738740763) (lf 68723839311931) (lf 62129856716849) (lf 131951059927056)) (node (lf 1026919682631073954) (lf 13893165191) (lf 114852675792889672121417788) (lf 1335392)) (node (lf 26941189349415) (lf 132505178595533) (lf 3162411) (lf 16241279043)))) (node (node (node (node (lf 4764852231) (lf 16107044960) (lf 4764852231) (lf 4764852231)) (lf 792729753094504590) (lf 51133398212635) (lf 3359035)) (node (lf 7674638256168252850316) (lf 65424767508519) (lf 59930564976683) (lf 3482023)) (node (lf 18144022421519) (lf 139101174472885) (lf 63228563054643) (lf 16912449560)) (node (lf 11879653543) (lf 128656552321162) (lf 8658067521) (lf 128654538260526))) (node (node (node (lf 1138699) (lf 138554706460786) (lf 1138699) (lf 1138699)) (lf 132503030849709) (lf 53332555702301) (lf 3293509)) (node (lf 12080816274) (lf 35737953558553) (lf 68727060930667) (lf 3219847)) (node (lf 53330676293663) (lf 1581121) (lf 16980549875) (lf 12214255646)) (node (lf 58827026554891) (lf 61028331806795) (lf 3383707) (lf 105565599039546))) (node (node (lf 9887797121271134789642) (lf 32439284424723) (lf 12987084341976450596896) (lf 3359067)) (node (lf 10330428900450345598984) (lf 11585104750433446215706) (lf 139104127393965) (lf 9663922192)) (node (lf 1400995) (lf 811075) (lf 8255332459) (lf 12215148598)) (node (lf 7315234859) (lf 53331750412365) (lf 3473695) (lf 15369502784))) (node (node (lf 81605370651179753903570950) (lf 4094107701) (lf 15638225095) (lf 3342691)) (node (lf 85232590957988797898440714) (lf 35738221977629) (lf 111225898279995991998988336) (lf 245784)) (node (lf 10846892702916925472774) (lf 4899528713) (lf 139104597410012) (lf 15704809578)) (node (lf 61026184060943) (lf 114912791199888) (lf 3326251) (lf 13825253454))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138552290541646) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11142328842871013457958) (lf 63228026183699) (lf 3522863)) (node (lf 113811198697611) (lf 12685058227) (lf 15570878630) (lf 3359083)) (node (lf 1286173) (lf 95509714830349899516968988) (lf 132506990739632) (lf 12482723864)) (node (lf 12282355879) (lf 1663051) (lf 1056891) (lf 16912449571))) (node (node (node (lf 11208302727) (lf 16107044965) (lf 11208302727) (lf 11208302727)) (lf 62125695688745) (lf 104576584825608357357895706) (lf 3277117)) (node (lf 5570224147) (lf 65424633159703) (lf 109412288176132714901618730) (lf 3424627)) (node (lf 10551960965571011592206) (lf 139100905906333) (lf 134706483716275) (lf 105563585773596)) (node (lf 11879653513) (lf 14027432139) (lf 3187075) (lf 105565330604086))) (node (node (lf 5033287691) (lf 132504104607917) (lf 16913244316) (lf 3162443)) (node (lf 30238650327059) (lf 12416639157) (lf 110016824868412175078228012) (lf 3506557)) (node (lf 53328528744465) (lf 11806492703664571285536) (lf 7986896951) (lf 737310)) (node (lf 129205167038635) (lf 100948774286038799349235726) (lf 3522833) (lf 12483076154))) (node (node (lf 17043571204107) (lf 133602810945683) (lf 16309379299) (lf 3318163)) (node (lf 32437673631771) (lf 12550824107) (lf 7584211023) (lf 105562780467216)) (node (lf 10773348927599370633250) (lf 1876173) (lf 8255135803) (lf 548899)) (node (lf 12684992683) (lf 62127843434513) (lf 3227941) (lf 13825065027)))) (node (node (node (node (lf 1204363) (lf 15704342618) (lf 1204363) (lf 1204363)) (lf 11879702699) (lf 7852433491) (lf 3309875)) (node (lf 927837190414786694) (lf 16443220149) (lf 1621353596925313064) (lf 3539307)) (node (lf 6936696433977169445004) (lf 139101174472891) (lf 1990771) (lf 737304)) (node (lf 1384489) (lf 58829979607051) (lf 1007727) (lf 105564793733166))) (node (node (node (lf 13355835527) (lf 16912449637) (lf 13355835527) (lf 13355835527)) (lf 62126769446957) (lf 53332555817037) (lf 3408193)) (node (lf 12013707411) (lf 11437512780695877238806) (lf 129207851638955) (lf 3342709)) (node (lf 35736342749213) (lf 1581243) (lf 134156727763122) (lf 128653330300956)) (node (lf 8560118009301034123400) (lf 14832771277) (lf 3293443) (lf 12214599734))) (node (node (lf 10403029131) (lf 132503030800529) (lf 6376087631) (lf 3408207)) (node (lf 12282159239) (lf 12953526441) (lf 132507057873069) (lf 3408255)) (node (lf 12886220956) (lf 12953559201) (lf 2007225) (lf 15704342558)) (node (lf 129205167022219) (lf 114912858300615) (lf 3522841) (lf 133053390143546))) (node (node (lf 43432789811215) (lf 6863008549520194945170) (lf 860261) (lf 3473761)) (node (lf 50029859659795) (lf 35738222026805) (lf 7449731119) (lf 9664462864)) (node (lf 1482925) (lf 1468213065706651654) (lf 114852675792889672658419804) (lf 737315)) (node (lf 15906349229) (lf 53331750363153) (lf 3162407) (lf 1876035)))) (node (node (node (node (lf 1006706695) (lf 827488) (lf 1006706695) (lf 1006706695)) (lf 11745452199) (lf 1630359) (lf 3424567)) (node (lf 82209907429036952849072136) (lf 31339772796951) (lf 16175145129) (lf 3375473)) (node (lf 8117414157133615890572) (lf 139100906021037) (lf 64329148424243) (lf 15704342552)) (node (lf 3825606697) (lf 129206509478091) (lf 14093889000144529899614) (lf 11677728814))) (node (node (node (lf 40133852274697) (lf 138554169589866) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446929) (lf 68725987057749) (lf 3547567)) (node (lf 14161436819) (lf 1515577) (lf 1062978719843958954) (lf 3342711)) (node (lf 53328528793625) (lf 1532079) (lf 68727329415221) (lf 286750)) (node (lf 58827831877675) (lf 14832738445) (lf 3482023) (lf 131953610063926))) (node (node (lf 13624270987) (lf 1466419) (lf 12986944728738600452128) (lf 3244369)) (node (lf 31337759301641) (lf 33539064422427) (lf 139104396091597) (lf 3539327)) (node (lf 417827) (lf 581699) (lf 8389615723) (lf 11677319203)) (node (lf 1417261) (lf 114363102445710) (lf 3359007) (lf 12885639232))) (node (node (lf 25840603750407) (lf 3825639475) (lf 1908965) (lf 3162467)) (node (lf 50031738707987) (lf 68723570860085) (lf 62129722499121) (lf 133050571571216)) (node (lf 1368103) (lf 1630343) (lf 139104664527069) (lf 1876003)) (node (lf 26941189349391) (lf 114912858316945) (lf 3195179) (lf 16912449603)))) (node (node (node (node (lf 2617434119) (lf 16241279072) (lf 2617434119) (lf 2617434119)) (lf 1450033) (lf 50033349713947) (lf 3391803)) (node (lf 7674638256168252833928) (lf 65424767508503) (lf 67627146371115) (lf 3506545)) (node (lf 17044242358287) (lf 106115557073053) (lf 111830139851395719213367378) (lf 10469228572)) (node (lf 12416524455) (lf 1679437) (lf 8657969249) (lf 131953073193006))) (node (node (lf 1812045835) (lf 132503030849705) (lf 68725987057693) (lf 3342661)) (node (lf 1237015) (lf 31339772715033) (lf 62129722712109) (lf 3375485)) (node (lf 53328528777241) (lf 35738222010417) (lf 16443662517) (lf 12482723870)) (node (lf 90067113590792198824411146) (lf 44535523139599) (lf 3178761) (lf 12482797626))) (node (node (lf 95118293082253) (lf 63225878470707) (lf 12987084341976316379168) (lf 3391835)) (node (lf 10330428900450345582600) (lf 11585104749883086422042) (lf 8855504637150434525356) (lf 10939924496)) (node (lf 1466531) (lf 630851) (lf 8255332443) (lf 12482723875)) (node (lf 4094042157) (lf 62127843434573) (lf 3490079) (lf 128655746220096))) (node (node (lf 81605370723237347941498886) (lf 7852204085) (lf 15637995687) (lf 3178857)) (node (lf 102814874558611) (lf 68723839311925) (lf 111225898279995991730552880) (lf 286744)) (node (lf 10846928731713944436742) (lf 7047094345) (lf 139104597409980) (lf 16107044899)) (node (lf 25841409253391) (lf 131955422773392) (lf 3359023) (lf 15369617486))))) (node (node (node (node (node (lf 1138823) (lf 786522) (lf 1138823) (lf 1138823)) (lf 11142328842871013457934) (lf 12470512450370236071954) (lf 3211569)) (node (lf 113811198697607) (lf 16443154611) (lf 15168225446) (lf 3391851)) (node (lf 33537051025429) (lf 106115557187765) (lf 1085497268139327664) (lf 12885426200)) (node (lf 11745419399) (lf 50033081294923) (lf 1056887) (lf 16912769148))) (node (node (node (lf 13355786375) (lf 16108003440) (lf 13355786375) (lf 13355786375)) (lf 35737416622097) (lf 104576584825607806998102042) (lf 3309885)) (node (lf 3422773267) (lf 11437512781245968695334) (lf 130307900334283) (lf 3506547)) (node (lf 1318945) (lf 7084401006900703232156) (lf 133605898215603) (lf 113260167282716)) (node (lf 15637815465) (lf 14832738507) (lf 3195139) (lf 12214362166))) (node (node (lf 2885902347) (lf 132503030833297) (lf 6510338139) (lf 3293515)) (node (lf 30238650327047) (lf 12953526455) (lf 110016824881924623227781164) (lf 3539325)) (node (lf 53330676293657) (lf 11806492703664302850080) (lf 205616661282870) (lf 786462)) (node (lf 129204227498123) (lf 100949364644900102929465358) (lf 3277077) (lf 15369453626))) (node (node (lf 17043571204103) (lf 133603213631667) (lf 1089999767986790562) (lf 3375457)) (node (lf 50029859676187) (lf 12550824091) (lf 7584210991) (lf 9664225296)) (node (lf 1417385) (lf 1867980) (lf 2072701) (lf 1335363)) (node (lf 15906218155) (lf 62128917192781) (lf 3260709) (lf 737347)))) (node (node (node (node (lf 1335435) (lf 16107044954) (lf 1335435) (lf 1335435)) (lf 11879702695) (lf 7852499029) (lf 3326259)) (node (lf 927837190347636870) (lf 16443154581) (lf 1974505) (lf 3244397)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 65428794531939) (lf 786456)) (node (lf 3288670247) (lf 99739700883462732043010058) (lf 974959) (lf 11677491246))) (node (node (node (lf 13356032135) (lf 16913309820) (lf 13356032135) (lf 13356032135)) (lf 62125695672337) (lf 68725987057755) (lf 3473729)) (node (lf 14161191059) (lf 12416639155) (lf 129758144512202) (lf 3162487)) (node (lf 53328528793629) (lf 1581239) (lf 133605831098546) (lf 131951865233436)) (node (lf 1400875) (lf 15906513101) (lf 3326211) (lf 12214640694))) (node (node (lf 11476770955) (lf 132504104607889) (lf 6376087583) (lf 3457359)) (node (lf 100065692762246) (lf 864792845495992488) (lf 139104127639757) (lf 3441023)) (node (lf 12886220944) (lf 12953526449) (lf 1908921) (lf 16107044894)) (node (lf 6862972516324592599178) (lf 114912858300559) (lf 3244315) (lf 138550948364346))) (node (node (lf 43433863553039) (lf 8929061901273753084066) (lf 893029) (lf 3490145)) (node (lf 32437673615371) (lf 35738222026797) (lf 1974385) (lf 15369109520)) (node (lf 1876141) (lf 1695943) (lf 114852675792889672658419772) (lf 1335386)) (node (lf 8707709976289488486540) (lf 62128917192721) (lf 3211559) (lf 15704342595)))) (node (node (node (node (lf 1543626759) (lf 1876064) (lf 1543626759) (lf 1543626759)) (lf 11745452175) (lf 14094483606) (lf 3522871)) (node (lf 7674566190327676371080) (lf 65424767508531) (lf 1925227) (lf 3408241)) (node (lf 18144022454295) (lf 139100906021021) (lf 65428660183123) (lf 16107044888)) (node (lf 7046832169) (lf 128656686547147) (lf 8658067569) (lf 11677769774))) (node (node (node (lf 9740205152083120300038) (lf 133057014022256) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 91882494582086001678942224) (lf 53332555767837) (lf 3178821)) (node (lf 1220629) (lf 35737953558581) (lf 129207784521898) (lf 3449251)) (node (lf 35736342749201) (lf 1499311) (lf 13724904574675183108148) (lf 1335326)) (node (lf 32438747488267) (lf 15906480269) (lf 3514795) (lf 133053121708086))) (node (node (lf 13624500363) (lf 32439284441139) (lf 12987084341976450695200) (lf 3162451)) (node (lf 10330320810210796666888) (lf 11585104750433446281258) (lf 139104396091565) (lf 9663873040)) (node (lf 811043) (lf 614467) (lf 8389615707) (lf 11678277678)) (node (lf 3288703019) (lf 113813011087502) (lf 3408159) (lf 12885688384))) (node (node (lf 43432789794823) (lf 4094074931) (lf 1941733) (lf 3195235)) (node (lf 50031738707979) (lf 68723570860077) (lf 111225898279995991999184976) (lf 138548129792016)) (node (lf 30239724216359) (lf 5436416071) (lf 139104664527037) (lf 1335397)) (node (lf 61026184060971) (lf 132505178595473) (lf 3244331) (lf 13825163342)))) (node (node (node (node (lf 4764917767) (lf 16912449632) (lf 4764917767) (lf 4764917767)) (lf 35737416622125) (lf 67626072629275) (lf 3440955)) (node (lf 1204243) (lf 30239992635415) (lf 109412288176133265261609034) (lf 3539313)) (node (lf 10551960966121102983190) (lf 139101174472877) (lf 111830139851395719213367346) (lf 95667980976156)) (node (lf 11342766217) (lf 5436448843) (lf 8657969217) (lf 133052584837166))) (node (node (lf 5033271307) (lf 132504104607919) (lf 139103053652125) (lf 3211591)) (node (lf 17044108140563) (lf 35737953542169) (lf 68726792478765) (lf 3391869)) (node (lf 35736342732817) (lf 35738221944865) (lf 139104664576181) (lf 12885426206)) (node (lf 90068884478223274941366282) (lf 61028331806735) (lf 3195149) (lf 113262180548666))) (node (node (lf 112710479126669) (lf 92487031301390908245950482) (lf 1859683) (lf 3473755)) (node (lf 1269787) (lf 12685107379) (lf 9298226494919463764140) (lf 95667175669776)) (node (lf 1859747) (lf 696387) (lf 8255332411) (lf 12483584058)) (node (lf 7315267629) (lf 53331750412361) (lf 3522847) (lf 131954281152576))) (node (node (lf 113809185431691) (lf 4094074901) (lf 15571108038) (lf 3211625)) (node (lf 102814874558603) (lf 68723839311917) (lf 132507057660081) (lf 1335320)) (node (lf 11745435815) (lf 5436416009) (lf 139104597278908) (lf 16107462768)) (node (lf 61026049810471) (lf 131955422757008) (lf 3408175) (lf 128656685744206))))) (node (node (node (node (node (lf 1204359) (lf 827482) (lf 1204359) (lf 1204359)) (lf 11142328842871013425166) (lf 16309182611) (lf 3309873)) (node (lf 783705509597364358) (lf 12685090997) (lf 1908841) (lf 3457387)) (node (lf 85837127663781805736280084) (lf 106115557187757) (lf 132506990543024) (lf 548888)) (node (lf 12282290311) (lf 58829979639883) (lf 1056879) (lf 100067235512366))) (node (node (node (lf 10134610055) (lf 16241279077) (lf 10134610055) (lf 10134610055)) (lf 62126769446959) (lf 1810525) (lf 3350935)) (node (lf 5570256915) (lf 11437512781245968695318) (lf 130307900334251) (lf 3539315)) (node (lf 18144022470681) (lf 9298023808194401697964) (lf 134156727894226) (lf 10469720092)) (node (lf 12416524425) (lf 15906480331) (lf 3227907) (lf 113261912113206))) (node (node (lf 5033385995) (lf 106114751733905) (lf 6510338127) (lf 3342667)) (node (lf 10256632912558071889926) (lf 12416639145) (lf 139104396091627) (lf 3359103)) (node (lf 53330676293649) (lf 12953559225) (lf 2007273) (lf 827422)) (node (lf 129205167055019) (lf 100949364644900102929432590) (lf 3277079) (lf 128655343566906))) (node (node (lf 43431850270727) (lf 133602945163411) (lf 1876069) (lf 3408225)) (node (lf 50031738724379) (lf 846779546229620890) (lf 7449960527) (lf 113259361976336)) (node (lf 1482921) (lf 1630279) (lf 68727329366077) (lf 13825064995)) (node (lf 12685025453) (lf 53331750395921) (lf 3309861) (lf 786499)))) (node (node (node (node (lf 1335443) (lf 16241279066) (lf 1335443) (lf 1335443)) (lf 97318524477583) (lf 6241820693) (lf 3359031)) (node (lf 1187857) (lf 1499191) (lf 16175145129) (lf 3342701)) (node (lf 8117414157133615939724) (lf 139100906021045) (lf 65428794531923) (lf 827416)) (node (lf 3825541159) (lf 99740291179273090748661770) (lf 974943) (lf 113261375242286))) (node (node (node (lf 13745036271623) (lf 131957099724906) (lf 13745036271623) (lf 13745036271623)) (lf 62126769446953) (lf 53332555816989) (lf 3506497)) (node (lf 12013723795) (lf 12416639143) (lf 129758144512170) (lf 3211639)) (node (lf 18144022437905) (lf 1581231) (lf 2007157) (lf 133051376877596)) (node (lf 32438747504683) (lf 14027432077) (lf 3350935) (lf 15369420854))) (node (node (lf 10403045515) (lf 7084346957107568115856) (lf 6375989279) (lf 3490127)) (node (lf 31337759301653) (lf 1531963) (lf 139104127639725) (lf 3473791)) (node (lf 319523) (lf 12953460897) (lf 16376463544) (lf 16241279006)) (node (lf 8633859947400709554314) (lf 114363102478534) (lf 3277083) (lf 12885450816))) (node (node (lf 25840603750411) (lf 8929061900174174208146) (lf 958565) (lf 3514795)) (node (lf 50029859659787) (lf 35738222026781) (lf 62129856946225) (lf 128652524994576)) (node (lf 1876149) (lf 13893165191) (lf 114852675792889672658288700) (lf 786467)) (node (lf 1433647) (lf 101553901283135817486237712) (lf 3309863) (lf 16107044931)))) (node (node (node (node (lf 2617368583) (lf 15704342624) (lf 2617368583) (lf 2617368583)) (lf 11745419407) (lf 67626206978123) (lf 3211577)) (node (lf 7674638247921714299016) (lf 31339772698647) (lf 67627280850987) (lf 3457393)) (node (lf 18144022454287) (lf 106115557138589) (lf 65428660052019) (lf 16241279000)) (node (lf 7046897705) (lf 113263389532298) (lf 8658067553) (lf 15369355310))) (node (node (node (lf 11275411590) (lf 138554572243056) (lf 11275411590) (lf 11275411590)) (lf 91882494649641645356941328) (lf 68725987057741) (lf 3227973)) (node (lf 10182981059645553156114) (lf 35737953558569) (lf 1941613) (lf 3187075)) (node (lf 53328528793617) (lf 105565600006318) (lf 13724936101521842143284) (lf 11677319198)) (node (lf 58827831894059) (lf 1695823) (lf 3547567) (lf 138550679928886))) (node (node (lf 7453250302387237781643) (lf 63225610018867) (lf 106390194929471084095471648) (lf 3277139)) (node (lf 10330428900450345598996) (lf 11585104750433446281242) (lf 132507057627309) (lf 85771570872336)) (node (lf 1368227) (lf 680003) (lf 8389615675) (lf 12214255651)) (node (lf 4094009387) (lf 1712209) (lf 3440927) (lf 12885729344))) (node (node (lf 43433863667727) (lf 7852171315) (lf 2007269) (lf 3309923)) (node (lf 85231410240267290920763402) (lf 68723570860061) (lf 111225898279995991999184944) (lf 10469212184)) (node (lf 30239724199943) (lf 7047028807) (lf 139104127525053) (lf 15704342563)) (node (lf 61026184060967) (lf 132505178579089) (lf 3309867) (lf 13825212494)))) (node (node (node (node (lf 9597689991) (lf 15704342629) (lf 9597689991) (lf 9597689991)) (lf 62125695688749) (lf 104576584825608357357961290) (lf 3506491)) (node (lf 1812111379) (lf 65424633258023) (lf 109412288176133265261609002) (lf 3359091)) (node (lf 10551960966121102983182) (lf 139101174472861) (lf 111830139851395719213236274) (lf 100066027552796)) (node (lf 15637749927) (lf 6241787981) (lf 8657838145) (lf 138550143057966))) (node (node (lf 1812062219) (lf 132503030849681) (lf 16913244364) (lf 3342663)) (node (lf 17044108140551) (lf 35737953443865) (lf 68727060930605) (lf 3416479)) (node (lf 53328528777233) (lf 11806492703664571351088) (lf 16980549813) (lf 548894)) (node (lf 90068884532266470469812234) (lf 61028197556239) (lf 3211535) (lf 12482986042))) (node (node (lf 918828891648401546) (lf 133602945179827) (lf 13060772240729089523746) (lf 3490139)) (node (lf 17044376608787) (lf 12685107371) (lf 9298240007367613317292) (lf 100065222246416)) (node (lf 368681) (lf 696393) (lf 8255266907) (lf 12885426211)) (node (lf 7315365933) (lf 62128917192783) (lf 3178789) (lf 133053792796736))) (node (node (lf 113809185431687) (lf 7852236853) (lf 15571108006) (lf 3309929)) (node (lf 85772310036618) (lf 68723839311901) (lf 132506789224625) (lf 11677319192)) (node (lf 12282306727) (lf 7047028745) (lf 139104060407996) (lf 16241279011)) (node (lf 61026049810447) (lf 1728595) (lf 3457327) (lf 131955220676686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e2a41dc46d0985 0x1b8a41ec2290466 0x20f641e86dd044e 0xf7c27184470781) (w 0x174e36485d2907f 0x210e08e88418c52 0xd0a422c6c90c51 0x14404348479082)) (q (w 0x212e1f983d09093 0x16dc318484d8102 0xd142da862e8c63 0x3c43e0484f8bb6) (w 0x214e231847c90a3 0x116242ac6c90bf5 0x199242bc1390892 0x216e09088598ba6))) (q (q (w 0x21762dc86c70b25 0x1b1a42fc6c90cc9 0x21862c986650d92 0x1b2430c486388b2) (w 0x1d341f686d88c33 0x219e0a3845890cb 0xd92434c8450bf5 0x21b61e9886b8746)) (q (w 0xd92437c6c90d25 0x16dc2ee487187e6 0x18dc358868c90e7 0x1a4a261c3610986) (w 0x89c1a2487590aa 0x1b46368859290ef 0x17742c985b70da5 0x17fc34c85d88bbb)))) (q (q (q (w 0x21ee177872c90f3 0x21f61f6814308b1 0x21fe2af85610f7d 0x4e4440c0f1023d) (w 0x221643683d49107 0x1d0a443c17f0f65 0x1d12444c4450892 0x22264448805089a)) (q (w 0x1cec445c1b70409 0x4d4375488d8e6e 0x9a4008488f8272 0x1adc304489182b6) (w 0x18260b1825d0bbe 0xda449c2f1067d 0x21e408f48958046 0x4cc0608120912f))) (q (q (w 0x226e140826a9133 0x22760f181e50af5 0x140244fc6190c51 0x60c23f48a1898e) (w 0x228e29c852a8307 0x22961a188410241 0x229e35e86bf0ccd 0x1d42454c32f0e6d)) (q (w 0x19b2455c73d063e 0x22be31788ad8cde 0x1a6432648b188ae 0x1d142cf873c8c9b) (w 0x193e337864e9167 0x16c430948b58c02 0x184e42c84568b63 0x22de35e86bf0c55))))) (q (q (q (q (w 0x199445cc6c90cb1 0x1efc2aa87cc9177 0x22fe2da861e917b 0x1754460c6bf0c35) (w 0x22fe45f865e9187 0x23163dc859f0f81 0x1f4a463c5991039 0x42464c8050b3e)) (q (w 0x3ec07e876d8eda 0x22e435d48cb8f7e 0x233e4588342919b 0x42468c7850021) (w 0x1dc400847618ec2 0x1d763ae80108ee3 0x17a41b085af0c75 0x23561b683ce91a7))) (q (q (w 0xd0a366c6cd0b25 0x16cc2ff48d7915e 0x236631682070bff 0x16e62dc85fb040d) (w 0x17ee31486c90c1d 0x94c16b460f8552 0x11d423b857891b7 0x237e2d885d691bb)) (q (w 0x180a3acc7590021 0x1afc35e46038b6e 0x176e2da85da8d7b 0x16d62da866d08ad) (w 0xd82470c5510add 0x11dc2bd48e38c6a 0x1e140b848e588ea 0x138c3a04785905a)))) (q (q (q (w 0x138c3e848e78e9a 0x16bc2f448e98fba 0x11dc29445af82c6 0x134c28045e988e2) (w 0x23b60e384b091d7 0x12ba477c5390a51 0x23641a148f188c6 0x23d6364864891e7)) (q (w 0x1afc32d48f78cca 0x23ee1b683d291f3 0x141a47ec64d0bb1 0x12343cd48ff89a6) (w 0xf3c02980869203 0x158c405490387a6 0x1d2a43fc87f0f8e 0x1d2a482c74d09c2))) (q (q (w 0x1cc2483c74109ce 0x1b1a484c2f105de 0x242e2c98343108a 0x243639782ef0f95) (w 0x1e2c487c4eb0fa1 0x213e42781209223 0x42489c7550021 0x11dc29347698ed2)) (q (w 0x21e4090491588e2 0x67c2844917840e 0x177409049198332 0x11cc23b854e8bbb) (w 0x24762d986969237 0x247e41784e90f35 0x247c27284e10f31 0x1e4c2748816923f)))))) (q (q (q (q (q (w 0x207421888049243 0x7ac25849238e52 0xeb426f492583c6 0x1b2434144df88ea) (w 0x24a61128344924f 0x13da46cc8d90689 0x1ad4351492b90ea 0x13dc43786828d47)) (q (w 0x1b2434f492d893e 0x1b2628e86290d3f 0x93a341c8450d05 0x249c35d492f8342) (w 0x24ce23a84dc9263 0x177c49ac6b70b41 0x1a8249bc1630006 0x6dc10446a18d7e))) (q (q (w 0x81443483429273 0x168c2d080029277 0x168e35e86948b43 0x186e30d86bf0bf9) (w 0x1e8234ac89f05b1 0x16dc310493d8572 0x188630c86ba8b6f 0x24fe02880530969)) (q (w 0x18b2324c86f0c91 0x15e22d9c6970b66 0x96c2904697898e 0x24ae495820490df) (w 0x15e24a0c6990d0d 0xb5a4a1c57f0516 0x6dc250494584b6 0x1a1635f8684928f)))) (q (q (q (w 0xba44a4c4b70afd 0x25362db82d49297 0x195243ac8750409 0x190a32ac6350d6e) (w 0xe3431a86438d6e 0x894378438d86c2 0x7bc113894f8f36 0x253e41e894e92a3)) (q (w 0x10524a9c4b90ae1 0x12e427c495586da 0x25661b683d492af 0x10524adc2f70e45) (w 0x6dc3dc495d86de 0x25864a084a092bf 0x18d237ec6fd0021 0x18d61b08003126a))) (q (q (w 0x24d612a8259126d 0x1bfa469c8d302c5 0x1f824b1c7870572 0x11524b2c5970b3e) (w 0xfb422c496791ae 0x25ae337869a92d3 0x25b63c380690dbd 0x25be1d583b3012d)) (q (w 0x4744b8c85908a9 0x1afe35f85d492e7 0x1b2a430c86108a9 0x164c20f897591f2) (w 0x11142cb842d12ef 0xe141c4863492f3 0xa9c46f8120870b 0x13761d884dc92f7))))) (q (q (q (q (w 0x11424bec2490a05 0x138c1ef83c511ee 0x138425c849c92ff 0x9401b49818aa6) (w 0x260e2468508804b 0x196a4c2c0f10239 0x108c4c2865b8d7e 0x39421146bf81e2)) (q (w 0x13724c3c55f070e 0x1376284850103d2 0x107c34386990cb9 0x1162343c3870946) (w 0xf8408f869990b2 0x38c08e498980d6 0x26400f80369317 0x10b4211401f8136))) (q (q (w 0x22ec22a498d8aaa 0x12b24c8c421131f 0x19b24c9c393099a 0x994294466d92d6) (w 0x25ae092834084cb 0x265622c88f70781 0x13d234cc6990239 0xf7c3cd499787be)) (q (w 0x1b2e36585929333 0x21824cdc3150e39 0x18ec1b0499d885a 0x267e35d856c8c77) (w 0x15c24cec5551339 0x217c22849a1916e 0x72c44846c78d8e 0x9ac00581cc90bf)))) (q (q (q (w 0x26962db86d29347 0x18524d3c59305b6 0xa9c36986158c66 0xbdc16b49a98b26) (w 0x13d433684509357 0x26be30a82aa935b 0x26c622b8859023d 0x268a4d9c3df09f1)) (q (w 0x11fc016817f10be 0xa140b8849108fa 0x118c293852d096a 0x1d541b283a709a2) (w 0x22ec22b47558f2e 0x12440bf847e9347 0x14ec12f8528936b 0x26e62668364936f))) (q (q (w 0x26b4243841108f9 0x23543c784e307be 0x1e5c1b283a7075a 0x10b43aa8463096e) (w 0x1e7c3c8879b088a 0x1d563c987971372 0x15aa31bc63706c1 0x12124ddc4f50b46)) (q (w 0x13241b2437186e2 0x1d563cb8755137b 0x26e43cf85970f25 0x1cda3aac7970eaa) (w 0x3c43c449bf81e2 0x270e29c85789383 0x27160d683830961 0x1e244e3c0f105b5))))))) (q (q (q (q (q (q (w 0x272e0a386dc9393 0x108a4e6c8a90f15 0x18e41b049cf81e2 0x274622e85268c73) (w 0x115a363c6c70b25 0x274e03583c511ee 0x3c4072899b0f11 0xd8632a83609337)) (q (w 0x164a32ac66f0cbd 0x211432c49a5934a 0x4cc0a289cc8cb3 0x6b417189c8908b) (w 0x27262aa873704a6 0x12bc2568055072d 0x26964d282d6939b 0x109c21685790f3d))) (q (q (w 0x164c4ba842093ab 0xb840f181cc92eb 0x197c4df898c83c7 0x27243c4861f0cde) (w 0x14e43cf844505c6 0x15ba32fc52d0a4e 0x197c3c846218c42 0x118c25683830f26)) (q (w 0x140232fc75511e2 0x1ac08f49c9891a 0x276615c834493af 0x9ba44ac19d1129) (w 0x55c0c4426f82b6 0x150623b85408313 0x732232c15d08c9 0x5640e841cd82b2)))) (q (q (q (w 0x73e0ac81ce83a3 0x9aa136c15b04d9 0x11d426d426b82b6 0x226e0ad889a89b7) (w 0x78a4a7c339129d 0x5440de41e382b6 0x215e2cf8856837b 0xe421b5c35306d5)) (q (w 0xd541c7439186aa 0x6fe0a881be871f 0x14da245c46b0915 0x11bc29a453788de) (w 0x9760a9825c8a6b 0x1302262c46d0989 0xd5c20244c188da 0x6ee0a881ba880b))) (q (q (w 0x5e20bdc14f02f5 0x5542304179829e 0x117e0aa845e88c3 0x261244cc4491131) (w 0x11144c64985889a 0x21f62cd887c931b 0x220a4b4c59b12d1 0x54c30448838892)) (q (w 0x25fe2cd897e8c13 0x1afa4bcc55512f1 0xd541c246bf8ac6 0x259e2cf8966870b) (w 0x26224cac4471329 0x11144ce4989889e 0x1a662248698933b 0x26424d6c59b1359))))) (q (q (q (q (w 0x16ac0014991888a 0x16b62d680028b57 0xa2d2c5a50005 0x16a400145a78b4e) (w 0x16a62ef81628007 0x58a2efc5e102c5 0x17940b145e18bc6 0x58e2f381628bc7)) (q (w 0x15121c0c6410701 0x1acc2a245e58d5e 0x151635685448bcf 0x164a320c6d30b25) (w 0x1ad41c045938d9e 0x172633785c88703 0x172a2e1c6330b85 0x18cc2e845cb8c66))) (q (q (w 0x18ce35b86728ba3 0x17c22f5c6b70bd5 0x1adc2a245f18d6e 0x19be35c86748a8b) (w 0x17ca2dec6b90b79 0x1ae42d245f38d72 0x177e35c85de8b4b 0x17822d3c6b10b4d)) (q (w 0x1ac431b45e18d62 0xe34880028c6f 0x19122f1c6910bc5 0x198c2d546458cc6) (w 0x18e633186388b57 0x18322fcc6270bf1 0x189c2d6460d8c4e 0x55e0ab80108b5b)))) (q (q (q (w 0x420aec15d0021 0x56c008415982b2 0x189e3b2801082b7 0x42331c7750021) (w 0x1e0400846738e6a 0x1a463be80108ceb 0x42356c7790021 0x240b840118db6)) (q (w 0x3600681708013 0x1182007c00f02e1 0xd6422f417186b2 0x5c6234817088bf) (w 0x119222fc46908bd 0x1664449446188e2 0x1abe223897e88cb 0x2622358c44d0d7d))) (q (q (w 0x165c4ce46b3826e 0x1ade0c3826a8d6b 0x1ae6059837302b5 0x56a35fc0e71355) (w 0xd020adc00d0012 0xec428346cf85de 0x1b6e42e86288da7 0x128239ac6310685)) (q (w 0x16cc27c476585a6 0x9742d5860a8eeb 0x1de647e811e8c17 0x47c39b477d8792) (w 0xf3c02983988f03 0x7a4499439987a6 0x164a449c5010a12 0x1e6c48f89811282)))))) (q (q (q (q (q (w 0x7ac26d497f8f32 0xbf42d749898afa 0xbc42d98342933b 0x27461ff89d09357) (w 0xd0a4edc3ff12a9 0x117429649a19342 0x1dd63ba834293bb 0xd124efc06b0e6d)) (q (w 0x23543c746db8db6 0x43a4f0c383070e 0x2448949e381ba 0x14aa4f2c00d001e) (w 0x27a612989e787fe 0x1ac1f187790789 0x94c1ff89dc8ef3 0x137624684dc93bb))) (q (q (w 0x142425b821b1341 0x4724d0c48d0a02 0xe124f5c6d10bb6 0xd9c1e049ed8806) (w 0x27c6318834093df 0x15bc35f85130841 0x27ce19887888d7f 0x13d24fac11d0e6d)) (q (w 0x26242bc49f78972 0x10c407386be9313 0x27e6145857e8d7f 0x44c08780a90171) (w 0x27f6015841493f7 0xe1c04c80610789 0x1e643c5821b129e 0x13341d6831f09f2)))) (q (q (q (w 0x15f438e84b7076a 0x1144213842f13aa 0x217432788ad0d26 0x1e6c1ef84e30da2) (w 0x28061d284ac93ff 0x86c1fb89cb0685 0x219a4e5c5030a02 0xfdc31786dd115a)) (q (w 0x2792433c5011396 0xf5c43349cb8f2e 0x1e2c4e5848f0a02 0x14f4174831f0646) (w 0x109c26989d50afe 0x259a433c42f0e3a 0xc643c589e58282 0x123c10d81e71396))) (q (q (w 0xba428085070e3a 0x15e42bd83ab087a 0xd842024a0389a6 0x139c1c3897686c3) (w 0x281600c836a92ef 0xf7c27183c5107e 0x28264568450940f 0x1b1e27183df0d8d)) (q (w 0xfc00c85ad0c7d 0x20fc1e28a070806 0xf7c2ad841f0846 0x282e21e8364940f) (w 0x1e2c18f8a0d8afe 0x1e5c09681390e3a 0x266c506871c941f 0x14824cdc79701ca))))) (q (q (q (q (w 0xe0c20f4a1188ba 0x197c23183ff095a 0x28564cd87369427 0xd0250bc5af0d1d) (w 0x1a342604a19828a 0xf1450283c08983 0x286e1268508940b 0x18f4202835f1409)) (q (w 0x29c00185a50cae 0x108c20f803f0032 0x23d445c83c1078a 0x12b231ec4510cca) (w 0x14f42944a0588c6 0x287e1268350943b 0x1152510c5af0d01 0x28962b78a23914e))) (q (q (w 0x2812513c8af08a9 0xbbc4f24a298eaa 0x28141d289cc93cb 0x184c08e4a2b88c6) (w 0x28be3148344945b 0x5c2518c2f11215 0x157c3c84a338c66 0x28de2d786aa946b)) (q (w 0x2f405f8071126d 0x47c0ed82f9045e 0x21cc1a08345023a 0x14bc2a742f98c62) (w 0x1af41a0856f0566 0x115c33886670c62 0x6f24d0c9a107ae 0x268251cc5e10bea)))) (q (q (q (w 0x16d436849a1891a 0x28ee12685068b6b 0x15e251ec02d0311 0x28f423e4a3f89a6) (w 0xacc1a24a3d88fe 0x290e159854e9483 0x291626483f70a01 0x2902523c4c90959)) (q (w 0xeac1b24a418c62 0x292e26485009493 0x293626789250afd 0x22b422c81330dfd) (w 0x293e27183df0da2 0x25f433887350f15 0x79c1eb89cb08b2 0x14fc50782e90436))) (q (q (w 0x12342bf85030a02 0xd0239ac4c70d2e 0xcb43c54a0f85e2 0x294e178834294a3) (w 0x15fa52ac2530561 0x296625b8a57863e 0x296e29f82c30a9d 0x294a2f7c5ab0bdd)) (q (w 0x146a52ec78b107a 0x11f252fc6cd0d46 0xc8c2bf4a61890e 0xbe438e4a63899e) (w 0x1e5c1b2899b087a 0x15fc3a9878d0f2a 0xbe6318834105d2 0x13ea480c4e31201)))))))) (q (q (q (q (q (q (q (w 0x11e425649ab9356 0x299e22e84ae94cb 0xf7c25c85111375 0xe1c273879b12fe) (w 0x1e442ad842d12ee 0x121c24687990f3a 0x143449389808a23 0x12e427a89bb0d26)) (q (w 0x1444246879b07be 0x139c3ce855b090e 0x1e442168799070e 0xc8419189ca8a1b) (w 0x1cdc07881ba8a23 0x25fe4e0873692ef 0x140423e83d713dd 0x270626c857e9377))) (q (q (w 0x18d24ddc9bb0f35 0x24401783790076 0x100c4ef80930786 0x1e544c6841f0802) (w 0xd941cd87530f1a 0x156c37f81430f2e 0x23d433885c30f3a 0x10b422886651172)) (q (w 0x10044f6403b8f22 0x1e5c43584ac8787 0x14c4052838493bf 0xf0c2ad851b0a42) (w 0xe1422e89de870b 0xbc01983c30842 0x1a7c01d83bf0126 0x19940a185c31172)))) (q (q (q (w 0x86c22886dd0ce2 0x140428183d707ee 0x1e5427387990992 0x1b1c3cd848d0ea6) (w 0x10b437f879706ca 0xbe3ce87910ab6 0x1e2c36e83f71435 0xbc35a81450286)) (q (w 0x1e6c24683650dfe 0x1e742ad87970d8e 0x2da017c791085a 0x45c06c80d504f2) (w 0xce05d873701ca 0x238400185c5082a 0x1004201836706f2 0x6401f83ff0a1e))) (q (q (w 0x263420f83c1140e 0x156c3a9878d0d5e 0x23d433885cb0b1a 0x199c35e86651172) (w 0xee21683df08a2 0x105205bc0bb13e9 0x211405b40d594ca 0xe0c1ff841b01aa)) (q (w 0x1084198897e816f 0xec3ce855b016e 0x199425b88731172 0xf7c22889ad0ce2) (w 0x121c286848d0f36 0x1e1c2c68791085a 0x1e7401786ff0a86 0x238c1bc80328077))))) (q (q (q (q (w 0x168420a88e10b8a 0x143c20084030006 0xd9c00c803f07fe 0xf041e2898d083e) (w 0x172c47a88b90d7a 0x114433886650cce 0x156c3a9878d0f2a 0x27ca019c58d085a)) (q (w 0x142410d896705e2 0x1bfc50d878b028a 0xf7c1f0879b0dba 0xcc3ce40b787ae) (w 0xda424483808067 0x169c31b85e10062 0x12fc17981bd0bea 0x106c2b588e105b6))) (q (q (w 0x143c20084030a2e 0x156c3a9878d0f2a 0x259a018c389070e 0x26fc21040d585e2) (w 0xd941cd855b0062 0x19a43ce86ff0f2e 0x199445c86710b6e 0x10b422886670d7a)) (q (w 0x294c52840318f22 0x86c1fb86dd0286 0x1e6c26485030a02 0x18c419887890062) (w 0xe1c3cc84510ce2 0x150c3c380b70066 0xe6c37f803b085a 0xbc3cb879d06ca)))) (q (q (q (w 0x7c41e402f8f22 0x52c3c5825112ce 0xcb442282e9124a 0x29241d2843d0766) (w 0x13344ea85790af6 0x1e6c37f87930f2e 0x128c2fb89768063 0xfc20185150b56)) (q (w 0xf04211841f0032 0x199447a88b9124e 0x1abc4d684510976 0x16342ad87530f1a) (w 0x14442be401987be 0xce213842f0e3a 0x1e6c01887990032 0x121c2a3848d0922))) (q (q (w 0x1e4c017879f0f22 0x1e5c1b285430f0e 0xffc21240198f3a 0xd9c05d88b9082a) (w 0x11644ca86990cca 0x1b74522879b07be 0x211439b899b0d66 0x1e7c3c8855b099a)) (q (w 0x1e5c1b2858d005e 0x265201dc79d0dfe 0x1bfc23e8367108a 0x23ac3cd40b78b1a) (w 0x118405b83d707be 0xbc3cf80190076 0x663cb83650f26 0x151c24684910061)))))) (q (q (q (q (q (w 0xaf417685a88063 0xbe42d082d9057e 0x19c405e80bf0b6e 0x1e6c1ef84590d32) (w 0x1acc36e8031148a 0x21143c587371336 0x1e541988789065a 0x1e1c2ad87530f1a)) (q (w 0x6b41c486ff0a86 0x1e741b284cd0962 0xe1c3cc83830f2e 0xbc3cf87910032) (w 0x14442c040198f26 0x109c21784b70e3a 0x1a4c1ef86c709ea 0x1234248885d0f36))) (q (q (w 0x156c24385471202 0xbc3cf879d0f22 0x1e442ad8a4e8063 0x292439a403b8f3a) (w 0x1e5c01d879b1142 0x1cdc017879f0062 0x20fc26c89ba8077 0x11f44da83671396)) (q (w 0x1e7c3cb836514b6 0x1b443278031005e 0xbe3ce87910ab6 0xf043cd83d70a11) (w 0x28f41b38199107e 0x193c017847d08fe 0x1e6423084e70da2 0x1e743c8855b0076)))) (q (q (q (w 0xec3cc402f8062 0x643c8802f070e 0x199c22840198f26 0x284c3cd88f907be) (w 0x10b4017c755091a 0x197a018c7910b12 0xc401dc8530822 0xf5c28340318032)) (q (w 0x1e4c018879e816f 0x1d544ea802e8063 0x1e4c29c803b0b12 0xbe00c80310f22) (w 0x1e3431e848d1331 0xc62c4858d0ea6 0xf7c17cc4b91359 0x64285803086d3))) (q (q (w 0xe063cc842d070e 0x14ec3388a410a9d 0x92c0a289cb08aa 0x14243c5821b048a) (w 0xf843cd86dd1436 0x1e3431e83d707be 0x163400c850b0ea6 0xe1c37f83858b12)) (q (w 0xe061c0842d0f32 0x1e7a1c4c2f11341 0xe0601787930702 0xc601884910065) (w 0x5141a088af08b1 0xba418f83df0f16 0x219c2be871d0f36 0xe141598427085e))))) (q (q (q (q (w 0xd9437f80310a9e 0x1e641c3850b0f2e 0x15f2018c0190a72 0xc41c0438583d6) (w 0x122a017c02f0f26 0x472018c53506be 0x22b4344435f8182 0xbe01787908703)) (q (w 0x240420dc8450d69 0x106a01dc6ff0076 0x1bfc01d879909ce 0xee01787930032) (w 0x14aa20dc3df13ed 0x1e42244c53b04c2 0x281201dc79f0076 0xd9426689c3074a))) (q (q (w 0x12ee00c803b0f2e 0x12443cd80330d8d 0x14e40178793091a 0x1e642af80190076) (w 0x280c3cd450d8976 0x14e401787930d8e 0x1e2a287c0190076 0xb2c4ff82e912d6)) (q (w 0x109c01988670afa 0x14342a782b30a1e 0x6401d85390f26 0x139c2af885d0c52) (w 0xd9401784bb0f32 0x110200cc7910f2e 0x14e44e1857b062a 0xce1c988d4805f)))) (q (q (q (w 0x1e2201dc2f70d7d 0x12ee19588a91102 0xd143c4833112c5 0x12ec3c5883d14ba) (w 0x18c4439888500c2 0x1b74338836d0286 0xfc41f984510f36 0xd9437f803307ae)) (q (w 0x1e4400c878f0f2e 0x14544c044bb8f3e 0x12344f0879b083e 0x115433288b9124e) (w 0x1e7442285510d6a 0x14363c887990f3e 0xf5c1f882f90f35 0x1e5c1b286ff0a1a))) (q (q (w 0x121c3cf80190f1e 0x247a17cc4bb0f32 0x1e4c25d82f9091a 0xa442484b085f3) (w 0xfcc1b6848307aa 0xd941c98033075a 0x12ee00c878f0f2e 0x1e3c286c36d08f9)) (q (w 0xbe425d84610032 0xe941d3857885f3 0xeb42bc44bb91aa 0x643c784bb1492) (w 0x151c3cb836505f2 0x272c5248a4c8a1f 0x120c1c9817f11aa 0x14341b68a5b08c2))))))) (q (q (q (q (q (q (w 0xd943ce85430f0e 0xcc3c745158f2e 0x23ac48f45318032 0x14c642288610a62) (w 0x12c402882df0399 0xdb44428a4d0afe 0xfc41d183ad123e 0x211443085311492)) (q (w 0xd9437f850f0a2a 0x1e4c00c878f0f2e 0xbe63ce855b05f2 0x1e42287c0610f01) (w 0x177c30242f985f2 0x1f44894235846a 0x190c1c7453180fe 0x9dc29b45c591c6))) (q (q (w 0x15ea28dc51b0a42 0x48439b45f5899e 0x18f633684f88c0b 0x14ce29982570a39) (w 0x181603080bb0c09 0x291a028c05107a1 0xc644e546438726 0x8bc2d7465f863a)) (q (w 0x197c2be46698456 0x1afe13986088d3f 0x28a4363c39306c9 0x1b7600c878f0f2e) (w 0xa40c4473585f2 0x26044e8841e8eab 0x1aac01847818aa6 0x76c018c5af0d02)))) (q (q (q (w 0x9fc27a84f9032a 0xe0c3c08790832b 0x1e540ca83d711aa 0x249c45c850b0ea6) (w 0x15c4335891d0cca 0x199c35e856b0a5e 0x1e3c3cc85530972 0x1bfa0cac79f0032)) (q (w 0x1d4e22a86ff908a 0x1e4c39a891f032a 0x107a0cac79b05f2 0xf4c4f0860513b6) (w 0x199445c867110e6 0x1814442473586da 0x18161b6879712aa 0x1cdc3c0c3ad1335))) (q (q (w 0xe0c1ea853107fa 0x22e439a841f0842 0x101c3c8836d0cca 0x19c4439860507fe) (w 0x1e3c3c986ff146a 0x65436e87990032 0x6563c9875305f2 0xf4217cc3a506c9)) (q (w 0x28dc29a43fd80c2 0x1cd61c9884a8a63 0x123446a83a70a01 0x1e261b2875387e2) (w 0x65400c878f0f2e 0x1e561c983ce832b 0x22023ccc3f106c9 0xdb41cc484592e2))))) (q (q (q (q (w 0x219e141826a9097 0x1162470c48f12f9 0x240627a88eb8cda 0xdc2489c48d0a19) (w 0x10b43c84371830e 0x24960ca87930f3e 0x14442c083ad0975 0x14541b285470922)) (q (w 0x102430244bb8f2e 0x19c443980190f1e 0x181636388d48a2b 0x1b1e00c878f0f2e) (w 0xd9444283f3010d 0x2c363836d0f2e 0x643c78515000e 0x11641eb86048a2b))) (q (q (w 0x643c787970a2a 0xe9c2bf45158f26 0x11641eb88d51096 0x21740cf86650a22) (w 0x118448f848508fa 0x12ec3ce855b0a2a 0x1e4c3c8842f0e3a 0xdb40ca8427124a)) (q (w 0x120a25dc0190f1e 0x144424785030332 0x244a288c4c70afe 0x109c25d851108c2) (w 0x1e44217871d124a 0x1e3c1b68793032a 0x6640c444bb8032 0x14561d683648a23)))) (q (q (q (w 0x143a302c6dd0975 0x23541e983a7142a 0x1b1e1b687911096 0xd9236ec79710d5) (w 0xf5428787370f02 0x1e443cb86c70dba 0xe9c4e1450f86da 0x11641eb884b11aa)) (q (w 0x1e3c28785d30cca 0x65421387930032 0x6649284bb0c0a 0x25a40cac66d09f5) (w 0x1bfc00c44bb87da 0x22fc16c40198f26 0x124c2a3869e8a1f 0x197c29f857c8c0b))) (q (q (w 0x142426a82491396 0x15ea34fc6050a02 0x151c1b2865f0762 0xd92363c7970926) (w 0x1b1c28086dd89a6 0x167c3c587970d3e 0x165c3cf859b0f36 0x1b1e36e857e8d3f)) (q (w 0x197a358c0c10d61 0x181436e857f12fa 0x167c3c587971492 0x165c3cf859b0f36) (w 0x15e2302c7930d3e 0x3044bd465f9492 0x1bfe29e857a8d3f 0xb6200cc6050031)))))) (q (q (q (q (q (w 0xec428046058b6e 0x151c280471d86ca 0x15ea3c0c4d30af2 0x15042a7479383d2) (w 0xfb431e89688f2f 0xa2e145854e8c7b 0x1ec23cdc0e70841 0x10b406a479f8abe)) (q (w 0x22fe21687a881ab 0x22c621688b114a5 0x2212489c2f70ae1 0x13844ab492586de) (w 0x254e2a9895292af 0x8124b1c5b312ad 0x3b42d6496b90d2 0x9ec2b7497781d2))) (q (q (w 0x16a24bdc2fb0682 0x294a4bec21d0442 0x25fe17885570d2a 0x16aa4ccc563139d) (w 0x27924cdc0eb01de 0xaf41a049ad885e 0xfdc47f49bb85d6 0x874110816291ff)) (q (w 0x273e1c9884c937f 0x1ebc007800d0eb1 0x27563d7836493a3 0x83e014820f0a21) (w 0xe62288c8d50f4d 0x120c1078505074e 0xf4c1e784e10f66 0x12343d884e70f4e)))) (q (q (q (w 0xe663d884e10f66 0x2742282c42f1321 0x117453049d18012 0x1234525836493b7) (w 0x120a4efc3990f5e 0xcc3d349e1841a 0x277c3d9836509c6 0x1aca019c7af0732)) (q (w 0x1ea439c858701e2 0x1ecc3d583f70dbe 0xe8c47687a109c6 0x13ac3c38033075a) (w 0x22121ccc7af06ca 0x21cc3d0888100c2 0x25a43c3867111da 0x1ecc36f84e5026e))) (q (q (w 0x21ac1f883ad07e6 0xcc2c887af06ca 0x1eac39c83990f4e 0x1ebc3cc43998f52) (w 0x139c3d384e10f66 0xdb401983990f62 0xba42bf87b68067 0x19c4318834314a6)) (q (w 0x1e8c3d0814708b2 0x86c11e88ed0dbe 0xf5c52483a307ee 0x161c26489c90a06) (w 0x1eac27587870b22 0x1ec427187b3091a 0x1ebc01987a709ce 0x11fa019c7af06ca))))) (q (q (q (q (w 0x12dc05b439982fa 0x16462ab8a30816f 0x1eaa4e8c7af13a1 0x924efc7390266) (w 0x26604a80990346 0x279618d831713a1 0x2a608780a90225 0x6a604d81a9003d)) (q (w 0x27b60f381e90afd 0x1d6603f807d0eb1 0x27be130853b0a51 0x27ce072844d023d) (w 0x1c6a4fac2b90e19 0x1fc1e9413f827e 0x5cc10349f786de 0x255c0db887493ff))) (q (q (w 0x280e1d183f890eb 0xd1234ac6950685 0xa14135460f8c1e 0x24da503c52d0a4e) (w 0x258c5294a1383ae 0xae430749638466 0x12140cf81888c1f 0x6dc40b4a1588fa)) (q (w 0xbbc09e83429453 0x27d64fa87aa827b 0xb52514ca290f81 0xdb42424a318c36) (w 0x28de1b68a14946b 0x116e4ab866d08b5 0x15ec520c3b10881 0x17c42d44a458afa)))) (q (q (q (w 0x147e350851e8be3 0xa92350c6030405 0x11cc2864a4784b6 0x89c4ec4a4b88e2) (w 0x29361b6888493b3 0x120a434c8690405 0xac2424a4f86da 0x89452940298052)) (q (w 0x2946246847e8057 0x297612a82f305a9 0x2986135816f06c9 0xa0c25982e104d5) (w 0x13342bc857b074a 0x149c059836505c3 0x9aa259c5390a52 0x12cc0b78475005e))) (q (q (w 0x14a429380b305c2 0x11d41b2402f8a72 0x2cc53082e3095e 0x12d2170c5290a4e) (w 0x2852259c4af074e 0x298600281c90822 0x5640c286b90909 0xb8c135816b039a)) (q (w 0xb842598a610166 0x24aa170c5290a4e 0x1b6235cc59d044e 0x1b9a495c06d00ee) (w 0x2986495874100d2 0x24062cd83df1201 0x1b8a532c0770bb9 0x29a63ea873d026e))))))))) (q (q (q (q (q (q (q (q (w 0x29ae3a080e30e49 0x1152480c4e31201 0x3044274a6d8876 0x29c62ca84f494df) (w 0x1f42539c3df0789 0x166c4cb4a75844e 0x25364a68640932f 0x1cf253bc55705e2)) (q (w 0x19d253cc7d100ee 0x29ee414800d0012 0x1d24004800d0ce5 0x1d8253ec749001e) (w 0x1f64004800d001e 0x24ce1d6893294ff 0x1212540c5030a12 0x118c23f4a8388c6))) (q (q (w 0xf841f687fe950b 0x10b42178730950f 0x2a2647a83c48e63 0x5c2545c4c70a05) (w 0xe1c1e04a8d8cf2 0x2a461c383c4951f 0x1cc4393843b1021 0x2a4e29c857a8e63)) (q (w 0x279a26dc3b109b5 0x1cc449149e78a5e 0x248e25c874a8e63 0x136e2bd84db0af9) (w 0x2a5650583ab0881 0x13ea54bc42d0e85 0x1fc3394a9989ca 0xf7c22b407f80fa)))) (q (q (q (w 0x2a762aa87429537 0x2a7e122824b14f9 0x2a863a7855b0e85 0x142426a819914f9) (w 0x27e434b4aa38a02 0x2a542bf4697898e 0x2a56246850293f3 0x1d244fc8aa583ce)) (q (w 0x2a9e26a89c909aa 0x15ea3cdc5630f35 0x15e2554c53f061e 0x1b72555c7490dba) (w 0x118423f4aad8e92 0x2ac6143854e955f 0x1d245248aad0a01 0x2a8c23f4aad891a))) (q (q (w 0x2284555853908c2 0x167c46b84589547 0xba44448745028e 0x1cf41eb874913f2) (w 0x2a7c12484fd0db2 0x140a54fcaa30436 0x1d2454f8aa38dba 0x2a7e556848d14fa)) (q (w 0x2aae29f8ab10b01 0x12345568a9f0dba 0xe1c3a14a9f8e92 0x2ac61c38422955b) (w 0x15f206ac88901a9 0xe9c1b24ab38642 0x81401f82d8956b 0x13a42b088550c32))))) (q (q (q (q (w 0x6dc24f4ab7836e 0x2aee248847e9573 0x2af61b984070ce5 0x80c530821b012d) (w 0x14243a64abf8412 0x1b6449583c707c6 0x164a04bc4eb012e 0x217c0e643e38aae)) (q (w 0x124423f802d02fa 0x19ca495c46314fa 0x11fc51e802d04ce 0x24ac0b281c10a8e) (w 0x14ec3a483650966 0xb655e84630a5a 0x118c0168abd0a4d 0x227644e88f0805b))) (q (q (w 0x97c4da8a7d099e 0x118c29c802f0a52 0x12d43a48ab49257 0xb40e28ab5895e) (w 0x97c4da8a7d08c6 0x12cc1b24abd88c6 0x1d2429d826b10be 0xb4005800508c6)) (q (w 0x118c55e82e1157a 0x25c45a8abe90bf 0x137c39b8199033a 0x7940e4804d14fa) (w 0x5cc4738741035a 0x25e2318ab4809b 0xdb41b388890099 0x11fc02a8a05127e)))) (q (q (q (w 0x25c0e28a7d0922 0x14a429d892b005a 0x28144de846310be 0x1d24016809700aa) (w 0x28544db8a7c805b 0x67c00281c9038a 0xb44298463090a 0x2cc0c28672809b)) (q (w 0x27bc2938529039a 0x118c242816b0a76 0x19ca04bc04d005a 0x137e05981858d6e) (w 0x13426f85470a51 0x67c04b8a7d0386 0xb44298463090a 0x1c1338a1489bf))) (q (q (w 0x14b20c2c485030a 0x7040e1818509be 0x67c026809714fa 0xb44298463090a) (w 0xf42016c463156a 0x231c3ea404d8102 0xc8c2c0409792ca 0xae436d41859416)) (q (w 0x20ca0cfc1450b3e 0xc5c53e44df870e 0x90c53e46738636 0xb2453e46b78492) (w 0xb43a746db8596 0x217e4de8a808e6f 0xd7a463c4931501 0x51c3a2435f824e)))))) (q (q (q (q (q (w 0xf42447c88f0db2 0x25b404a87a70752 0x24ae3c3806100ee 0x1edc49fc4cd0afd) (w 0x6dc213843b0f62 0x17fc332820508aa 0xcc08f85d90ba6 0x1eda4b2c12d01c6)) (q (w 0x1e043d487ab131a 0x13242588383074a 0x8140d681b70f62 0x17542ec88f90bfe) (w 0x86c126896d023e 0x38c019832f0f0e 0x1ce4093832b0f42 0x941e947818e02))) (q (q (w 0x25b449587a7048e 0x1e1c1a7806100ee 0x2592012c739065e 0x1e043d987ab0b36) (w 0xcbc3c383490436 0x9419587a10e72 0x1ea42cb88448f03 0x1ebc2138a0b0f6e)) (q (w 0x1ecc1ef87a6908b 0x165c45f84549257 0x6dc3d8893f0f6e 0x174c2ff8665040a) (w 0x1ea245fc0330bb2 0x4cc42288bf1102 0x943c0871f0f56 0xcbc3c383490436)))) (q (q (q (w 0x1c0419587a10e72 0x1e9a012c7af06ca 0x1e1c03b896d07e6 0x47c4f1871e8f03) (w 0x19c4439878112ca 0x15fc3db859708b2 0xebc1d687ab0266 0xf5c52483650e02)) (q (w 0x86c3d78889004a 0xcbc3c38349069e 0x9619587a10e72 0x1e9a1a7c3ad0961) (w 0x13a4445478180ee 0x222e28a89f8908b 0x22fe1778141119d 0x29a2012c32d0049))) (q (q (w 0x1664529488f911e 0x25962268998919f 0x265a4abc59512ad 0x3c0ad496d89c6) (w 0x265e2ab8a5c82b7 0x261a4a9c59512a5 0x113c4eb49878896 0x220622688809333)) (q (w 0x29ca4ebc8890031 0x111c48049e389c6 0x28162cd8a9a9203 0x2862529c5611571) (w 0xd5c1b04a198b3e 0x106e2cd841a86c3 0x258a2e2c3550b89 0x5b40c249638b3a))))) (q (q (q (q (w 0x29760b288c6830b 0x1de2343c44b0d0d 0x16544d54779889e 0xda622383689357) (w 0x18f2458c4451161 0x16644bd463d8b36 0x116e2ca845a92f7 0xea43ac4e910e9)) (q (w 0x14045403b8ab6 0x111c4f140898112 0x278e2238a048117 0x106a502c4e914a5) (w 0x11144d6441b89ce 0x25fe2cc897e935b 0x2762015c5990055 0x139435c49d98b3a))) (q (q (w 0x1a1e27386868d73 0xda23bcc4e30ef1 0x167c458436989ce 0x16462cc85909163) (w 0x21d2529c59914ed 0x167c1c448758b2a 0x26862cf89a08713 0x1ee2d385c100f5)) (q (w 0xfe24fec02713f9 0xf8437a4a69875a 0x11d44e64a739006 0x11cc23a850294ef) (w 0x2a6e246854e9503 0x2ad633386bd12a5 0x12bc25680550399 0x2886510848a9573)))) (q (q (q (w 0xed628083b51125 0x572449c4930a11 0x11c4004800d001e 0x2afe0078156957b) (w 0x16b2311c5e30c45 0x278a06fc0e101be 0x2fc2d640e1956a 0x2b061238a7c956b)) (q (w 0x168e4a985a312ad 0x1b62561c4910a9d 0x279c2b74ac58452 0xb43a549e78842) (w 0x1e5a564c74f158f 0x153a565c2cb0922 0x96c1534acd8596 0x2b341648abc959f))) (q (q (w 0x3c37e4acd8a9e 0x1c440048711001a 0x3400486ac8dfb 0x562568c821001e) (w 0x1da2569c00f0012 0x1fec007800d0012 0x2b5644585088ed3 0x2b5e0b482490926)) (q (w 0x2b56246891b15a9 0x220456cc0e30e4d 0x123451e4adb823e 0x2af4012828f15bb) (w 0xcbc54d853f0486 0x2b7256acad515ae 0x2b7e1478ad783de 0x2b7c4e5c32f1395))))))) (q (q (q (q (q (q (w 0x2b5418c831d157a 0x2b7c19689d095bf 0x2b7e56a8319063a 0x124c2a7857511c1) (w 0x153a2bacadf15aa 0x23dc22948e18a72 0x1fdc1c3880488a7 0x2b7e2b082d895ab)) (q (w 0x272a56cc0f115b1 0x15d416582c909aa 0x2b840f78a3c95c3 0xb2426a8abd091a) (w 0x2b862ba82cb058a 0xb2c55e82c515ad 0xb244e585750592 0x140a162c5750596))) (q (q (w 0x15643e345498a92 0x15242bd49cb8aba 0xb1418e82430aea 0x243b842c595c2) (w 0x17a2a4c00d001e 0x12e089810d0096 0x17e07380f10e35 0x1e9a2bac4e7151d)) (q (w 0x1baa547c7b11522 0x2202548c12f0266 0x4256bc20510f2 0x20542a44011801a) (w 0x29ee0078a7a8a93 0x2b8610288b50789 0x1902571c06915ad 0xfd428446a18d42)))) (q (q (q (w 0x278c03b885a95cb 0x1df6227877c90b7 0x284a1f1c59507c5 0x2b9e10382030082) (w 0x28721afc0e306bd 0x89c1a1426184c2 0xae4098834095d3 0x2bb60c8848a95d7)) (q (w 0x11bc0c7827b02c5 0x2bc603b87f695df 0x245e2758077122d 0x97429a860d0d55) (w 0x20f43ee425d84ee 0x13a43fe427792a2 0x684128460d89d6 0x254625c8a04907b))) (q (q (w 0x108a579c00b04d5 0x2b8a57ac5630a1e 0x2862571c4e9036e 0x10cc31c4af78c62) (w 0x267617d899c95f3 0x6fa57dc6690d55 0x10cc31d4afd8082 0x2bec29a4aff886e)) (q (w 0x2bf4103453584f6 0x10dc57c4afb8406 0x28c6518820295f3 0x5ea57ec67702e1) (w 0x2c061018205002e 0x2c0e2c783e908b1 0xe320bcc01b02f1 0x10b421b843307be))))) (q (q (q (q (w 0x22b44a989571606 0x18b431786bd123a 0x2c021c6c3430c56 0x130a21bc5a90bd6) (w 0x250424f43a18742 0x2c0e21684568987 0x1682582c1991479 0x5f455d4b0781da)) (q (w 0x13062f084c09577 0x138425c84c307c5 0x181432044c38aae 0x13241c984b08c0b) (w 0x15c424c84229613 0x1af447c89e68933 0x16541f68b0293cf 0x2c2e4bb863a9607))) (q (q (w 0x28b2586c0c50b41 0x165c22480f1085a 0x2c462478a8a961f 0x14da589c42f0f35) (w 0x17ac2d445378816 0x2c562638a948bd7 0x15f24a2c55d1289 0xa5416b4b178a72)) (q (w 0x18644a24b198682 0x10bc2da4b1b8c52 0xf5c4e44b1d8ac6 0xa7c16a4b1f896e) (w 0x2c8642a86190406 0x119414a82991461 0xbc42ab8b210c52 0x28c61268ae4852b)))) (q (q (q (w 0x2c86104811b0555 0x16a4583c0e9160d 0xbd40bb81751647 0x269c16a89971642) (w 0x19042db86150c06 0x30c5864b218aae 0x13a40db894c961b 0x147429b8520929b)) (q (w 0x18cc29bc6ab08be 0xba319c5a90b5e 0x1bc2d5402f88c6 0x2cc13546ab80e6) (w 0x14de33c853684d7 0x13e427b837b0915 0x141a592c1db03be 0x21e41024b27898e))) (q (q (w 0x10b407889e69653 0x155c07888db0aae 0x7840f484b091b7 0x2adc1c684a093cf) (w 0x249c2ab81b70972 0xbc411383430c52 0x135c1b2438d8b3e 0xfdc1b244d78a0e)) (q (w 0xb5226bc4d7156f 0x29435f4b2b836e 0x2c5a35fc2d905aa 0x1b41e24b2d9416) (w 0x118c12f8a1c965f 0x1afe35f834084bf 0x1642262ca170989 0x220250bc4e5044e)))))) (q (q (q (q (q (w 0xe1c4a34a1d80ee 0x2b7a4a3c4eb0ac6 0x186e0db88450c36 0x200242fc85f0a05) (w 0x202a598c83109ce 0x203a599c5530aaa 0xd9c2414b358aa2 0x2ce62478ae4966f)) (q (w 0x2cee09088790411 0xc0259ec02d1209 0x15542b743018c46 0x155459a4623885a) (w 0xb60168906966b 0x2a92483c2b50b51 0x13ac5324aa583d6 0x2cfe270880c94cb))) (q (q (w 0x2d0627384e10ffd 0x1bc25a1c48d0f65 0x2a1e54386e707be 0x2cd4408855b1071) (w 0x25ce0728972966b 0x266a5a2c4910905 0x165440c4b4780e6 0x1e063c087389693)) (q (w 0x4825a5c173166d 0x89c4854b4d80ee 0x2b4e0068ad2969f 0x2d462ad855f1061) (w 0x2d4e189830f0a91 0x20a24b9c42f12e5 0x157c40b4b55922a 0x29ee4148a7a96af)))) (q (q (q (w 0x2d663fa855f0ff9 0x2d6e27584e50ffd 0x1b8a4d9c2271365 0x23725aec7d100da) (w 0x19b44f14b5f8882 0x89c53c4b619366 0xf7c0ca89e296c7 0x2d961c3898c832b)) (q (w 0x2d9e37a842d0dd1 0x21da54bca970ea1 0x18ea5b4c9e3115e 0x27aa21ac439086a) (w 0xd0a21cc0f10ac6 0x230431482d903ea 0x7d62c585d50ba6 0x2042534ca691529))) (q (q (w 0x7fc4bf4b6b8aae 0x3c40fa888103f2 0x7cc44041ff85e2 0x1b442c886050bb6) (w 0x158c07882f103fe 0x23e41ce842283e7 0x7fe21586cb0b6a 0x2d444058559101d)) (q (w 0x15664ce8afe873b 0x46004800f0021 0x7b24cec28502b5 0x3c43d041ed85d2) (w 0x2dae2b18b6a96a3 0x245e14c829b122d 0x16e631482a30b71 0x2c625b6c37506d5))))) (q (q (q (q (w 0x17542e988c10c52 0x2ce61258b389633 0x2d3a0f9c59903e5 0x96c4d24b4f8b3a) (w 0x173407b4b6f8a86 0x1cda07bc0a70b4e 0xf0c21045cd8a86 0x157c41943c38846)) (q (w 0x203239bcb331022 0x1ffa599c82f0abe 0x1a425b8c7fd0972 0x2dce0068009001e) (w 0x234a5bac1410e49 0x234e3bd88230fde 0x2dde419842d1015 0x16aa5bcc53b1535))) (q (q (w 0x153a5bdc0f301ea 0x156c3e94b7d8a76 0x2e06096872296ff 0x1c8a4e3c1b7138d) (w 0x134c4e44b83885e 0x2e1e2178986970b 0x157c077838b0849 0x6940f08ad28717)) (q (w 0x3c2a186749713 0x19d64e88009001a 0x1d3c5c5c5430e71 0x20cc162882e971b) (w 0xe1c0728778971f 0x2e461218abc8ef3 0x124418e83191579 0x1d2c2b0873a9727)))) (q (q (q (w 0x4b409b86d6972b 0x5ac18c84da8daf 0x2b16562874c972f 0x1f325ccc5570f8d) (w 0x20da5cdc5610aa6 0x20ba5cec59b0b2e 0x1d425cfc7c9036e 0x1b625d0c7cd1102)) (q (w 0x1cea09fc6d7027e 0x2dba36bc7bd00ee 0x15743a74b6f8aba 0x22f65b588bc9747) (w 0x1ce25b5c12d1315 0x158c3a145cd8b9a 0x11d455c4ba58e76 0x1c540a287dc974f))) (q (q (w 0x156c2b187ca9753 0x4e409987049757 0x1efc2ae880e975b 0x51437c4bab9756) (w 0x156c38b4baf8272 0xc8453f4bb18e16 0x34004876c9767 0x4b437b400f801e)) (q (w 0x4ec38d4bb58266 0x2dca5dacbb50df2 0x157c5584b73904a 0x3e404800e9563) (w 0x1be2008c6ed0021 0x1b52376c1370286 0x1bb637686d90266 0x1c925dbcb711005)))))))) (q (q (q (q (q (q (q (w 0x1cb25dcc7090276 0x15c25ddc7150276 0x42a5b8c80316e2 0x9041a840b98172) (w 0x2e6c5cc410b8292 0x56e0ad88ee9733 0x20ca5dec4c71571 0x218a5cccb9b1732)) (q (w 0x2e844084b9b87be 0x42e18d810a9743 0x10b409989711309 0x1f34078881092e3) (w 0x1ba407886e0977f 0x2f06090811d00d2 0x32e06480cb02b9 0x2f0e40083e10de5))) (q (q (w 0x2f163e681b71065 0xd42565c1671595 0x2a22184c3090292 0x2afa544c66507c2) (w 0x1fd2004c00d0012 0x47403b86d701e2 0x1e4c26d4abf8242 0x17d618e85f48f27)) (q (w 0x231a086c1490219 0x1c22463c1650492 0x3943df4bc787be 0x8a425d4bc98e42) (w 0x225e44b82049797 0x9da5e6c9531019 0x53c577427783de 0x291e2a18a4695df)))) (q (q (q (w 0x2c4a2bac44b0ae9 0x11245b54b13888a 0xe2e226838a96d7 0x2b3a226c55f0d0d) (w 0x167443b46878a86 0x2b3e2228b0290ef 0x244a581c5611655 0x11ac51049138aae)) (q (w 0x25362b0894c9443 0xe82260c46d0981 0x163414a43a188da 0x6562718194852b) (w 0x245a4d9c4eb1365 0x157c4e3458f8b1e 0x4a60948778922f 0x22fa262c46d0989))) (q (q (w 0x112451647798b3e 0x22fe2758ae08893 0x216a25dc59b0975 0x57c5924447888e) (w 0x24d60a9893490b7 0x2d8226bc16d09ad 0x167c5b449c789c6 0x25ce2228972945b)) (q (w 0x7d2227c44f14c9 0x155c1c441f58b0e 0x217e540885e8713 0x12621c6c4e90719) (w 0x156c1e144998aa6 0x111622288da8787 0x2ac2311c5970c45 0x166c0ca48db8896))))) (q (q (q (q (w 0x26ce2ce89b2832b 0x271a26bc24509ad 0x4b44b949c78b3a 0xf0e22583c292e7) (w 0xf12222c5970889 0x10244fe444b87c2 0x2ac60f28ad294cb 0x205a282c0e70a09)) (q (w 0xc5c2a44ae18972 0x262e093898a964b 0x2d9a093c1270e51 0x6b416c4b2b87da) (w 0xb5c4f4879a96c3 0x186a3cdc6191172 0x40bd461b80ee 0x54c2ef86090bda))) (q (q (w 0x11a42368a048003 0x76c13a818d0002 0x211448b8adf0412 0x230434285ff036e) (w 0x3c427485d50bb2 0x54e5d1873a8003 0x205a0bdc55d0f91 0x236a2f6c7c10ac2)) (q (w 0x10bc304c9e31176 0x2b643a14adf81ce 0x450e4b6980be 0x4dc4b44ba380ee) (w 0x2eb45d7873c979f 0x80c5b1820897a3 0x1ee40a2870296c7 0x10b4511862297a7)))) (q (q (q (w 0x2f5e2af87d297ab 0x2f66400855b0fe9 0x2a62434c8690685 0x16cc43b48eb91d6) (w 0x2e065c0873c97b7 0x108c210840b0b89 0x2e0e5c187d297bb 0x2e040a081390e35)) (q (w 0x1f4409c87409703 0x2f86217886097bf 0xf3a028c05500a1 0x53402540558f32) (w 0xe5e1e683968097 0x2f8e3a588db0e81 0x2f963a481390fb1 0x2f9e0e184d10961))) (q (q (w 0x2576003840912b9 0x2e9a532c00714c9 0xac25d3c47102da 0x28d429284830a9a) (w 0x99c203852c97d3 0x2fb60e3824e97d7 0x2fbe23984750a01 0x212a5f8c1b70945)) (q (w 0x246a425c8d5074a 0xb360b78169059a 0x2fb21e7c4a5079d 0x12bc28081a503c2) (w 0x66452e44a58a0e 0x2fb656e848d08fe 0xd925f9c2330dc1 0x72c0ac4bf5904a)))))) (q (q (q (q (q (w 0x2fe626389cc97ef 0x20cc40188db1021 0xe561d2839497f7 0x2ff65a084e3105d) (w 0x13725e6cbcd1015 0x64c2f14bef97de 0x25ec0ea846f0cae 0x15bc2058405119e)) (q (w 0x3c421044058682 0x1ac43a2456f9112 0x1eac40b870d15aa 0x1ac60db8ad68caf) (w 0x1bb43868a910e89 0x2f7e5ef87f68ddb 0x2ffe40b81390fb5 0x254a600c1390fa5))) (q (q (w 0x1d141788965119a 0x2064402881715aa 0x30043a14c038faa 0x2ffe5ff874a9803) (w 0x1c9a602c8b911b5 0x2bd2603c7430256 0xe1c44480e705ee 0x236c16989529813)) (q (w 0x250432a86bb0942 0x16541f186d110ba 0x116a1f1c8890972 0x116e06a87dd07be) (w 0x208c20584bd0a61 0x188c2b881930ef6 0xbc44bd8a0f12a6 0x254c25c87648a63)))) (q (q (q (w 0x107c22d85310fba 0x19c431888db070e 0x1af433289271172 0x116e44484550cce) (w 0x14c63e982f11799 0xf7c3b2ca090d85 0x14c6444880d0a62 0xbc416c80a30809)) (q (w 0x1f6c07889850ade 0x1af422d874b0eee 0x18c443985b71172 0x115433886650cce) (w 0x1d944a940a39112 0xbc409c874d07be 0x22ec22844059112 0x1f7439e83df12ca))) (q (q (w 0x2ffc4448387080a 0x1152051c5310146 0x6dc604440591ee 0x2bac060884288b7) (w 0x11c453b45319112 0x128c4ee841e8ecb 0x18641c381b71606 0x210e44489271172)) (q (w 0xf840368a8908ad 0xe1c57a49dd9112 0x29cc59786f49413 0x1f6a53bc8891006) (w 0x1fd2544c7d109ce 0x236a597c80b09ce 0xec421f4bcd8cb6 0x174c50e4c099456))))) (q (q (q (q (w 0x184c4cc4c0b8c52 0x3a309c88907c2 0x1b4a606c24b048a 0x143c2b746d38756) (w 0xcbc00c450f81e2 0xe944f386d2981f 0x304e12686d29823 0x30563e882f116e1)) (q (w 0x1ff21f1c38707c5 0x28225a0cb4117fa 0x2224167882f173e 0x106c1b389da9413) (w 0x249c48e8575093a 0xf7c35d86c111ea 0x1b061c389530972 0x23364a988cd11b5))) (q (q (w 0x1754222c8c10889 0x25c6060897093b7 0x111e09980c1088d 0x300a491c9230e99) (w 0x51451140a38146 0x1fdc3e88709182a 0x2062511c889012e 0x2d040514ae195c2)) (q (w 0x109c60484dd1446 0xd8c16788bd0a16 0x28e04b843f0756 0x137400c8ae1128d) (w 0x25044448817065e 0x109c3a289650cba 0x20143fb8817070e 0x288e21f83ab06c6)))) (q (q (q (w 0x19f24a3c4b9128d 0xcb43d345bd8b7a 0x19c4439811d0182 0x1d0409980f108aa) (w 0x22242cb84270e12 0xeac1b184dc8cfb 0x1d344b887b297fb 0x25c644485970e2a)) (q (w 0x1c4c3d884470e95 0x11443328927128e 0xcbc00c897107be 0x2ff419688890b2e) (w 0x288c21f84270cfa 0x1ea42238c0e8cfb 0x1d0c26e880d065a 0x288c33e87f50e16))) (q (q (w 0x10fc1d58363084e 0x2032051c8890146 0x28a26ec7f507be 0xe1c4c040a39812) (w 0x4e44c789648cfb 0x3c43a849719112 0x199445c881117f6 0x109c38c814508aa)) (q (w 0x1f8404b8c091112 0x263a511c0a3103a 0x109c3a889650266 0x200c4088833070e) (w 0x114c53b4bfb9112 0x29cc37a80190286 0x2fec5ce8c13065e 0x20cc1c384e7084e))))))) (q (q (q (q (q (q (w 0x1c6444488031022 0x207421f8a231812 0x11cc51e40a38146 0x1d12229c47102d2) (w 0x2e043ea87290256 0x1fdc27388169447 0x28ae5208a2a94e7 0x29063a083df0e99)) (q (w 0x1f7253bc5630add 0xb6a5c0c59b0b3e 0x17c16b48c39186 0x2dd43e84bfb8ac6) (w 0x21ee43d87dc96eb 0xcd41978a230cad 0x39c57a81b70032 0x222440b872915aa))) (q (q (w 0xec41d589c88caf 0x29ac16c4a238882 0x19c433285b71086 0xf7c5d44843836e) (w 0x2e0422a845116ea 0x27a42104a6b9112 0x19c42db805f17f6 0x29ac44486651172)) (q (w 0x195c167887f1446 0x28c29c8a4505d2 0x210c22a49e9884e 0xb3c43f87fd1772) (w 0x39c3cd4a6b9112 0x1994421872b0f37 0x210e44482cf10fe 0x115422883df1775)))) (q (q (q (w 0x29ae4448b4114d6 0x1ffc39680e71411 0x2d044218a6b0b36 0x28262488acc9087) (w 0x27a41628843181d 0x291417484270cae 0x195e44480a30a72 0x203411383350031)) (q (w 0x286415c87a91446 0x259c22a86710c62 0xba421387d31192 0x4ec0518539148a) (w 0x195c402870b0e4e 0x124447048439112 0x2e5c18e800f0596 0x291432b8843058a))) (q (q (w 0x198232bc0a30a72 0xc7c20f87d915ee 0xffc159838705d2 0x246c410871111ca) (w 0x205440487fb122a 0x109c43f86571416 0x195e44480a3059e 0x1e6e44485630f35)) (q (w 0x282a3ecca2b0cad 0x195c3ec843d0eca 0xe1c4ee40a38146 0x1d961f089d28caf) (w 0x3da3eccbfd087d 0x107c46d803f00ce 0x199447a88b9078a 0xe1c27383e108ae))))) (q (q (q (q (w 0x22243b240679112 0x1b4e369836481ef 0x1cfc39980670db1 0x2f3437740678e96) (w 0x184e4448613023e 0x1f443ed86570dc5 0x165c40146578c1a 0x3ec0ae47658fee)) (q (w 0x210e1ef882e81f7 0x1a4c4f1833d12ad 0xf7c3448927115a 0x1146028692867b) (w 0x17e433481bb12ae 0x260425081710cf2 0xf7c17e82fb067a 0x1f041c386c10972))) (q (q (w 0x1f0c3e687b90f92 0x2d043ad87bd0f8e 0x24c44a941bb83de 0x207440b88190cfa) (w 0x19e30980668943 0x6ea2fcc17d1689 0x28c28584270666 0x168a0ddc7d90e6e)) (q (w 0x19f411383df067a 0x1ee43e487c10032 0x22243de87c70f9a 0x51451389d8867b) (w 0x1f443ff87a70e12 0x21da2d1c8890fee 0x20644fa867d0d06 0x184e40e88170faa)))) (q (q (q (w 0x210a07dc0fd01f5 0x22241e483c7070e 0x1d3449189c681fb 0x3f403b8a790ea2) (w 0x184c22a866511ea 0x2e420a812506ce 0x25c2d18b41019a 0x22d410240cd9112)) (q (w 0x223c530861301fa 0x120c4b7836704ee 0x7840b28189006e 0xb9c2a381ad039e) (w 0x2c134808d0a56 0x642d180fb019a 0x25c5a084270662 0xd941d9848908ba))) (q (q (w 0x184a01bc88908e2 0x2544478a6100ce 0x40c21380dd0212 0x19f43a64067812e) (w 0x249c5a687510e96 0x1154338866510e6 0x19c05c81250c26 0x2ec01080190b46)) (q (w 0xdcc19889fd082a 0x29241d98037000e 0x25c39b848906ca 0x6ec22e833d08e2) (w 0x109c05187d90886 0x111c38940219112 0x1d2c01bc7b1105e 0x1152033c44d102e)))))) (q (q (q (q (q (w 0x336444881717fe 0x115207dcae11039 0xe1c24e80fb17a2 0x22e44a08665019a) (w 0x25c06e84210cba 0x6b403340cd9112 0x642d180cd05ce 0x841ff85250662)) (q (w 0xcf404b8b410e6e 0x28c3ec81bb08ba 0x2f8a010c889084e 0x2ba201bc8db006e) (w 0x2dc4362863117be 0x25c3e887ff0f1e 0x1f84574883680cf 0x4260cd8482819b))) (q (q (w 0x14bc295854f0822 0x19c431880cd144a 0xba416e8bd108aa 0x168c25088890922) (w 0x6417480970e6e 0xc441868abd0662 0x110c22e833d0042 0x6ec21380a30fb2)) (q (w 0x2f4c4e340219112 0x1f243e080190972 0x1ef43e387cd0f72 0x235c32b419b9112) (w 0x29ba0e7c88908ae 0x1d14386822700ee 0x1f543d5881913ea 0x3045a641e19112)))) (q (q (q (w 0x22243d9874d0e2a 0x77c14c8436861b 0x271c574846b04f2 0x53c1138195145a) (w 0x78420280fc8623 0x2e402b812500c2 0x9a417282e31122 0x28541b384110a5a)) (q (w 0x2d0419880190b46 0x15e44489ef012e 0x1d14386813103c1 0x22ec01b40fd8faa) (w 0x37407e8bd108aa 0x25ba01bc8890b46 0x121c01188eb0436 0xf7c23e84850052))) (q (q (w 0x11543388873061a 0x2e409280fd029a 0xcc400c85a3006e 0x109c02b800706e6) (w 0x22244f783b3012e 0x2ba44a987da8047 0x21cc35e80cd061a 0x115433886670c62)) (q (w 0x25c00c80fd17a2 0xcc4444873700ce 0x10fc0cd802305d2 0x28c21381bb0042) (w 0x863ec83950886 0xccc3c88c01138d 0x202c40684b9100a 0x1fd440887bf0fa6))))) (q (q (q (q (w 0x1f6405184270042 0x8e09b80f68043 0x275c3de86d70d5d 0x1f243e08387065e) (w 0x109c19587bd0f8e 0xdc19587be806f 0x863ec80a30042 0xde1d883a511d9)) (q (w 0x15e0a282b91459 0x19e5ce8b491039 0x2e611386d70409 0x2e1a010cc090041) (w 0x504444873b131e 0x1f043df84270e42 0x8450588c50f72 0x28c3e387bd0f8a))) (q (q (w 0x2e1c09689a2819b 0x1efc21387210e76 0x1f241ef859b0f8e 0x28c3de8021058a) (w 0x840668a0b1112 0xbc05187c10f8a 0x8cc42740f78042 0x1c2a07ec88900d6)) (q (w 0x1ea2096c7130abe 0x22244ba41378f3e 0x6ee556874a8337 0x206437581290e89) (w 0x4a64028729102e 0x168a0f0c33301ed 0x1f4a171c7f71702 0x4fc5438967039e)))) (q (q (q (w 0x4a444482771702 0x20f40d382e30136 0x52c00c849111c2 0x15c37e41299112) (w 0x2d4c4e88b730ed2 0x4a4189830f14fe 0xc4c1d583b31392 0x291422082e90aee)) (q (w 0x8429c80f7084e 0x6644481e10032 0x140202bcabd02b5 0x28ac00c41298926) (w 0x282a00cc0f70656 0x3dc00c831511ca 0x28ac06640198042 0x3343e28a0a819b))) (q (q (w 0xcc419680210146 0x139c41940198032 0xee44d840219006 0x115a051c889077e) (w 0x21cc332811f077a 0x28c21186611172 0x222408e40a39112 0x3de4448120819b)) (q (w 0x115208ec88908b1 0x222408f41219112 0x48e4448122823f 0x108a09fc88910f9) (w 0x2224210414b9112 0x69e444841e82b7 0x11420e7c88908ad 0x222421241e19112)))))))))) (q (q (q (q (q (w 0xb9644483c485c7 0xf0219ec889078d 0x22241e443959112 0xee644488a48767) (w 0x213a1dec8890bb9 0x222443043c19112 0xf1e4448966878b 0x26a21e4c88912d1)) (q (w 0x222442e44059112 0x10864448640883f 0x1b2a211c8890d99 0x222436844259112) (w 0x111e4448592887f 0x27aa226c889134d 0x222401d44519112 0xe2644483888077))) (q (q (w 0x18f222ac8891341 0x22242c844579112 0x1226444886288b3 0x297a250c88914a5) (w 0x22240cf45259112 0x16464448778833f 0x2a3a2c9c8890b69 0x222445f45a39112)) (q (w 0x17764448ada8b6b 0x269225dc8890975 0x222457a46139112 0xd7e444835e8c7b) (w 0x1262261c8890985 0x22244a644999112 0x195e4448a168c83 0x2c82330c8891215)))) (q (q (q (w 0x222458e46af9112 0x1a8644486a08d97 0x18120ffc88903fd 0x22240f946059112) (w 0x1a7e444869e83e7 0x2dba366c889169d 0x222444b46d19112 0x1e3e4448bca8ef3)) (q (w 0x112a3c8c8891675 0x22245e0444b9112 0x1f66444898a8f3f 0x2afa41ec88914d9) (w 0x222447548439112 0x21764448bd4909f 0x2f72430c8891735 0x222421c48639112))) (q (q (w 0x21f64448b4c8873 0x2f82448c889179d 0x13542a048899112 0x20e244bca951536) (w 0x166c2cb8835058a 0x132e2658a94914b 0x59c24982cb0f2d 0x1b744e148bf858a)) (q (w 0xab444d48d791ba 0x226e0db880a855b 0x3da475c32f13ad 0x21c446a48ed80d6) (w 0x2574013886c9217 0xf02013c36d1052 0x2e3437980c10466 0x20d42308a150102))))) (q (q (w 0xe4c03081450572 0x206c52687170ea6 0xdb42c2882906ca 0x2852436c027051e) (w 0xd941c98461065e 0x21b43ef836d1052 0x1d3a013c28f004e 0x19c4439886d9132)) (w 0xfcc41a86f3027e 0xd9440d80550e2e 0x18446a836d1052 0x13c02712b2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919109726230351664373774),(1,14794586003383372562438),(4,1026919682631073959),(6,1026919682631073931),(7,98967590600794),(8,810742502202146832),(12,16309264590),(15,7674638260567306018956),(16,1135035762783256687),(17,316945899096179477577526927377),(18,12953460790),(19,1089984917264023607),(20,15167774855),(21,96718677547955175890878481),(22,133604488110110),(23,139104530292918),(24,289712427452904645289872523298),(25,12214722614),(27,1058467422225785007),(29,7708172398800220013494626989596701),(37,544755279586764162646475440272),(38,936862535503962257),(40,114363102224523),(43,9335147001362890719400),(47,85768014356507),(51,16913399937),(61,1582191371073917348503010435743750),(63,932325396946477086),(68,113261375783055),(69,12322934001327489499150),(75,16913006721),(76,7674741838959682371724),(81,21270122661382308037343490875739856922),(84,8117414157133615882380),(91,132502963200081),(92,6125797787818210116377940341415978),(101,124806851911818),(102,1288047087694594070),(106,37782510941170765541015584),(111,123615100178952994481725446),(112,309519165923789313519502458912),(123,1288047087694561294),(125,1135039063197065312),(126,2596428227594975576545057208188945),(132,127556637892777),(133,869295894763380881),(134,66498041368780108440174737),(142,1585337444088807456),(143,1288047087694594062),(144,1585337444088905760),(145,1288046537603203086),(147,702614320642777113),(148,132506990543017),(150,15704481816),(155,128655075270710),(158,96718788228419618215272465),(159,1585329197751148561),(165,12765696388745191309338),(169,133053390217246),(171,91819019944070),(172,94018043199622),(173,12765696388745191374874),(174,124804368777350),(177,14905419600110310195234),(184,23757471843),(188,1324083581899038743),(189,1080966173405634672),(193,127558516924591),(194,1139544861982433437),(196,819750800968704134),(202,34155991763780352463994912),(205,316949526648482644502111731738),(207,302093036956031999753815719961),(211,12765696388745191374922),(212,8597119583838905966732),(221,128648162664478),(222,10994736874783114616842),(223,10994736881380184383498),(230,837765199746654346),(231,12987084341976316379168),(232,1053944578930204810),(240,1585337444088905808),(241,851278747542053002),(246,8707655931444491026493),(249,309520676490623888115099762719),(250,710611132639649561750326738970),(255,2596450522304369846279297107755034),(263,100067437764751),(282,2271877479334687806636249575604240),(302,4317051569788667977746),(303,1139544312159592629),(304,1139544311555645621),(306,1099011914909311159),(309,950361788171845811),(310,1089973376620331187),(311,1089973376486105234),(315,1080969473349263407),(325,127556033904821),(330,309520977762821076142776508458),(342,102266997989522),(354,16980517057),(358,15369502902),(368,1099011915513610422),(369,12765696388194831515674),(370,12322920481182758551566),(380,15302631627),(384,2515266397298923014271456770277404),(388,7121285486749087408273),(390,86447051359318076710838304),(392,1961820287230848539043953139850134193366620900551859429408),(414,12322920481182758518798),(423,1058460825156141226),(431,10551803352778528759833),(432,34458075586179676921987090),(436,37783101309060161311834191),(437,179225227747334),(440,124258706972807),(448,2974049),(450,1139544862049927341),(452,72842392754699580916326432),(453,12765628834200420605963),(454,170160958019083766963067033120116098588704),(455,12175328513094859710474),(456,12175328519691929477130),(458,12322920481182758551622),(459,941364485930737802),(460,127558516859049),(462,16242262139),(464,307042076882487431396084695084),(473,12322920480632667160590),(474,9298244509318241714317),(476,316932297315451567319791353870),(478,316949526648482611512735875086),(480,316932297167877614730114940942),(481,57491443542417847953778846112267059206),(482,38690127764707354400751648),(483,3579082717203525926944),(484,1585329197751205905),(487,8744815161659289624774),(497,20771662180298961502433196991788474427),(510,114363102478351),(514,316949526648482624708486250518),(525,111225787599529900205940815),(527,1860057023036440686),(528,1945625415956480110),(529,1891582220428034158),(530,1873567821918552174),(538,123314123386407213708361757),(539,411079378153810380064225570703699037454370),(540,316948317427429538154762461206),(543,1927611017446998126),(546,1032515439619671655611281924127),(547,1909596618937516142),(548,316941969902744220258676195350),(549,100949364658410351719751694),(550,316949526648482626357418082330),(551,316949526648343008170691780630),(552,316949526648482611512735907862),(553,15369420974),(554,596724882368858703393970421792),(555,34156213174251579578253329),(556,37783285789990254262222880),(557,309517351981630540618521763869),(559,23757406307),(560,16242262243),(562,11806479192865622130736),(580,38690127764707354400653344),(581,197919140020264),(588,63145347830456800377835441619514777626),(592,37783285789990254262239274),(594,596758434229898198144056254608),(601,129207784546474),(605,34156213156237181068771345),(608,277331515939561726010775109666),(609,37783285803524145505853482),(610,307042983687456028022492430370),(613,132506923172013),(619,16174653585),(621,9335151511563211866284),(622,1080977166776877137),(623,9298212923638247186507),(642,316949525873633819513684492317),(646,15571108047),(647,302085178237160673120295927839),(648,936859785381920822),(650,15906668753),(653,7545972485668694524207276902482002),(655,126035018231867612016033842),(658,316949526648509678745534873682),(664,316932297315483092517182980121),(665,916113412504581402556717522997),(666,2373324208112046637570628149190690),(667,8276139231400154659469378485387314),(672,138554908754100),(674,213862998491190),(676,98967590600800),(684,20771215915288153484462613428554760226),(695,104576584816600607743238175),(698,12322906976431257542726),(711,294653607738034443126019719199),(712,29319845686888028321480733),(713,316949526648482647250957893664),(720,14351864145614343323654),(721,6774904225824438300009259652792334),(722,14499438098204019736582),(723,14647012050793696149510),(724,14315123789751604543522),(725,14942159955973048975366),(726,15089733908562725388294),(727,15089887040847405711394),(728,3449143),(729,3023169),(730,24181431311148993462222862),(731,3547451),(732,794793474822879092290225365006),(734,2957581),(737,3547409),(738,262473514573395310948597170186),(740,3514649),(741,3547417),(742,129204831051806),(744,3547421),(745,3383583),(749,3514655),(750,10552240204141474078734),(751,14499591230488700059682),(752,14647165183078376472610),(753,14794739135668052885538),(754,215512265932854),(755,224308358955062),(756,16309330098),(757,10884029392041627942946),(758,128655343706208),(759,10883876259756947619846),(760,11031603344631304355874),(761,3219755),(762,1139544861915488429),(764,13288988841),(765,2629943),(767,3481903),(769,3547439),(770,316949526648482626907777875994),(772,279806791223253364956077490202),(773,2312358119223893354409706884513798),(774,128656685785135),(775,2596440602763759090789631479980054),(777,316949526648482626907777941530),(778,3547447),(780,3383611),(781,264943046905883795369207521306),(784,95207631224151948569313340),(785,14020088509750865256508),(787,80273610948675),(792,3547457),(793,4125806662055278611473432932578596793771950114),(794,2028448957264014187361744988487686),(795,14647165200672710262850),(796,14942313105852063088706),(797,15052993570294320398402),(798,27808651491857247890653210),(800,38689980141187678482087983),(801,1085496717980852429),(802,3318091),(804,3023183),(806,3481935),(807,3514703),(810,3514715),(811,37783285803501053144326176),(812,2842945),(813,2842911),(815,1139544861982884049),(816,316949526648482629656624103456),(817,80273610948709),(820,123616834470152191827386402),(822,3023201),(823,3219811),(825,869298643206905886),(826,73148424621736776397291639),(830,109412398870107956041179215),(833,2974017),(834,3416427),(835,11437499272096421175318),(840,1080944184179867760),(842,2596450506284257890817661898850330),(843,1139543212648267957),(844,38689205256323997699883030),(847,292170776262191395368325029902),(848,316949526648482620309902802982),(849,3449203),(853,122406174417886809864421391),(854,1053922586415644778),(855,11693407055853687609605208276125465695437935886367),(856,2231330003075330146245160290476046),(857,4722803375466290036753),(858,4612217503663067455520),(859,1085473625149415454),(860,34156139369243293977493518),(862,3416445),(863,239481111657341522532806111181291490526930353097343008),(864,20771662167918654304489182832385187900),(867,1139543212178505916),(868,97020798561116511823216690),(869,2596440616365724281634276830871581),(870,302093037066771010991564382240),(871,96718788228419618752167965),(872,38689869474234035106930714),(873,132506453778608),(875,927843781712404495),(877,106115288629278),(878,139104396091620),(886,1179681),(894,98967590600728),(895,1139544312226742453),(910,1085495068847743184),(920,16912711773),(922,1058459725644046478),(923,16913350779),(937,16174932173),(938,819750800968704143),(940,7637771781922016583734),(942,837749804301860922),(944,864771402066083904),(946,138552290582606),(948,927840490828922958),(950,80273610948698),(952,80273610948704),(954,2596428236965737206653307278721056),(956,272361317486802147735217848334),(958,272370687658154441881203982350),(960,927841582420713487),(962,1135006073687965820),(964,16175104207),(967,316946806270213587555177463825),(968,272361015070861788942319140878),(969,9335151511563211866289),(970,1058460275534569670),(971,1135040162575089844),(972,132506453680335),(973,1022612225890252600466699935773),(975,86445058939785592957034518),(1004,10551803339584254976022),(1053,13429788191944845393964),(1054,12987084357369814319133),(1055,12322934001327489499206),(1056,2629919),(1057,86445796998699725688659990),(1058,11142315338119512449038),(1059,10589007594799740878880),(1060,783720353071489158),(1061,128657693212879),(1062,932357836364963985),(1063,316946806048821124127489646624),(1064,837722313356206107),(1065,133606435258566),(1066,3383599),(1067,1585320400517603359),(1068,2892063),(1069,111234457636801837042999341),(1070,38690238436157450174824480),(1071,1135039612819210412),(1072,316949526648496165197001121824),(1073,3858194996582964842844047614845645331848445962),(1074,1080943081916342302),(1075,851282596369686674),(1076,2596420795723314992150918663028768),(1077,15302533323),(1078,86447124840041348939849742),(1079,916112505662629218849355423799),(1080,125358353014929),(1081,3547423),(1082,309519165923712734181814820878),(1083,11806425149669892284448),(1084,2482463),(1085,8855301932278463569979),(1086,10551893420373096783894),(1087,15704998011),(1088,10551947470165694996494),(1089,86441775180659589822799886),(1090,125358218723470),(1091,1080956830509563958),(1092,316949526648482647250890391581),(1093,139103523446972),(1094,747772005198944158732723142670),(1095,12886081569),(1096,1585329197751197713),(1097,132505111232681),(1098,1368201),(1099,8929309600352770064557),(1100,10551974489564368805902),(1101,1053891794787754027),(1102,9335151513212613910701),(1103,2629947),(1104,1139543212648366288),(1105,139104530088114),(1106,1089977221353717857),(1107,3121505),(1108,12952387614),(1109,851266649557827614),(1110,3514721),(1111,2892097),(1112,309514329630138468605683433504),(1113,12885958686),(1114,2744623),(1115,3121473),(1116,3383643),(1117,2892123),(1118,16912957563),(1119,133057081778345),(1120,3416379),(1121,10588980569902770634778),(1122,105565599572026),(1123,1135039612953567401),(1124,12885958746),(1125,707150362641645626),(1126,309519165923766794971609792538),(1127,11806479192865622065184),(1128,1134987379708313724),(1129,594245071879327059109264850984),(1130,13960339658),(1131,139104530342108),(1132,2596420795723167418198328718131214),(1133,12765628834750780792858),(1134,16980418780),(1135,2547999),(1136,139104530268344),(1137,14315123807345938333762),(1138,16980418748),(1139,131955220668446),(1140,1080977173152391232),(1141,1581102),(1142,10551893412126692392977),(1143,139104530219186),(1144,133606502391978),(1145,2596420795723314992150918394544142),(1146,3383631),(1147,2892111),(1148,3416411),(1149,13960339598),(1150,2744607),(1151,1139543210634641553),(1152,4169450606599229530144),(1153,7674777888649368436870),(1154,131957099716638),(1155,960671696029278924051612762146),(1156,1134992872366907451),(1157,125358218756241),(1158,8929061886975671803965),(1159,927847083804196911),(1160,927847088032440384),(1161,114852675792881974466011165),(1163,94904624852840169098043423),(1164,132505111175335),(1165,1876152),(1166,3481969),(1167,131957100232815),(1168,128654538301536),(1169,1080992561818869790),(1170,125358218264711),(1171,3383659),(1172,96718788228417968880746513),(1173,8855364996965891448886),(1174,21270122666337997793766641221222400042),(1175,7084382987553988771984),(1177,1135037413930442924),(1178,2028404386284037923462673126735878),(1179,2028404384168011861222355525255174),(1180,91277958146518317667762190),(1181,2596420795723314992150918662979598),(1182,6863008486290155315225),(1183,1139539913106628796),(1184,3481963),(1185,139104060407989),(1186,11585073225236054728730),(1187,896306371543924372040243961903),(1188,139102986403949),(1189,139102985756733),(1191,1080959577744744497),(1192,109412398870107956040917039),(1193,14020088508102268911676),(1194,14094557334),(1195,13577366650333239574576),(1197,7084252354570109820987),(1198,133054799724679),(1199,7084387452663326171179),(1200,128452869835063674763034666),(1201,309519165923712737481087778833),(1202,12765561280205473407007),(1205,11843305117671976419342),(1206,13577312604388730871887),(1208,316941969902793782946603425823),(1209,4722803382063359827990),(1211,123615100291544634567647238),(1212,37783285790007848596029514),(1213,940931148534693687421135396896),(1214,117269494144196338226946082),(1215,37781330205425513064038426),(1216,13356005721448725102666),(1217,16174940336),(1218,10551947470165694996502),(1219,104576031414278396255133725),(1220,9335151511563212128460),(1222,12765709902292852490266),(1224,316949525873638328062657691674),(1225,1139539913509298381),(1226,316945899096125434381998800928),(1227,11585118260682304167978),(1228,10551893412126692425745),(1229,122407096840658888262115334),(1230,1103507265045233832),(1231,124524082349806706056069180),(1237,2535581008154634621428875781341216),(1238,3579078213603831447581),(1239,15975411822828426936342),(1241,111225344855148633803726895),(1242,15168102569),(1243,133605830877365),(1244,139104127639780),(1245,96718788228419618550841369),(1246,132507057873124),(1247,122105197422654854925770786),(1248,1139531665762648237),(1249,139104530301148),(1250,129758143275051),(1251,279807093454708262015361998880),(1252,16175169744),(1253,128655343706227),(1254,1062978719843991756),(1255,1058459725644292241),(1256,819754099772031030),(1258,13691699254),(1259,1425454),(1260,96718234826095207838384153),(1261,710651029405472784137509625887),(1262,2596420805395902280315101662937105),(1263,100059182276633),(1264,127556637827247),(1265,12987016787981905813536),(1266,7121294492848293650486),(1267,129206173704365),(1270,139102986313901),(1271,133605830910133),(1272,15975456864322930016288),(1273,10551947455322220896270),(1274,100062001111097),(1275,114363102011527),(1276,1139540463399346364),(1277,8117414168128933568652),(1278,14094033031),(1279,11142585582134701187086),(1280,1062978719844114637),(1281,114912791191696),(1282,13355929156955920621615),(1283,8966135548799832473746),(1284,1099003116601573545),(1285,139103523545245),(1286,1139540463399174301),(1287,96718788498638895130804256),(1288,111834013685666696240185394),(1289,16616688737389691836617105506075492358),(1290,1017922379652120710),(1293,1085495067505336465),(1294,86441553765684210439553055),(1295,8892199941622528737425),(1296,3874140543242431954978),(1300,1053944573828915243),(1303,15200693613226860347424),(1304,1085495067438227601),(1305,26106282083),(1306,15168299174),(1307,1017927327454445702),(1308,2150183021712667094620374800023562),(1309,1085497266528592017),(1310,1044959370579132584),(1311,1139544862318362829),(1312,1080977166776803358),(1313,16376463417),(1314,139104597016732),(1315,11437499272096421175334),(1316,15302631633),(1317,1876175),(1318,15302516878),(1319,15570952358),(1320,16175087782),(1322,828762947891413043),(1323,1139540462862344349),(1324,1139531664957087853),(1325,139103791669429),(1326,1135039612953428137),(1328,113259361722383),(1329,1139539913106366621),(1330,16241516679),(1331,129758144053347),(1332,1085482422987260048),(1336,111225787599531549741875280),(1337,128656685785184),(1338,7600923311624432263215),(1339,12765561280206010277919),(1340,927847080649941007),(1341,1089970077414260850),(1342,98967590600734),(1343,864790096045736000),(1344,16175112368),(1345,133606434980006),(1346,133606435258534),(1348,1053955575388168256),(1349,1139543212648366256),(1350,27381350499),(1352,79167052046361),(1353,139104530301116),(1354,16175169712),(1355,138544975421470),(1356,111225898279992691584794671),(1357,16376537272),(1358,8389615646),(1359,139104395558942),(1360,16241352734),(1361,1139543212447006896),(1362,16174784685),(1363,139104395567134),(1364,139104060137653),(1365,1139540463667871925),(1367,133056612335782),(1368,1067478468093370536),(1369,1139544860908757149),(1370,1012654900665982928595003260938),(1371,132506453680273),(1372,8707921672960638042284),(1373,15168037033),(1374,124806650757288),(1376,7121253957703136583710),(1377,16376070313),(1378,1080943078694838302),(1379,16308322334),(1380,7651278878),(1381,138554707026089),(1382,1099005867662516396),(1383,106390084321065885076029457),(1384,1053941280395296874),(1385,1026919682631098536),(1386,113256879095883),(1387,2231290379322260624283360104275982),(1388,85765866643483),(1390,1085491767225467048),(1391,279806791223248854758038175773),(1393,264946673646399610962649014289),(1394,1085495067438088337),(1395,27587070081730625902063692719007721929571882385414),(1396,96718788444595699669393440),(1397,96718788228420168440864793),(1398,197919140020263),(1399,1819518574713471015),(1400,927794302950825999),(1401,837769598330101899),(1404,122408351372412926619615298),(1405,6126025545815589565057008316809254),(1406,27112915043),(1407,123315045737123898500644930),(1408,747804643834638278270824824872),(1409,11585037196439035723823),(1410,8560307163784455504039),(1411,117570471193471488694116358),(1412,1085496716705767594),(1413,16617053857906804222980013733877866502),(1414,117570471175457090184601610),(1415,309514329630138465305336471574),(1416,1139543212647907497),(1417,12765583798204147130397),(1418,139104396075184),(1419,139104530170044),(1420,47688650799306461881351643828224000026),(1421,11843327642267988451354),(1423,16174129233),(1425,16616688732437931716369072554770653190),(1426,7121294487350735511648),(1427,1139543212648169648),(1428,10588926520659726909454),(1429,9297807593624872656977),(1430,1139544311689871517),(1431,128656685785178),(1432,1089999766509469807),(1433,131957099815024),(1434,16913416315),(1435,15570616391),(1436,132505044066449),(1438,133606769811486),(1439,131948845293658),(1440,131957100494959),(1441,128105319366710),(1443,1002758937318736161087940681743),(1445,15569838119),(1448,6863008500583537827867),(1450,15369650290),(1451,128651115626587),(1452,128656685883470),(1453,131955220668463),(1454,7600923328665922953231),(1455,139103590514844),(1456,11585325460900115079194),(1457,747778050492138530980223074342),(1458,104576695564622343550132250),(1459,1134986277444886544),(1460,10469466139),(1461,10551974491763392094230),(1462,179225831727110),(1464,63143441561285572801942744025963020348),(1465,1080962878159519856),(1467,1135035756072149085),(1468,133606837518517),(1469,122407096840672632358789126),(1470,133606233538741),(1471,105561371598912),(1472,131954281291873),(1473,864776896872423488),(1474,139104395854029),(1476,1049464069583937707),(1477,100063545024542),(1478,133053121749022),(1479,1053948423999193194),(1480,8892353066758370107560),(1481,1139538814064664765),(1482,128655343706142),(1483,9335151511563211907253),(1484,138554170097787),(1487,8855491099955487432747),(1488,10552672619530864033806),(1489,2312459641490674747247342876098591),(1490,12483256350),(1491,129207985717422),(1493,16241868923),(1494,105559626096671),(1495,6510092321),(1496,16241352728),(1497,76471642491624498616574016),(1498,10469777441),(1499,9298240005716868702286),(1502,76473450479738993033724076),(1503,1135009369000501275),(1505,8929151952371149709393),(1506,9298212957725321977899),(1507,927803652155514904),(1508,837755296490446875),(1512,12885696545),(1513,864793389546553377),(1515,105561371533376),(1516,133054732394574),(1517,13614206068893428342816),(1522,125906967076897),(1523,1058458625931436205),(1524,73450028999941814593306774),(1525,133605830877331),(1526,9298244509317838848174),(1527,1135039612953796816),(1528,896305464738879200474060775471),(1529,6862837375893064073265),(1530,16107798640),(1531,1058448728246075526),(1532,9335137998015013961932),(1535,128655746220065),(1536,105559626563617),(1539,85767947296801),(1541,97019654687312215718232095),(1542,1085466478122246234),(1544,1085496717645291693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2540917,get4 s2540917 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2540917 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89c43b85b90781 0x89c2c7858d0b0a 0x161458c405580ee 0x220440745b98b12) (w 0x24c6216880e922b 0xccc4eb494d839e 0x2a5428a850892b3 0xf04246821b0a2b)) (q (w 0x20a402a8077106a 0x30401388010b0a 0x259e38b81310572 0x20a4246823f0a29) (w 0xa3c5c6896713ae 0x414088872e8a2b 0x2bac06b82e9016a 0x37433886310b96))) (q (q (w 0x292434c811d075e 0x3042c2882906ca 0x2d638b81310572 0x41631788ad10ad) (w 0x27c49b496787be 0x35c038807504fa 0x19c443985cb1132 0x3042c28699023a)) (q (w 0x8ac117896715d6 0x16143bf87f1104e 0xf7c38b81310572 0x24de01388011036) (w 0x161449b81050689 0xf7c38b81310572 0x20d401388011036 0x14561478b8d0a2a)))) (q (q (q (w 0x86c24680b50a11 0x1ac07e83c1106a 0x206c28a86f31786 0x20042c282b90262) (w 0xa3c5c680c1004e 0xf844a640b58e2e 0x20e401388010b0a 0x3dc2e986651036)) (q (w 0x9c400806b025e 0x286a07ec7170182 0xb1407e86f3156e 0x23aa07ec829091a) (w 0x474338887310fa 0x161440d813307be 0x1c5c06080271002 0x2d43ef80fd106a))) (q (q (w 0xcf2013c28f171a 0x2d647a82071696 0x275a07ec841141d 0x1426574812f866a) (w 0x47a28ac32d0fbd 0x4f6071813d1082 0x23662c6858511b1 0x200249bc07d07a5)) (q (w 0x2536030807711f6 0x1ed419682270fbd 0x20a45264967804e 0x9c19887b492d3) (w 0x1684075880e92df 0x262e4b787ca92eb 0x260a4c7c0770679 0x10ac0e749a187ea))))) (q (q (q (q (w 0x220c40749a387b2 0x12ee24384ba934b 0x145601385150f69 0x1ed22c8c42f0b21) (w 0x3da4d3c027066a 0x4e43a749a99652 0x16342c2892c9363 0x199408e492d8b12)) (q (w 0x21f41ef89d38ba6 0x27ae0c7820293d3 0x18d250bc82906c9 0x203a04fc40f013e) (w 0x18d631d840f8852 0x11400d818f1425 0x47c10382050142 0x9e4439860301ee))) (q (q (w 0x185c05e82c09427 0x209c2d485df0b42 0xb06013877f0fe2 0x177e17683310f95) (w 0x185e28a80270f6a 0xd1450cc2bf0e2d 0x286e28a86310b0a 0xb042d489750d31)) (q (w 0x1cc03786171436 0xd141a182791426 0x16343bf87f1104e 0x18c44d3879d0a2a) (w 0x206c2c2811d0ce2 0x25a403089a48583 0x145440d896f0f96 0x36c1bc80348c2f)))) (q (q (q (w 0x31c15e834104fa 0xc2dd897d0b8e 0x28400e80470b42 0x21f44c782e5023e) (w 0x88430b880100ee 0x172c47a82c1044a 0x19c4332863110e6 0x1dfc3f88827023a)) (q (w 0x206c013858d0b0a 0x764d3879d0a2a 0x86c00e83d71305 0x11e10d8982806b) (w 0x9e440d85af0c69 0x14542c283450686 0x31e41387f10efe 0x31a06dca190a29))) (q (q (w 0xd141a180db0bbe 0x145401387b50b0a 0x10d421480f8818f 0xc2d685cf0c76) (w 0x2114050801b008a 0x21f408f8207040a 0x31c31485d310aa 0x1fc441384c71062)) (q (w 0x1dc40d858d0efe 0x16b2001c9a70f3a 0x814050801b008a 0x215443e811f040e) (w 0x20e2063c0770ba6 0xf641ee80031262 0xd440d801d1002 0x20e4498881a8007)))))) (q (q (q (q (q (w 0x16141a182e90afe 0x18d206dc4270a2a 0xc06d8629018e 0x16343bf87f1104e) (w 0xf641ee89a70f3a 0xd440d801d1002 0x18c450983448007 0xc09083c70ce2)) (q (w 0x209c4008077006a 0x16342c2877f0fe2 0x269c3ce85151036 0x233c36e88388007) (w 0x20a44e483310f96 0xf5c28a80270f6a 0x29ea01ac74f003a 0x2c241b240db89aa))) (q (q (w 0x5cc0d68a3508c2 0x20a44a68207040a 0x21544d3879d0b1a 0x741eb80350c52) (w 0xf5c023874f0006 0x260a001c74f003a 0x20ea00ec9c903d2 0x16a201ac1b7119e)) (q (w 0x65c0ef80478a8a 0xd141a184f904f2 0x19c43358631123a 0x1dfc413884f023a) (w 0x206c013858d0b0a 0xc41a89670a2a 0x288207cc9a70f3a 0x18452641e9832e)))) (q (q (q (w 0xb064a484f684fb 0x2154314834503d2 0x14542c685850efe 0x1e74001883512ce) (w 0x62c5104379934e 0x14fc25b8a7b09ee 0x16143bf857d0afe 0x269c3ce89670b1a)) (q (w 0x80c0c882c0886b 0x298c41881b7086e 0x16143bf8827086a 0x1e744b380270b1a) (w 0xde40c8c7cb134e 0x20d440d80f907d2 0xbb448682e90006 0x1f2c178883905d6))) (q (q (w 0xb06213851512de 0x15fa1bcc9eb086d 0xde40db88311372 0x1a743188603068a) (w 0x209c41484270582 0x9c2c685850efe 0x20d44d3879d12ce 0xbac17682e90006)) (q (w 0x25bc3e582f11072 0x282c0c842c18a2a 0x19c43358603123a 0xbac41c82c10242) (w 0x1f2c48682f105da 0x161441482e912de 0x206c07c83e90a2a 0xe820c8c003106a))))) (q (q (q (q (w 0xb063f88565081e 0xb0441c80d5101d 0x20d44b385151036 0x269c3ce81b70006) (w 0x296c5318a7a8583 0x3544d688390e5e 0x121c510818b101e 0x6dc41882c109ee)) (q (w 0x1ed42c685850efe 0x1e744b38515004e 0x206c07c83e9134e 0xe862138003106a) (w 0xfc05280170c15 0xb6416a88691276 0x16343bf87f10742 0x206c1e380270b12))) (q (q (w 0x2474314861912ce 0x20d428a8ae90c5a 0x16144d3879d0006 0x29400b85ee8743) (w 0x21a449d8b01007e 0x19ea00bc2d905aa 0xb0427b848b0a8a 0x1fc41d08161002e)) (q (w 0x9c2c4858d0efe 0x206c1e380f907d2 0x18a430c885512ce 0x1454574862d123a) (w 0x269c3ce8003106a 0x6bc00b40a58b0a 0x1dfc3f880a502be 0x259c01385890b1a)))) (q (q (q (w 0x2ba4314861910aa 0x1e7400188350a2a 0x6444c58585134e 0xd1450983428007) (w 0x26c400140178c62 0x1d3a001c81b0a2a 0x1082013c7170266 0x3e609180a590e6)) (q (w 0x206a091c0f1101d 0x1af42124027804e 0xe7449f8a1682bf 0x12c20b0cb35062a) (w 0x5845d54191899a 0xb060db844c82c3 0xf7c08e88f70679 0x103e17f8ae88743))) (q (q (w 0x29ea1cbc3a3072d 0x27e418783131622 0x89c41a84c7164e 0xe7459a88290436) (w 0xc5439744359756 0xf5c0e789f9085e 0x2aa453d44379052 0x10dc593824b048a)) (q (w 0x6461c98190886f 0x282a245c4e50d99 0x192417245159052 0x171e32d82e28b77) (w 0x47a2e5c1670a81 0x15222e7c65110e6 0x1d122efca7f0b3e 0x17be375881715c6))))))) (q (q (q (q (q (q (w 0x1b8c3ed8ae30e79 0x17be44785ef0b3e 0x2e0440c859d0fa9 0x5a40b685de8c17) (w 0x182c3c4861782de 0x205c2cf87da8c6b 0x1f442cf87f68c93 0x1b744e4467b8c6a)) (q (w 0x1b3630b860b012e 0x1b45ae859f0dd5 0x27e233dc67b0c6a 0x12c42f746dd85ba) (w 0x185c04b89f903c6 0x232431a8a0303de 0x1b74462826f0016 0x13f455589c30436))) (q (q (w 0x13fc04b86171492 0x19220f1c6cd0c16 0x26a40d681b70962 0x177c0cc82b10176) (w 0x79c2a588b3111e 0x86c2c389f90af2 0x185c52484fd1556 0x280c30584ff012e)) (q (w 0x78e0f186350d9a 0x78e0f183311189 0x66416f84b1155d 0x270c4fc81e70bbe) (w 0x185c52484fd1556 0x280c30584ff012e 0x78c19b86350d9a 0x9142ef41e383de)))) (q (q (q (w 0x13f455581e30496 0x2924305809709fe 0x2ada0f1c6170d9a 0x79e366860b0c2e) (w 0x182c31a81e314d2 0x2adc33d41e38d9a 0x185c366860b03c6 0x12c41058a9483c7)) (q (w 0x8e42ef426f88c2 0x123454a8abb1556 0xeb4137860b012e 0x79c50183f911ae) (w 0x1b3452481e313ae 0x18d404b860b0c2e 0x78e09787a2812f 0x79e17288fd1331))) (q (q (w 0x1f52158c5cf05c9 0x220227ecbd10262 0x28ba27fc0f10b8e 0x131c4fc45cf883e) (w 0x12b41d189cc8bbf 0x304098860e8bdf 0x14c609885308c17 0x200a307c91d088d)) (q (w 0x147c21246178b2a 0x5440aa84a28a3f 0x19261fa85068c6b 0x111a33dc9f10841) (w 0x10b409046cd92c2 0xe1c27380228dbb 0x1e2600b84208047 0x80a143c2870515))))) (q (q (q (q (w 0x18c430183450532 0x2362145c58d0b0a 0x1dc2c783c10546 0xb245be483b8b0a) (w 0x23164a084469167 0x12e42ca841f133d 0x1dc4b545958aa6 0xb92464c22710ee)) (q (w 0x18fc06283b316da 0x2324063887d0936 0x174c270822700ee 0xfb40e7449b91ea) (w 0x24c61ef811c91fb 0x136a0a5c42f0295 0x228226dc16b0a7e 0x1184247893f8bbe))) (q (q (w 0x157c1c386cc891f 0x68455146cd89ce 0x15c24a4c49311c2 0x2dfc3ef415f82be) (w 0x79e03581e6929b 0x52a4b0c4eb13b9 0x157420f414b81ce 0x2186271886092cf)) (q (w 0x57e178855702bd 0xf9e1f383eb11c5 0x18f2095c12b0d9d 0x231425143eb85e2) (w 0x203407887c88c7b 0x23165d687d48d9f 0x11324b5c9af0841 0x80a226c54304b6)))) (q (q (q (w 0x17ec507496f844e 0x12743f645fb8d0e 0x25a24bac35506b2 0x12a40e8498b8102) (w 0x14610c805103ca 0x2fc21983dd1615 0x1c5c1cd83c50912 0x176c08f83651036)) (q (w 0x13ac03b844f087e 0xc3bf88270fe2 0x7463a780271052 0x1d3c38b81230a61) (w 0x1f7c17883350f6a 0x7460e8879d065e 0x20e20f2c5b31365 0x20a448682f11416))) (q (q (w 0x9f444042198f96 0x9f63a780271052 0x18a440085d3101e 0x864330834309c6) (w 0x25c3e580270006 0x13943c442198672 0x206a219c339012e 0x15fc25b84f907be)) (q (w 0x198441c869305d2 0x20042718459083e 0x25c3e580270006 0x1ed22d9c2190672) (w 0x1e740768335161a 0x18421983bd023e 0xf5c0cb88fb0b52 0x15fc25b84f909ee)))))) (q (q (q (q (q (w 0x21cc17482ed05d6 0x173c33088390d26 0x1fc422c841f0842 0x9c001877f104e) (w 0xce404b87cb0e9e 0x1c5a10cc5b30432 0x18a41a284338572 0xcd43da827d0ba6)) (q (w 0x1f2c01384e50f3a 0x203c10c8339012e 0xbac0b142198b66 0x1c449a85ab05ae) (w 0x114408f80c3018a 0x25c21085b710e6 0x2004091827d8672 0x1dfc41387f11316))) (q (q (w 0x1ed43a780270006 0x48c3a745b3866a 0x138c4c588008f13 0x8ac3ce86f30b66) (w 0x86411782270466 0x11ec02842198f96 0x2b9432483d107a6 0x1461fa823f0102)) (q (w 0x20d423dc3f511f5 0x131c50645b38432 0x20c4174890d11f7 0x176c21f84e903ea) (w 0x20e42d980611102 0x20a400180f103e6 0x25c3e5874f004e 0x20d402889d70672)))) (q (q (q (w 0xbac35f40518432 0x88400d8b0712fa 0xef4104811f043a 0x107c31481b7108a) (w 0x10842db88730c06 0x7d619c809709d2 0x7d2028c051101d 0xcdc03481f5851e)) (q (w 0x47a2d9c33913ae 0xad415b82ed1646 0x173c3308873018a 0xce404b8421077a) (w 0xb5c17585a88d7f 0x241a486c11b161a 0x24342288405160e 0x25c21085b7126a))) (q (q (w 0x118452849078672 0x20c42d98969042e 0xc3bf88270fe2 0x20d43e5874f004e) (w 0x16ce02886f30432 0x174c3a780271229 0x1844b4490d8c52 0x23ea486c90d122b)) (q (w 0xd0c41c872f05d2 0x275c112802b027a 0x1f2c3a780271052 0x12c2015c339012e) (w 0x4f62638b27079a 0x4f441c8433141d 0xcd410882150f6a 0x24344b480610056))))) (q (q (q (q (w 0x9c02886f30b66 0x20d419c80970f96 0x25c0e8402b8432 0x2722028c8390672) (w 0x12c441483650746 0x82c58a413d898e 0x200441a8051027a 0x21cc50e880e80a3)) (q (w 0x275c275813d8842 0x1d3c013800300a2 0x1464008339012e 0x7bc03b81f5066d) (w 0x1b3440741d18672 0x7d600181d503ba 0xadc0388075120d 0xd0c1a286bf05da))) (q (q (w 0xce404b841f0c52 0x283c47f88388423 0x9f44cc81930de6 0x1084439841f0c52) (w 0x84410d8339012e 0x1dfc00180270e9e 0x7d409187f1104e 0x1d3c1088339012e)) (q (w 0x209c3bf8003004e 0xcd43da83650fe2 0x20c459881d10f3a 0x20d4015880100a2) (w 0x1dfc41387f10432 0x1d3c01388290006 0x229409e402b8f96 0x13ac01380031036)))) (q (q (q (w 0x14619789d70e9e 0x1ed43a788990e2d 0x13942108873065a 0xc452832f13ae) (w 0x1444008835122a 0xac3ef881b0f96 0x1a423d86f28247 0xcbc4eb874f00c2)) (q (w 0x1f7c3e580511002 0x235209ec1230056 0x295a0e8c8290f32 0x20e4213872f098e) (w 0xe0c4c689650296 0x20c42ea88f903a2 0x47c2ed843f09d2 0x1d3c02888010f12))) (q (q (w 0x275c00188a5004e 0x48c09e880f065e 0x1f2c01587df1036 0x16ec27c402b9756) (w 0x48e060843880a3 0x228209ec1e515d1 0x3a0e8cb27034a 0xb920f2ca7b0ab6)) (q (w 0x162c2c181cf082e 0x8560d685b483eb 0x156c5ec8bc303e9 0x5c3288671086e) (w 0x2eac2c58583086a 0x156c41387f10efe 0xe742638bd900ee 0xb144a641f5966a)))))))) (q (q (q (q (q (q (q (w 0x22a0facb3503ea 0x21cc47a811f083a 0x20d44f186710cca 0x2f6403b855b03ea) (w 0xae406083c083eb 0x1cbc07287788433 0xf36199879c84fb 0x2eaa20bc32b1755)) (q (w 0x13e441a441d8666 0x1c5a219c4b7098e 0x27ca21bc7b513b2 0x10dc31485d3122a) (w 0x203c09c842f03ea 0x20d45d583311036 0x10de59a839d098e 0x15fc23dc2e9078d))) (q (q (w 0x4e42178435086e 0x275c40d874f101e 0x10ca21bcb35083a 0xe7459a858b0b06) (w 0x10dc0b0872e8867 0x10de0c8836482c3 0x5842d9c32b1299 0x10d41e641619756)) (q (w 0xf365d58417129a 0x73c335891d0865 0x584213881b0b06 0x145413e4433879a) (w 0xf5c1e880611542 0x20d44e38bd90866 0x162c25b84c70952 0x206c407839d166a)))) (q (q (q (w 0x275c1e68161084e 0xff43bc427d835a 0x110407289f9074a 0x162c0fa85150e5e) (w 0x109c40d880f1052 0x2cd40d689d7079a 0x9f613e874f02c2 0xe7459a8191142d)) (q (w 0x10ce2d98baa87fb 0x7d221acc1106c9 0x109c40d880f07fa 0x10cc13e89d702c2) (w 0x109c40d847b0e9e 0xccc21983cd02c2 0x792013c0271756 0x2cd45d5830f0626))) (q (q (w 0x796098869e82c3 0x23ca0fac3311755 0x79213ec3b9052e 0x2a845d881e58572) (w 0x105c4a680610b12 0x156c0fa87a904a6 0x4c45d843cd804e 0x2a8420b894d07fb)) (q (w 0xb9c5328bf68867 0xe742c5877901ba 0x10744eb8061079a 0x2994465447b9756) (w 0x6b4173804f01fe 0x2eac16780ff88f6 0x2a841e680270ab6 0x275c20b894d044e))))) (q (q (q (q (w 0xe42173c433083a 0x2f641d9847b87b6 0xf5c1bd88d506d6 0x1db427c84f700a6) (w 0x17dc0df8a6503b2 0x37c2d5863f0c8e 0x174c08f80a1008a 0x24ec39386290036)) (q (w 0xc5457483b911e6 0x194434e82e705d2 0x160c1138433002e 0x2eac1678b350b16) (w 0x1f94403839d092a 0x275c013855b0ed6 0x105c4a68061083a 0x14c1cb401b9542))) (q (q (w 0x24ec10d8b1081bf 0x74406f84b1035a 0x162c2c182e902c2 0x2534030841d13ae) (w 0x2cd41ce84c7082e 0x2adc3cc808881bf 0x2c9c10d80fe8113 0x2eac16780df0112)) (q (w 0x2a841e6841d1012 0x9c2ad801b101a 0x6e2198b35073a 0x1924044caa91819) (w 0x156c59a8bab098e 0x2c0468087004e 0xe7420e801b000e 0x1ea410c8bb0800f)))) (q (q (q (w 0x1c40682271542 0x10744eb80270ab6 0x160c20b894d00c2 0x162c2c1827c800f) (w 0x2eac19880068037 0x105c4a68aa107fa 0x131c27c880c800f 0xb941c184b1096e)) (q (w 0xe7459a858b0b06 0xf42046c0270ab6 0x11fc25384ab13f2 0x162c102807717b2) (w 0x156c404839d166a 0x1c20e89d7004e 0x2ec206fc1ad1542 0x10744eb80ff93b2))) (q (q (w 0x21543148417129a 0xb9e600880484fb 0x2321b5c809086d 0xf7c00b86510d3a) (w 0x201c2c5858300ee 0x9c2ad876b0fca 0x2534550841d13ae 0xdac5ec4397882e)) (q (w 0x9f406f839d072e 0x156c4068b3505ce 0x9440d28199004e 0x201410d8417083a) (w 0x279a06fc0270ab6 0x2cd406f89ed05f2 0x156c3d48809073a 0x10d412740df804e)))))) (q (q (q (q (q (w 0x73c402425183a2 0x5c338825107ae 0x162c2c18bd900ee 0x201c404839d166a) (w 0x9c2ad876b0fca 0x2534550841d13ae 0x946213821b082e 0x2284252847907a5)) (q (w 0x15fc04482510f32 0x2eac17380df098e 0x1c404839d166a 0x226013855b082e) (w 0x120c17283cb17b1 0x1ba41eb838300d2 0x131c60681d10962 0x156c1ce8b350b16))) (q (q (w 0x2a8420e89d7004e 0xeca06fc199034a 0xdb45ec41d180ee 0x191c024839084a3) (w 0x31c0e883db1192 0x203423d81d084fb 0x23424180df06ce 0x47c32381ad008a)) (q (w 0x162c03b80c71276 0x1dac3f2839d092a 0xc3c550841d13ae 0x174c0b08199034a) (w 0x18b448e862911ea 0x2cd418a8c070686 0x86c013855b1756 0x105c4a6808905d2)))) (q (q (q (w 0x66424182510b06 0x2260448161034a 0xf5c1ef83d317b1 0x18c407f4007800e) (w 0x3004003811d0ce2 0x275c20b894d0b06 0x9c2ad87a9083a 0x1e013855b100a)) (q (w 0x2c9c588816113f1 0x1c406808d898e 0x156c404839d166a 0x2cd2003c089004e) (w 0x156c404839d011a 0x263a044c089004e 0x18a447a858b04fa 0x9441138583068a))) (q (q (w 0x1dac3f2839d092a 0x203400383671542 0x2534013855b0112 0x1e20e89d7082e) (w 0x10cc00382b91761 0x156c3d48417129a 0x200a003c1f5004e 0x1d12013c81d0116)) (q (w 0x1d12044c74d0b36 0x22e5e8870d09fa 0x2361a188b70c45 0xd3a06fc22712ad) (w 0x89c3f040ff8746 0x29d43ff4161906e 0x94654b874483eb 0x12ba13ecbe51029))))) (q (q (q (q (w 0xe1c15841c7838e 0x22021a7c81705cf 0x10b401140a5814a 0x1fdc22d87288047) (w 0x1f044028817103a 0xb143b2436b8e62 0xe5e2cb87508723 0x2de20f4c37b03d1)) (q (w 0xddc27a42c38586 0xe8c1e9437586ea 0x14e43c9437b87aa 0xee630b87fe8747) (w 0x15bc1e5c5130c45 0x230447c86bd05ae 0x10b444080f10baa 0xf46249885e879b))) (q (q (w 0xdb420380c90829 0xf5623a8ab08193 0x2e7a1fec9371205 0xcc443f4417844e) (w 0x10ce5ab8804883b 0x10cc600855f17fd 0xaa219c87f0656 0x14e429344358656)) (q (w 0xe461c88096886f 0x283a22dc5971079 0x1674574447b8b32 0x1296275898e8927) (w 0x1b72253c59b11f9 0x158c0a544a98b2e 0x74627581d08297 0x2172255c59b1261)))) (q (q (q (w 0x158c28744f58b2e 0x103e2ce840e89fb 0x86227fc56309fd 0x2a0436942198262) (w 0x144e47289f88a1f 0x141228ac59b0f1d 0x166c42745058ac6 0x15be2cf89708ab7)) (q (w 0x28e21d0c4e30741 0x167c09e45b382a2 0x1462718050827b 0xff22dac5990bf5) (w 0xee45b843fd800a 0xf8e27383e28773 0x14222ddc59b13d1 0x11c424745098b3a))) (q (q (w 0x2362cf808c891f 0x195a1e6c55d0799 0x2fa44aa438d871a 0x28e2c380a28b3b) (w 0xd205cc4e50171 0x13ac063403583b2 0x7662378862818f 0x22222fdc55f0d81)) (q (w 0xc444b746178282 0xce404b83428623 0x3dc2e986290c47 0x191e272896e8c7f) (w 0x225a28ac4e50a29 0x166c1d046bf82d6 0x57e2cc815e8743 0x21822cac4e10b29))))))) (q (q (q (q (q (q (w 0x13945b145998b36 0xf8e2aa83e28d83 0x25222cec36d0b39 0x10b42fd46d382d2) (w 0x167e2cf86168bf7 0x1a41128847023d 0x260c26b89328c2f 0x2f5c3ed44d7952a)) (q (w 0x1fb42b087ba8dbb 0xc4c1878abc8ac3 0x15f41d88a928edb 0x12443b683650afb) (w 0x157c3a1476d8a72 0x157c39347898e96 0x14c43c447278e56 0x160c174830b0dba))) (q (q (w 0xd94096857d10fe 0x17a439b81370a72 0xd92096c39d083a 0x1e3e58b8a930762) (w 0x20f61ce85e90e6e 0x211e51b80291499 0x126a369c6d31665 0x18a411380770036)) (q (w 0x424470401b8926 0x2d641b688470eda 0x4dc1ce85e90036 0x202c3f2876b083a) (w 0x1c9c3c480e5001e 0xc3c189812d062a 0x1cdc43f830b0dba 0x10cc41e82e913ae)))) (q (q (q (w 0x1e24072800f0da6 0xc3c189812d073a 0x21fc41e83150e4e 0x3e43f83330e6e) (w 0x79a00dc06d0de1 0xedc4028ad501e2 0x4b6552832881cb 0x1f02072c0e50dd5)) (q (w 0x49c386413797a6 0x33c0834127976a 0x56c32d811e819f 0xbc44ed8882820f) (w 0x141c5c4850082b7 0x79e25984c90bde 0xca638580c10f51 0x1cec3a888b10e79))) (q (q (w 0x3c43de441d8e86 0x15e2219c7410fea 0x2bcc0e64385870a 0x17745e4811e839b) (w 0x101c134852c8937 0x205c07287c084d3 0x2042072c7450fee 0xe5c3a244df89be)) (q (w 0x20dc26f8026872f 0x158c05240279006 0x17760f38bf8814b 0x1d14402834f0fed) (w 0x17a62ed811e869f 0x270a1c0c38113c5 0x3f20f5cb1703d6 0x1c2c3e980f70572))))) (q (q (q (q (w 0x25c3d487bf0652 0x17be178853081fb 0x10cc3de87d10e12 0x1d3232dc0970f4e) (w 0x2b1c17885fb0712 0x1d44128873b0e7a 0x22c3a087430e8a 0x1d3411986d88da7)) (q (w 0x107620e86dd8e7a 0x292393c9d3023d 0x1f4437187b900d6 0x1db639e80970fa6) (w 0x1c623c4c1ad0ef1 0x1d1241ec7b70432 0x10b4401484f95e2 0x1d3403b87fe90bb))) (q (q (w 0x218e030889890c3 0x17be04b85ef0fa9 0x242439082ff0f99 0x217642e87f48e43) (w 0x2226404855f1041 0x3c39b82dd162d 0x1c00c887f000e 0x1c58b8736912f)) (q (w 0x232617c88d4914b 0xb744458897114a 0x21fc00787371112 0x13dc1ef8bb6801f) (w 0xf5425a44fb89f6 0x13a416043d5895a 0x5f411d81aa8583 0x1e842ae87b482fb)))) (q (q (q (w 0x12d6524871c8357 0x1c7640485630f89 0x1c43f832d005d 0x97e12f802e8e6f) (w 0x1c7450587370649 0x2274003887f04be 0x15dc003853910fe 0x14e438e8a0b148a)) (q (w 0xf7c3e8425f800e 0x97c45e43258fba 0x15de1ef87c884bf 0x4a239bc23b1125) (w 0x26dc17041298992 0x23741b2488b8a76 0x22f44e1887f099a 0x2bfa12fc25f000e))) (q (q (w 0x21fe090811d07ba 0x15c44bd81dd0b51 0xd0e1a183410326 0xb5402281d50b65) (w 0x282c36345b385ae 0x225e24684b48d8f 0x22763e484e10f8d 0x29c2172c38705c9)) (q (w 0x2b645e448a58972 0x18160db8604917b 0x2c42465cb510f51 0x89c27c48fb8476) (w 0x2a541d6898291fb 0x161409a861691ff 0x1f8403b883c826b 0x185e04b87511006)))))) (q (q (q (q (q (w 0x4da41ec8c71721 0x240e04b834508ca 0x1a84314829108c9 0x6dc14a841f0c82) (w 0xdf404f46a185e2 0xdf61f88794813f 0xeca1f8c62105b1 0x28045fc43b38c9e)) (q (w 0x66456e4621898e 0x1222484ca51152a 0xb8a486c3e10286 0x183c54c491581e2) (w 0x1a400b460f89ca 0x24c63f8874f0de6 0x1bc637880690e99 0x20722bec5390af9))) (q (q (w 0x24ce3e088190cae 0x14065859d12b9 0x2612002c371030e 0x7b2065c47b1082) (w 0x7b61a283410436 0x1f5437183c90fb9 0x1676113855a86e3 0x11dc00382650e39)) (q (w 0xcc412f493788e2 0x25c2cb8b8e9293 0x164c279815e929b 0x13942e7496588b2) (w 0x229c0e74969844e 0x165c27784f10ae2 0x21143558afc89df 0x88c51985a889e3)))) (q (q (q (w 0x13c64a884f1043e 0x81a4a8cb931599 0x16141148a9915da 0x8cc3ed496f8b1a) (w 0x292c1b249718dde 0x23fc1b2497d8ea6 0x2af4528498b9502 0x1ac43ed498f8012)) (q (w 0x196c03b883b01fa 0x163404586170da6 0xb3c2a18003051e 0x22cc41e40fd93ae) (w 0x25f410d846301fa 0x123422984b511ae 0xa3c2a180031316 0x185e582847e81fb))) (q (q (w 0xa3c4c5848d01fa 0x14ac20889e081fb 0x263c29d8a9b0502 0x8ec11c823d059a) (w 0xa3c246898b01fa 0x16e207ec5430006 0x1d54492423b85e2 0x622dcca35146e)) (q (w 0x643cc865b9192 0x14a420388668d63 0x2612294c539086e 0x14a458b46d38182) (w 0x1ab41c687608a53 0x234434886630c4e 0x198e52588468c4f 0xdb43aaca4b1109))))) (q (q (q (q (w 0x20ee45d81a68ec3 0x14ac23c80af0829 0x10562a380af8a4e 0x28c223cc3330055) (w 0x13a42104527891a 0x211e001839d1062 0x1922442c0c110f9 0xaa06dcb3901b6)) (q (w 0x7c4366402b8662 0x9d406d82a51002 0x874110830104e2 0x18540cf867b0436) (w 0x131c418884709d2 0xb3c18a857f096e 0x1cbc21388270efe 0x20d42168839085e))) (q (q (w 0xc3ce82b912d2 0x10d404b87df028a 0x18e41ee848881b7 0x67c33d82eb137e) (w 0x87615c814509d6 0x20c427481230e9d 0x25a441a83f5164e 0x1f7c001879d0572)) (q (w 0x20c213ac435012e 0x67c53d84e90d2e 0x9d410d824b048a 0x36c3e5821d1002) (w 0x10b4214842b1072 0x209c3f8877f084e 0x1e7415c8969106a 0x25c3ef81450006)))) (q (q (q (w 0xc1e240db886a 0x10d404b87df028a 0x1c38b880f01b6 0xd140fc886c843b) (w 0x484338863110e6 0x1e7415c80db043a 0x1f7c38b8145012e 0x36e4078007086a)) (q (w 0xae06d802b0f69 0x122421483dd0c75 0x10fc45689a3078a 0xfb4003848881b7) (w 0x51404b800309ca 0x1f7c01586f30e2e 0x108210ec79d086a 0xc413877f1262))) (q (q (w 0x1bcc1128145012e 0x9163ce84350fbe 0x24bc12785cb1535 0x260c246801d1142) (w 0x20a427488310f32 0x20d401584350f3a 0x91210ec801043a 0xac38b821d000e)) (q (w 0x1c275890c843b 0x10d404b879d0006 0x1c5c015821d0de6 0x6b44d440039036) (w 0xe23c80028057 0x30422882d1054d 0x25a10ec4210c2a 0x2a941934245858a))))))))) (q (q (q (q (q (q (q (q (w 0x19ec168840484eb 0xb4619c809708a2 0xc9e19683350f15 0x1c5221ac4b908ad) (w 0xa23cc70909c6 0x10b41f545cb9506 0x10a421588e287d7 0x15f62be80028857)) (q (w 0xfcc1bd805d0131 0x291c0f882d48de7 0x6dc357471784b6 0x964278472f89d2) (w 0x180c4a0825b04aa 0x13a421084470e5e 0x166c162871484ab 0xa12cc5970e32))) (q (q (w 0x1ac3d34445888a 0x1c9c3fb44f18dbe 0x166c3d5472f8e82 0x964386474f8f66) (w 0x20342cd880484b3 0x2e7c2cd8a288eff 0x25323c5c9d7058a 0x2f123ccc8170b36)) (q (w 0x25c3c587c10b2e 0xcac3cc81b703de 0x165c3c2478b812e 0x165c375479d8a92) (w 0xc143ce47b58dea 0x25a182c097060e 0x165c3db425984b2 0xc1e04b832d0f56)))) (q (q (q (w 0x2fb23e5c4771339 0x7bc1968281157a 0x2a6c04b82430492 0x92412187cb048a) (w 0xa060338243812e 0x1e4c14283a304d9 0xcb412182810656 0x1e3c1364243812e)) (q (w 0x25c195832d09b6 0xa0604b82c511ca 0x1a43b289a10f69 0x19c2c2869f00ee) (w 0x143c0864285860e 0x9641428a91024e 0xacc15680b10156 0x25c1cb832b04a6))) (q (q (w 0x2ae121828100ce 0x2fb454d852308c1 0x19c0f7832d0156 0x4b2055c0970502) (w 0x165c3e640b1859e 0x231c182410d8f82 0x1e72096c0ab012e 0x434058831b118e)) (q (w 0xa0c04b8245025a 0x282455e40b18156 0x9b40598539086e 0x19c185831d10ce) (w 0x2c41418097065a 0x22cc23040ab8156 0x2c6196848d17da 0x2fb4058883d1315))))) (q (q (q (q (w 0x2ce0f78097065a 0x2ca086c52d0005 0x141a059c097058a 0x166c3e0412d8a26) (w 0x166c39442438f92 0x245c3bf42458e5a 0xa0649a82d484db 0xa165b9859b0a91)) (q (w 0x1bc2156c31909b5 0x22403486eb0b36 0x9041238284860b 0x270414243a3812e) (w 0x11fc2488a0b06ca 0x524182879102e6 0x2394156878b0b0e 0x49405980970112))) (q (q (w 0xd7c07188c28a0f 0x160c0608507048a 0x96c23080890f16 0x25c19582430006) (w 0x9b2283c2590166 0x8142fe826d9182 0x161c10d83a3060a 0x96c04482ad0f16)) (q (w 0x25c19582430006 0x9b430842ad8166 0xacc12c80c10d0e 0x96c28382ad06a2) (w 0x22419582430006 0x23943c780b3012e 0x2cc3a7426d8f32 0x9b4156c097065a)))) (q (q (q (w 0x14e4504805684db 0xd7c12c430591de 0x96c16a861f0bb6 0x5a418280030112) (w 0x160c1218285048a 0xba405980ab0f16 0xc7c1858319063a 0x2ae156809704da)) (q (w 0x19a136c53d172d 0x222a055c0b30156 0xcac55c40b388c6 0x12bc1c18214855b) (w 0xfd41c84215895a 0x1a603480770f6a 0x9140858a910f3d 0x1474353887306be))) (q (q (w 0xc12d8a3d08ba 0x14bc2a585470a72 0x16142c182850bea 0x90c03380ab03de) (w 0x1d3c04480c10656 0xa1612c8097065a 0xc6429f89b90af5 0x282c1224305812e)) (q (w 0x1474353887306be 0xc156825b08ba 0x2b0c29785390ae6 0x22412185850b06) (w 0x59412c832d0e9e 0x19c18282850596 0x2ac0f7832b174e 0x21cc3ec4319812e)))))) (q (q (q (q (q (w 0xc7c28e82450d4e 0x160c156857f08ba 0x19c05581ef0b0a 0x90c12d80890182) (w 0x25c196874f0656 0x14bc29c80031372 0xc14142816504b2 0x7bc1958ba700ce)) (q (w 0x22618c80970156 0x2b0a121c8a30005 0xc1414282cb0112 0x25c1958ba700ce) (w 0x26f2033c0ab03de 0xcac0f780ab174e 0x1bb2044c09700ce 0x140a122c125143e))) (q (q (w 0x123404b854f069a 0x12c2044c0670112 0x21ac03482450056 0x140c280821b0692) (w 0x7bc1958ba70b0e 0x25c1cb80c10156 0x151c4de8259060e 0x19c16280890a96)) (q (w 0x7bc04b832b174e 0x644e1402b8156 0x25c01588ea80cf 0xbe01780028057) (w 0x13ac03b85e9087d 0x7cc3de40698056 0x1ff2044c8030fea 0x231204bc8030aa6)))) (q (q (q (w 0xbc416b40ab865e 0xad42d9425981e2 0x25aa142c19304b6 0x11342a1825b03f6) (w 0x6c3ff43058056 0xc1e1208a608037 0x10d218cc8f10005 0x1c243fe88030286)) (q (w 0x238400d86e70fee 0x6841248247150a 0x6e10d81a50332 0x1d020a1c4a90fe9) (w 0x50a124c7090266 0x13ec401869b115a 0x1fdc12480b304da 0x22cc54d84870ffe))) (q (q (w 0x6c3b482c90a76 0xac2c683070436 0x22b454b81e08037 0x16341ef84fb0d36) (w 0x22cc059848700ee 0x1dc10d874d0056 0x2cc13641438036 0x1d14459848d0286)) (q (w 0x29820a1c01b00ee 0x6c03b81431582 0x1dc5c6401b860e 0x6c00185430f4e) (w 0x2ae4491401b865a 0x14fc28e875108ba 0x121c25b854f0a5e 0x1d34520860f09f2))))) (q (q (q (q (w 0x97c21186a303de 0x1c220a1c02b16b6 0x216c16a426d8182 0x63c0fd86810b52) (w 0x1a1c1558977160e 0x1d9c3ff826d060a 0x1dc03987e30ff2 0xb24138884f0286)) (q (w 0x259c349878104b6 0x16dc21185b10dae 0x2d6c195825f0842 0x86c126802b065a) (w 0x2984001801b060e 0x7ee13180028287 0xa131c53b0005 0x118c00143078a56))) (q (q (w 0xd262858540863b 0xd121afc50b08c1 0xac19f43458056 0x476015811c867f) (w 0xa090c02b0241 0x101c00143918a72 0xe8e01584f8872f 0x15c2203c02b0ad5)) (q (w 0xac27b44358056 0x118e015856c88c3 0x7820e7c02b039d 0x99c00141e18056) (w 0xd06015834084cf 0xf021dec02b0779 0xac1e243c18056 0x12b60158994878b)))) (q (q (q (w 0x1012257c02b0d65 0x270c00144058056 0x13e6015869889ef 0xa27dc02b1321) (w 0xac20f450390a6 0x10860158420883f 0x1092211c02b0845 0xac21f44258056)) (q (w 0x111e0158446887f 0xea228c02b08a1 0xac4dd403b8056 0x143e015893a8a0f) (w 0x1222170c2e10005 0x27bc00144898056 0x148e01585248a27 0x164a292c8ef0005))) (q (q (w 0xac224452b8056 0x99613280028893 0x2b2a296ca930005 0x238400145398a16) (w 0x14f650380028a77 0x2baa2a0c02b0c25 0x984001454b8056 0x1266015849884c3)) (q (w 0x19822a9c02b0c81 0x2c5c001456b8056 0x15c659680028adb 0x1aba2b9c9b70005) (w 0xac36545838056 0x161e015885a8b0b 0xa016c02d0005 0xac4b94593967a))))))) (q (q (q (q (q (q (w 0x166e01589288b2f 0x7fa227c02b089d 0xac47941ff8056 0x17a628586748b67) (w 0x14122fac02b0da1 0xac48945058056 0x184e5f580028c23 0x10e2320c02b10d1)) (q (w 0x142c53244398056 0x19d6285895c8cc3 0x14c20a9c50b02a5 0xac4b045318056) (w 0x6600c80028d03 0xc4234cc79b0005 0xac0cd43118056 0x9be285826e8337))) (q (q (w 0x1afa34dc50b117d 0xac4d1469f8a16 0x5e01580168d5f 0x182a2e7c02b0b9d) (w 0x10dc001460b8056 0x4ae015812a886f 0x48a226c02b0899 0xac10c41238056)) (q (w 0x1ace54280028433 0xa028c02b00a1 0xac31e46bf9166 0x1b2e01586cc8c7b) (w 0x123a366c02b12cd 0xac07c448f8a16 0xb0e161800281f3 0xdd2368c50b0f2d)))) (q (q (q (w 0x142c20443758056 0x1e28580068813 0x147a1cec50b0739 0x324001451f8056) (w 0x1b9e01587268193 0x8a0f5c1eb0005 0x15c00140238056 0x6ae28581aa80af)) (q (w 0x1dd233dc02b0cf5 0xac16046f18056 0x29601580a48583 0xa393c02b10fd) (w 0xac1a1426984d2 0x56e0ad80028687 0xa358c6b10005 0x196c00145298a52))) (q (q (w 0x181601586048cb7 0x25a2057c0af0005 0xac4b2474f8056 0xfc601583f08ecb) (w 0x183a06dc02b01b5 0xac47e460f8056 0x7b601581ec8eeb 0xa350c02b0d41)) (q (w 0xac10e4415882a 0x1a560158694843b 0x1cba12ac02b04a9 0x1bfc001402b8056) (w 0x19e03380028dff 0x50a001c0b30005 0x21ec3e440b38a16 0x142e49987d48287))))) (q (q (q (q (w 0xb62397c2b90cf5 0x39c21882f70932 0x139c3e342f78aae 0x13a44eb44318f7a) (w 0x1dfe35e84348933 0xe8a3c5cb3f1015 0x1e3e3a6874510ca 0x2a60548101021d)) (q (w 0x4063d884e10f65 0x7a61d181e908c1 0x12b20c2c4d90309 0x150c2cc44ad87be) (w 0x1f243e087a10f7a 0x1e4e12d840489b3 0x1ce23cbc25b0581 0x199445c87b1130e))) (q (q (w 0x1e8a3ccc7a70242 0x62c188879b8656 0x12c44eb85e9035a 0x1e9c3cc803717ce) (w 0xf144e488d50f66 0x110c55487a9000e 0x48433886310c06 0xec41d287ab0276)) (q (w 0xcc21383650e02 0xde38f87af1492 0xf140c5c42f0f51 0x10ec22a43118066) (w 0x23fc3d942ff85fe 0x1e8c1e384930436 0x19c431882e90616 0x23543cc430b8242)))) (q (q (q (w 0x15fc26683ad074e 0xdc3d4842f0616 0x1ebc1b2833313ae 0x1c7c38087ab0276) (w 0x275c207879a806f 0x23fc01287a28617 0x1ebc1b287b305fe 0x4ec01b87b70aa2)) (q (w 0xc2c38f87010f56 0x1edc22d86710c62 0x1c043d5813b006e 0x1c7a01bc3330e3e) (w 0x33c5b5418b8316 0x17441a0873901c6 0x484338863110e6 0xbbc0a087010316))) (q (q (w 0x1eac01b87a10e3e 0xdc0d58310819f 0x50638f87ab0276 0xb1447f823d17d9) (w 0x28d410b86628317 0x1ea456f87a7149a 0x1ec41af818b0f66 0x1eac09d80370f42)) (q (w 0x1e8c3d783650e3e 0x27140a540cf819e 0x19942db88b905b6 0x10bc28b81210ce2) (w 0x13343d480e70a0a 0x4ec01b81ab0f42 0x1ebc1b2871f0f56 0x1ea2067c0cf0282)))))) (q (q (q (q (q (w 0x16dc45c86bd0076 0x116c33886650cce 0x1c7c09d80cf0f6e 0x1c043d580370f42) (w 0x960128350806f 0xee25c838700a1 0x1182028c9df0e01 0x155429540cf8d26)) (q (w 0x65c2ac40e7885a 0x5b435881ea8277 0x2a5411c8adc8283 0x24fc1af418b82ca) (w 0x5b40c5848d154a 0x5060a0828f09aa 0x62e31788ad039d 0x14b20d5c665039d))) (q (q (w 0x5e415242ff85d2 0xc1407c4179854e 0x2ed43a240f989ca 0x3e62a180f8860b) (w 0x16a40ba8223040d 0x4662728119161a 0x9e418181db0409 0x2bbc28e42d385a6)) (q (w 0xb542a981af08be 0x16ac33b862505a6 0x3b408b80e902ee 0x96c07c84050556) (w 0x10842db86150c06 0x150c27284230d46 0x117c28e40e98aba 0x16ac08c867704fe)))) (q (q (q (w 0x17d422681af036a 0x31406181150582 0x108c30186a301d2 0x15742a184e50842) (w 0x247423040e984b6 0x139424982270c5a 0x1ecc2b28bec822b 0x2e143d9427f86be)) (q (w 0x9e418042d387be 0x124c2ce81df032e 0x18c41ef89b310ee 0x12ac335891d0ce2) (w 0x47447b85a2832f 0x198c3d383e100da 0xc063c3805106be 0xf241eb81290f65))) (q (q (w 0x188c31788ad023a 0xba418f87a3044a 0x298c4a1857f13a2 0xc0421e8051099a) (w 0x1eaa094c7b70f0e 0xb4e1eb89d505a6 0x27541c9835f0cc5 0xf5c16987a711aa)) (q (w 0x1e541af42d38f6e 0xc06438866306da 0xc043d38a1d1715 0x474244867110e6) (w 0x1ea409486df05a6 0xcc3d780510f42 0xdc3c380070f56 0x65c3cd412993aa))))) (q (q (q (q (w 0xb3c02887570f5a 0x1ebc36387b30a22 0xe9c08187ab0f0e 0x4a418a857f075a) (w 0x27543db8037087a 0x14435a87a88253 0x65e09487ab0066 0x199403686030169)) (q (w 0xfdc08e86df0ce2 0x1e9c10d89c907ae 0x9fc3a988ff0992 0xcc02887b31686) (w 0x4a43c389d50f56 0x9fe1db8780816b 0x1e8c4f281490049 0x121c2a684910b3a))) (q (q (w 0x6b407f402580a2 0x9fc24181730412 0x12ac33886030f0e 0x1e0419e427f80a2) (w 0xfec012827f06ce 0x1e1c4ea80370066 0x23d41ef83b709da 0x2d43d584ab0cca)) (q (w 0x2254241427f80a2 0x26a04ac099012a 0xd9c241820f112a 0x25604a80610742) (w 0x1ce43c08227002d 0x9404a81490f46 0x1e943ab87ad00ba 0x19c41ef83b70066)))) (q (q (q (w 0x25ba012c0510956 0x12fc01e80590b7a 0x244049844b06fe 0x1454114845700da) (w 0x247413f80250dbe 0x19ac30185c311ea 0xf7c25586710cca 0xdc081803300a2)) (q (w 0x1e1c4ea839b0f56 0x960cb80b50252 0x121c30189ff149d 0xf2428a82290ce2) (w 0x293418080610dbe 0x1eac01987af00a2 0xde05a878713aa 0x121c3d185391479))) (q (q (w 0xd7c48e841b01be 0x12ac012866b0f62 0x2d401b87a707be 0x15943c387ab00a2) (w 0x8fc47f40258252 0xf60408a4c806f 0x1ec202cc3330049 0xb8c39a85190c7a)) (q (w 0x10c36f87a705b6 0x3c403180710082 0x18421288f91182 0x1ea036c051014a) (w 0x16b42d080db07ce 0x10a405f80bd00da 0xf1424480a50872 0x1443d287570f5a)))))))) (q (q (q (q (q (q (w 0xdd44a582d680db 0x16dc17184ad0a2e 0x247433288b90ce2 0x2d8203dc4ab0cd6) (w 0x13342bf84b105d2 0x1ec1c183870f62 0x109c216842b0f6e 0x16dc3d087a50f5a)) (q (w 0x1ee02884ab0ce2 0xb5c16d81d70379 0x1ec53b88db0a2e 0x22e42d085ab0bee) (w 0x19c433280bd0b6e 0x1ecc1ef84ab09f2 0x13c403a8071006e 0x1d5c0308a4d0f4e))) (q (q (w 0x3c43d780510f4a 0x1643d0870100da 0x275400381ef0e72 0xde01280330f56) (w 0xfb43d3803d0dbd 0x1edc5c287b307be 0x174c1eb86650952 0x3c401b88810dce)) (q (w 0x27543d587af00a2 0x1643d08739004a 0x138c3e440258f52 0xf627187b2806f) (w 0x18ca02cc6a30845 0x1384389406d85da 0x18c419f407b8e2a 0x256c3f040918842)))) (q (q (q (w 0x1af421240958e42 0x111a04cc4e112a6 0x1dc3a440b58c9a 0x11c40e389d7042a) (w 0x71c229412988ea 0x11d4238871d126e 0xacc48d41979112 0x83e0c187ae838f)) (q (w 0x12a410ac8af0689 0x11d454a8baf0436 0x5a43c2881514fe 0x71c404816f02da) (w 0x5cc0a28640838f 0x2a0410d847f0e22 0x275c5de8821036e 0x5a453f847308e2))) (q (q (w 0x71c40a816d02de 0x292c1fc4145859e 0x1404540827f847e 0x11d42398363028a) (w 0x51417488e4828b 0xc545af4145838e 0x5143e288e505a7 0x20820a2c1c706c6)) (q (w 0x5b42388bbd0932 0x11cc280836304fe 0x71c0a28a8108ea 0x11dc169857a828b) (w 0x5140e3847506c6 0x71e14782cc828b 0x83a13fc42713c5 0x71e2398471038e))))) (q (q (q (q (w 0xf7c32388b50ae9 0x11f43fd817306ce 0x11c44048a4b08fe 0x5bc0b48a7f08e6) (w 0x514412881502da 0x2ae441089d7036e 0x5b423a8471038e 0x150c10742d38f8a)) (q (w 0xc0652587fa841f 0x83e2398471041d 0x37c17488e51059 0x19ac318891d0926) (w 0x208413e84ab0ce2 0x14343fd83df0252 0xb4c40a847308e2 0x5bc0b48a7f044e))) (q (q (w 0x275c0a2882502da 0x83c13282cc81bf 0xb4c23b847101be 0x9f41e2881481bf) (w 0x20940e389d709ca 0x4a60cb80df028a 0x1dd423083e90275 0x1fac3b984670ad2)) (q (w 0x1d3c2458227102a 0x5b40b7816914fe 0x139420f869304fa 0x51441281c713ae) (w 0x4ee094819701be 0x109c09d85811059 0x275c24582e90252 0x11d423b827d038e)))) (q (q (q (w 0x5b40b7816914fe 0x37c0a28825032e 0x237418f844081bf 0x4a606f836311ca) (w 0x4ee540823d1479 0x7820a2c32b01bd 0xf7c21683871076 0xb843fd88091042)) (q (w 0x150c5aa8a4b07fe 0x1ebc23b84710b12 0x4a43c280df065a 0x65e0b7816d02d2) (w 0x1e1421683e30601 0x20940cb81290f8a 0x5a40b7816d028a 0xcbc15641299012))) (q (q (w 0x37c23a816d08e2 0x11c409d81291042 0x37c196847302d2 0x3c42e340df902a) (w 0x1c843dc4129930a 0x2d9c0e74095812a 0x4cc381413b8dd6 0x139445441458e76)) (q (w 0x1d0c099870a82d3 0x255c3368ace82db 0x23aa0cbc3ed02df 0x1c3c941c796b6) (w 0x190c06f81e6841f 0x99606f836483cf 0x2922006c0df0019 0x37c32f427d81be)))))) (q (q (q (q (q (w 0xb3606f8a0a855b 0x15c2169c0df05f1 0x37c56942f981be 0xc0e06f8ab68603) (w 0x177a185c0df1215 0x37c438431181be 0x2606f8008862b 0x12d202bc0df00ad)) (q (w 0x37c2ee433f81be 0xd9606f865a86c7 0x16e21bfc0df112d 0x37c49f43a181be) (w 0x37e06f898e87c7 0x14d21f3c0610ec1 0x26433d856b081a 0x99204cc4e10b2a))) (q (q (w 0xec62b6852d0762 0xe7c06b809f01b1 0x1cf436e8622813f 0x1d2c0b7875081af) (w 0x1d143a68ac50e86 0xa5c2e7416f8db2 0x125c0f442a38546 0xcc43d2829b088e)) (q (w 0x1f3c43b849304f2 0x6c40db87bb0656 0xe7e3b181ef0932 0x128c1fbc55f0fc9) (w 0x18a434980f7073e 0x21542ff86850bb6 0x7bc24c85fd0c02 0x1e921cfc35906aa)))) (q (q (q (w 0x1f3c15183fb8662 0xa641fd440d8656 0x1f3c20683bd0782 0x1eec10383f70656) (w 0x7bc24c839f108a 0x3dc0608706873f 0x1f3a1fdc68b10e6 0xe7e1cf82270656)) (q (w 0x111c1a0854305fd 0x744328864d0c62 0x131432482b50fc6 0x86c11282210dca) (w 0x1d8c1ad835506a6 0x8963f787f3096e 0x89417fc2190e0d 0xe7c0d8832b0f9e))) (q (q (w 0x25d41ac83550946 0x20f2112c49507f6 0x1f3c5f68a950162 0x12dc0f7828f05fe) (w 0xfec4ba839f0fde 0x2c61128565092a 0x275c24c81b70c79 0x12542b0835906aa)) (q (w 0x13fc3f242258f76 0x3f4197822485ff 0x25d21adc32b0f76 0x193c3428395016e) (w 0x158407e843f084a 0xd541a983330f76 0xeca05bc4e7092a 0x1cfc07e843f00d6))))) (q (q (q (q (w 0xd4c19987bb0ac2 0x2c7c4ba439f86aa 0x10943278685072a 0x12541aa8353087e) (w 0xe7c372439589ce 0x139c24a80b7047e 0xe7e09c87e6816f 0x1cfc10d80770162)) (q (w 0xe5407e87bb1316 0x2dc4eb84e70f9e 0x25f41fb835b0fc6 0x10b40d684fc8163) (w 0x9943f282f10966 0xd5c18e832f0f9e 0x233a05bc3330f76 0x1f3c178847b050a))) (q (q (w 0x1a9c31885b7065e 0x155c05b825b0a42 0x7bc1ab87e906b2 0x1f9c19987bb01fa) (w 0xfe205bc0b10fda 0x272411f820b01fe 0x2dc3f984c7152a 0x2de1db80b10fda)) (q (w 0x2dc09c832f0f9d 0x190c13240b78fce 0x25f43f1420b863a 0x157443740b7816e) (w 0x1fb21adc35706b2 0x7421cac0b10416 0x1f8c05ac4eb016a 0x1e341aa8353072a)))) (q (q (q (w 0x2ef21cac0fd016e 0xe542ab87f30282 0x2dc05887ed063a 0xd5448a4395859e) (w 0x19543f283b386ae 0xe542ae835b0d4a 0xd4c05a439581fa 0xdf413240b586aa)) (q (w 0xdf605887ed06da 0xc7424686171315 0x2c43f6828f0a86 0xdf405a87e2881b) (w 0x2d605b840d0f1a 0xd8a05bc0070415 0x1f942aa87f304c2 0x1eec05b8007063a))) (q (q (w 0x2d405887ed072a 0x158c1d940b18e7e 0x109c0d387e4816b 0x1fcc1ab835509ee) (w 0x195424e8981096e 0xd54223843f1282 0x1fbc27283f706b2 0xe7c39f40b78162)) (q (w 0xbec0f441a78f9e 0x1a4c31183450362 0x1a2c49386310516 0xd641aa89810972) (w 0x1fbc11384e50ec6 0x20b8162 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5821333838919109726230351664373774),(1,15772065906),(2,13893034119),(3,1007731),(4,98967590600871),(6,98967590600843),(7,1917051),(8,810742502202146832),(11,589387338420411849408985627866589747732494),(12,14832746610),(13,7600927850411183169551),(14,16174940333),(15,7674638260567306018956),(16,1135035762783256687),(17,37782879903088132489469969),(18,12214755382),(19,100954604177827252956790798),(20,15167774855),(21,7600418889221626085390),(22,113257348980766),(23,139103992987762),(24,289712427452904645289872523298),(25,12214722614),(26,60486364449180741304786930597185806368),(27,1080966172600033338),(29,309519165923762285324668370958),(30,1080963973576777782),(35,294664187425371560069514461218),(37,544755279586764162646475440272),(38,936862535503962257),(40,12214255649),(42,294663884419202946561789394975),(43,1139509673315336306),(44,203967595200622),(47,85768014356507),(51,139104060293234),(52,36876591285657796515979290),(54,276878198174161652819479450289467636353755606197534754),(61,131957099716632),(63,932325396946477086),(68,5111677307635810918506126058455071),(69,1572897),(70,309520072249192106574746091552),(72,36876591425279282448367664),(74,1135012671697158205),(75,1135035762783248462),(76,170161456581011569414705721242754954313760),(79,25577393817149227866545685442497480800465225596934),(81,2474728823654070882577911254343706),(82,35667370372187780586659854),(84,66497856892333821558620298),(85,96211562668063),(87,1099006416277102706),(88,16173785143),(89,62266800968614701435314191),(90,1558295503346032671),(91,4353945070581343248431),(92,747778050270777577357435068458),(99,8377647825138995449960361045000223),(100,113811735601266),(101,309512515282083774287235506198),(102,1288047087694594070),(103,15200626083974951534640),(106,37782510941170765541015584),(107,96722920871096011880398878),(109,67793102531189453443060742756298670112),(111,132503232151720),(112,309519165923789313519502458912),(114,579418204928105496301164691488),(115,37783285790007848596013088),(116,11327920135987659663918200690932460338003256270876),(123,1288047087694561294),(124,2474738732008870796822583477223446),(125,1135039063197065312),(126,132499137585207),(127,129206643695786),(128,1080992565644091446),(130,1445708812069117983),(131,302085178237160657725253959694),(132,127556637892777),(133,869295894763380881),(134,124258908258418),(138,34156139369243294849949728),(140,27587103532848423576303947098332945965984338075658),(142,193520556703776),(143,1288047087694594062),(144,193520556802080),(145,292187098088962311210368491545),(147,10469253151),(148,302084875673628346787643514902),(149,11806208973589243486237),(150,1139543212715114672),(151,1499182),(154,35967941480506618435289105),(155,105565598990369),(157,12987642814167827873808),(158,279807093454649707523289243680),(159,1585329197751148561),(160,139104395567159),(161,8855301948774091194429),(162,102261091418145),(165,12765583798203610259485),(169,102262836715550),(171,91819019944070),(172,94018043199622),(173,309519467786282299260091490318),(174,124804368777350),(175,37783285790013895976951867),(176,9298239982621621100591),(177,14905419600110310195234),(180,106110456291358),(182,6510297121),(183,623994323982733325125671976990),(184,23757471843),(188,767611684758361278896310435880),(189,1080966173405634672),(190,8892375579808369025160),(193,127558516924591),(194,1139544859902058653),(196,819750800968704134),(197,1445708812874547232),(200,1139539912234213546),(202,34155991763780352463994912),(203,309519165923789312967666040849),(205,36876591425294127935930394),(207,302093036956031999753815719961),(211,12885450785),(212,8597119583838905966732),(213,1855536378965262368),(221,128648162664478),(222,10994736874783114616842),(223,10994736881380184383498),(227,131955221340271),(230,56221766037669437796352171),(231,1585320401323032608),(232,12322780866295170981919),(236,470971068918818948124597689843786860150794),(240,193520556802128),(241,105557411676206),(242,35665710003086612272193550),(243,1085496717980836020),(244,7464206541842138004810708526923810),(245,139102986281074),(246,792352958149339777467081490464),(249,309520676490623888115099762719),(250,8855365002462174257199),(253,99517816004722),(255,302093036956032014048943144986),(261,309520979312383612629425709088),(263,35667554925196912213024790),(264,11145265878355706455702469250025035087348274298911),(266,1589806406348177440),(268,2398324453952106733582),(270,20273120532418444897393899533225943065),(274,837765196122251331),(282,2271877479334687806636249575604240),(285,710615365872289090911743508506),(289,139102315233394),(290,1085473625686343713),(292,113256207859745),(296,16912195614),(298,1393962652311626479378268270735714380721438751),(300,777464128104497187087668625439),(302,4317051569788667977746),(303,1523835),(305,16443154546),(306,204),(307,100617327632498),(308,124257364500594),(309,950361788171845811),(310,927784407883046935),(311,8892393617848190492787),(314,9298244486225611669684),(315,1080969473349263407),(318,1810641),(319,12987503185538090393632),(320,3501383070581053986107205716584766583720722438),(322,3501383073074167873625085761191209626340040750),(323,15570804917),(325,1072092041962597307233769701408),(330,309520977762821076142776508458),(337,302090617443996643330334392343),(342,139104597410001),(344,272370990074094800674102657038),(352,36876591411765184360210458),(353,132503433551986),(354,16980517057),(358,16980353181),(360,20273120532419653823213514162400649238),(361,1810635),(368,1099007516862759026),(369,12765696388194831515674),(370,100949364703452945466384398),(371,2231330003076105049099598135771150),(379,940939013525403961419945697309),(380,139100838666354),(383,24785709721996419869696014),(384,98967590625448),(385,16174948497),(386,10469253150),(387,134154512908402),(388,7121285486749087408273),(389,13893189777),(390,86447051359318076710838304),(392,1139543212648177852),(394,14027448465),(396,129758144053362),(398,15772442738),(402,8855365002463449587776),(403,12281446446),(404,100061598179351),(414,12322920481182758518798),(415,16175136989),(416,1441187618913452064),(417,528181378281776873853403463729148384788512),(418,1441187618644951072),(420,138554908246131),(423,579418202123984207818229235726),(429,13651122102527513288759),(431,15705333875),(432,34458075586179676921987090),(433,9335137998015013961908),(434,14832762994),(436,37783101309060161311834191),(437,76170960639791922366119983),(440,12987588797364873723936),(442,13577312605488510738503),(444,411079378153817808309071771250501725012002),(445,113813212414094),(447,1974493),(448,13392845157603515949088),(450,139104597278893),(452,72842392754699580916326432),(453,12765628834200420605963),(454,20771479611373918284407259527203119136),(455,12175328513094859710474),(456,16980549746),(459,14161174642),(460,127558516859049),(462,15704481907),(464,1017927327454445736),(465,13577312605488510795824),(472,16980082802),(474,9298244509318241714317),(476,7707939643711617773671350822092860),(478,36876591425261138560073742),(480,19647110820264355939139598),(481,57491443542417847953778846112267059206),(482,4501537039220810154016),(483,3579082717203525926944),(484,1585329197751205905),(485,940872213031940002235445379123),(486,2535585955985303143781221217329166),(487,8744815161659289624774),(488,1135039609061081257),(490,1058470170803470504),(497,1139543212648366268),(499,1695759),(501,309514329630111447007919161370),(504,309521886338902304170252255258),(507,8255266883),(509,13392637968926885797902),(510,936862535235518603),(514,36876591425274334310449174),(515,14020088513050675347548),(516,14161166451),(522,128107198701682),(523,72544183090809514660061227),(526,5111761489374380108235957267071006),(527,227057339383918),(528,237502699847790),(529,230905630081134),(530,228706606825582),(533,117269494288334069109948482),(536,1053955574985515066),(537,113262180548635),(538,14020088513050138345532),(539,139103389237362),(540,35667370372187780586659862),(543,235303676592238),(546,1032479775902164654429017956383),(547,233104653336686),(548,29319845686869884500394006),(550,36876480744811541320515610),(551,36876591285657796515979286),(552,36876591425261138560106518),(555,34156213174251579578253329),(556,37783285789990254262222880),(557,1585335794820972573),(559,23757406307),(560,13577312605488510992432),(561,14020088513050675347516),(562,11806479192865622130736),(572,131955220668440),(573,11806479192865622130720),(580,4501537039220810055712),(581,36876591438790081330405408),(583,9335137993614417010803),(585,11806425149670160719904),(588,11677851755),(589,10552375365456609140750),(592,37783285789990254262239274),(594,12322785372643577421855),(595,12987016787981905428497),(596,1585335794821455904),(597,1585329197751590944),(599,436892596644823057),(601,129207784546474),(605,70424098452162096331489297),(608,277331515939561726010775109666),(609,37783285803524145505853482),(610,307042983687456028022492430370),(613,132506923172013),(619,1135039612953428113),(620,594273485399701202984138915872),(621,1139542662825083061),(622,1080977166776877137),(623,1135035757279961163),(631,2535603291982294453977864919719968),(634,4612208489316584226848),(635,139104060407922),(636,3579028655864109285398),(637,36875816580977688481890330),(639,27506087995559712257204238),(641,129208187142258),(643,11806208973589042167833),(644,11806740428032691372064),(645,623994322433395995012428587040),(646,15571108047),(647,272366455901177885670498369550),(649,124257364779122),(653,7545972485668694524207276902482002),(655,36876591452328371358941234),(657,36876591452328371359072338),(658,139103388975218),(659,132505044263057),(660,9335070435771581644914),(661,36876591425296876782092320),(662,139104060145778),(664,2398346975798534291481),(665,916113412504581402556717522997),(667,8276139231400154659469378485387314),(668,138551418495091),(669,139103791677554),(670,8338874179505261527154),(672,36876591425276533602140186),(674,213862998491190),(676,98967590600800),(677,11806208974138932191257),(685,34155991763773753313845280),(693,36876591425279282448302112),(694,139102986403954),(695,29319845736432572427624479),(697,124257096343666),(698,12322906976431257542726),(699,8855274878243026100282),(702,139101979770994),(705,1393957206464263975729614395201538190475542559),(706,292187098310467369028666261533),(707,13578424996245872812077),(711,294653607738034443126019719199),(712,29319808793399880902377501),(713,131949046652958),(714,4612217506962676211772),(715,436899193714614294),(716,4501537040870077489184),(717,11806208971939372072977),(718,34155991763773754454695968),(719,36876591425296876714860573),(720,14351864145614343323654),(722,14499438098204019736582),(723,14647012050793696149510),(724,14315123789751604543522),(725,14942159955973048975366),(726,15089733908562725388294),(727,15089887040847405711394),(728,3449143),(729,272366455901177885670229934094),(730,309519768837001462063827255318),(731,3547451),(733,34155733428273785071722518),(737,3547409),(738,262473514573395310948597170186),(740,3514649),(741,129205905178738),(742,129204831051806),(743,36876591425279282179866656),(745,3383583),(749,3514655),(752,14647165183078376472610),(753,14794739135668052885538),(754,215512265932854),(755,224308358955062),(757,10884029392041627942946),(758,128655343706208),(759,475406757559489587491872391193),(760,11031603344631304355874),(761,3219755),(762,4243246565901516333082),(764,13288988841),(765,309519166034514816707618005052),(767,3481903),(769,3547439),(770,302093036956077033001578782746),(772,279806791223253364956077490202),(773,35665710003085513230376985),(774,128656685785135),(775,36876591438811523149332527),(776,14020088505352482938909),(777,124257096065138),(778,3547447),(780,3383611),(781,264943046905883795369207521306),(784,9335137998015014084814),(785,1441187618913386528),(787,343044507442738779007729504566237886537760),(792,3547457),(793,4125806662055278611473432932578596793771950114),(794,13355992209000575352867),(795,14647165200672710262850),(796,14942313105852063088706),(797,15052993570294320398402),(798,36876591425302374742835242),(799,19647258394216945615552526),(800,272366455901177885670498418720),(802,3318091),(803,11142342363015744405542),(804,1085497266461343889),(806,3481935),(807,3514703),(810,3514715),(811,37783285803501053144326176),(812,2842945),(816,9597673587),(817,124258706964654),(820,123616834470152191827386402),(823,3219811),(825,869298643206905886),(826,113809520910451),(829,36876591425279282448367648),(830,109412398870107956041179215),(832,29319845682389375690997777),(833,2974017),(834,3416427),(835,11437499272096421175318),(840,1080944184179867760),(842,302077016844076552413734240282),(843,1139543212648267957),(844,1022612221130992629449635618845),(845,132504104542323),(847,1085468677078622323),(848,2535603291075452371180973009010735),(849,3449203),(853,122406174417886809864421391),(854,1053922586415644778),(855,12986944727088460570656),(857,129208186880114),(858,4612217503663067455520),(859,1085473625149415454),(860,34156139369243293977493518),(862,3416445),(863,127556302315634),(864,91281500304216125042147366),(868,97020798561116511823216690),(869,4353918048985189834794),(870,1860051525008474171),(871,1080966172666748955),(872,1135034661795692659),(873,86441553675610017862246425),(875,927843781712404495),(877,106115288629278),(883,3579028655864109285390),(886,1179681),(888,279807698323392388059114111008),(889,7637875372410832822414),(894,98967590600728),(895,1139540460714762354),(907,52178486683627208446127590441239322671),(915,1010265462141132823406800551968),(919,302093036955887881816960663577),(920,16912711773),(923,132505111224489),(935,36876591438790081061969952),(937,16174932173),(938,13893157006),(940,7637771781922016583734),(942,837749804301860922),(944,1695886),(946,20771662180298961502388160993769775136),(948,927840490828922958),(950,510089331487755554103688167456),(952,80273610948704),(954,111225344864161880439529519),(956,272361317486802147735217848334),(958,272370687658154441881203982350),(959,15385147574504645165116),(962,1135006073687965820),(964,423408740666738574170674905102),(965,131957099716698),(967,111230030490280091386773534),(968,272361015070861788942319140878),(970,1058460275534569670),(971,302093037140544473188650049562),(1055,12322934001327489499206),(1056,2629919),(1057,86445796998699725688659990),(1058,11142315338119512449038),(1060,783720353071489158),(1061,128657693212879),(1062,932357836364963985),(1063,113256140496911),(1064,837722313356206107),(1066,3383599),(1067,1585320400517603359),(1068,2892063),(1070,1135020362305347662),(1071,1135039612819210412),(1072,1080977167783157775),(1073,10552181678238582693913),(1074,1080943081916342302),(1081,3547423),(1082,309519165923712734181814820878),(1083,11806425149669892284448),(1084,2482463),(1086,10551893420373096783894),(1088,10551947470165694996494),(1089,86441775180659589822799886),(1090,86441110935733452277014553),(1091,1080956830509563958),(1094,747772005198944158732723142670),(1095,12886081569),(1096,1585329197751197713),(1097,132505111232681),(1100,10551974489564368805902),(1101,1053891794787754027),(1102,1080992565912526906),(1103,2629947),(1104,1139543212648366288),(1106,111225787599531549674766416),(1107,3121505),(1108,12952387614),(1109,851266649557827614),(1110,3514721),(1111,2892097),(1112,309514329630138468605683433504),(1115,3121473),(1116,3383643),(1118,102265050619931),(1120,3416379),(1125,837769589873172507),(1126,309519165923766794971609792538),(1127,11806479192865622065184),(1129,594245071879327059109264850984),(1130,13960339658),(1132,294649376460740778028737757198),(1135,2547999),(1139,131955220668446),(1140,1080977173152391232),(1141,1581102),(1142,10551893412126692392977),(1146,3383631),(1148,3416411),(1149,1139543212647899305),(1151,16174915760),(1152,4169450606599229530144),(1153,96721149956632892974497840),(1154,131957099716638),(1155,6127174713953596460767720884399918240784658161119623196524550),(1156,1085497267736461486),(1159,927847083804196911),(1160,927847088032440384),(1163,94904624852840169098043423),(1164,132505111175335),(1166,3481969),(1167,131957100232815),(1168,128654538301536),(1169,1080992561818869790),(1171,3383659),(1173,8855364996965891448886),(1174,294663885489303280962750513194),(1178,2028404386284037923462673126735878),(1180,91277958146518317667762190),(1182,6863008486290155315225),(1184,3481963),(1185,139104060407989),(1186,11585073225236054728730),(1187,896306371543924372040243961903),(1188,1499259),(1191,1080959577744744497),(1192,9335151504413634830508),(1193,14020088508102268911676),(1194,14094557334),(1196,1531950),(1199,7084387452663326171179),(1201,309519165923712737481087778833),(1206,13577312604388730871887),(1208,8633940996796946661425),(1211,123615100291544634567647238),(1212,37783285790007848596029514),(1213,940931148534693687421135396896),(1214,1974479),(1215,37781330205425513064038426),(1216,13356005721448725102666),(1217,16174940336),(1218,10551947470165694996502),(1220,9335151511563212128460),(1221,1974448),(1222,12765709902292852490266),(1225,1139539913509298381),(1227,11585118260682304167978),(1229,122407096840658888262115334),(1237,2535581008154634621428875781341216),(1238,3579078213603831447581),(1241,111225344855148633803726895),(1242,15168102569),(1247,122105197422654854925770786),(1250,129758143275051),(1251,279807093454708262015361998880),(1252,16175169744),(1253,128655343706227),(1255,1058459725644292241),(1259,1425454),(1260,96718234826095207838384153),(1274,100062001111097),(1275,114363102011527),(1277,8117414168128933568652),(1278,14094033031),(1281,114912791191696),(1282,13355929156955920621615),(1288,111834013685666696240185394),(1290,1017922379652120710),(1294,86441553765684210439553055),(1296,3874140543242431954978),(1306,15168299174),(1307,1017927327454445702),(1309,1085497266528592017),(1311,1139544862318362829),(1312,1080977166776803358),(1313,16376463417),(1315,11437499272096421175334),(1319,15570952358),(1320,16175087782),(1322,828762947891413043),(1324,1139531664957087853),(1325,139103791669429),(1326,1135039612953428137),(1328,113259361722383),(1329,1139539913106366621),(1331,129758144053347),(1337,128656685785184),(1339,12765561280206010277919),(1340,927847080649941007),(1342,98967590600734),(1343,864790096045736000),(1348,1053955575388168256),(1349,1139543212648366256),(1350,27381350499),(1354,16175169712),(1355,138544975421470),(1357,16376537272),(1358,8389615646),(1359,139104395558942),(1362,16174784685),(1363,139104395567134),(1365,1139540463667871925),(1369,1139544860908757149),(1370,1012654900665982928595003260938),(1374,124806650757288),(1378,1080943078694838302),(1380,7651278878),(1382,1099005867662516396),(1383,106390084321065885076029457),(1384,1053941280395296874),(1387,2231290379322260624283360104275982),(1390,1085491767225467048),(1395,27587070081730625902063692719007721929571882385414),(1404,122408351372412926619615298),(1405,6126025545815589565057008316809254),(1406,27112915043),(1407,123315045737123898500644930),(1409,11585037196439035723823),(1411,117570471193471488694116358),(1414,117570471175457090184601610),(1415,309514329630138465305336471574),(1417,12765583798204147130397),(1421,11843327642267988451354),(1426,7121294487350735511648),(1429,9297807593624872656977),(1431,128656685785178),(1435,15570616391),(1440,131957100494959),(1443,1002758937318736161087940681743),(1453,131955220668463),(1458,104576695564622343550132250),(1460,10469466139),(1465,1080962878159519856),(1467,1135035756072149085),(1469,122407096840672632358789126),(1473,864776896872423488),(1474,139104395854029),(1479,1053948423999193194),(1482,128655343706142),(1484,138554170097787),(1488,10552672619530864033806),(1489,2312459641490674747247342876098591),(1490,12483256350),(1497,76471642491624498616574016),(1498,10469777441),(1499,9298240005716868702286),(1503,1135009369000501275),(1506,9298212957725321977899),(1507,927803652155514904),(1517,13614206068893428342816),(1526,9298244509317838848174),(1527,1135039612953796816),(1528,896305464738879200474060775471),(1529,6862837375893064073265),(1530,16107798640),(1541,97019654687312215718232095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2540917 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69c10583b10fe5 0x14ea130c0b70f9e 0x90c24884110212 0xc4c18782dd00ae) (w 0x1fcc0d3820a80af 0x1f3c05b826100ae 0x178c15b8090816f 0x146c2bd86a905d2)) (q (w 0x89c1ae87630fd2 0x148412b85230a5e 0x1fbc27284230d46 0xd5c2a183590162) (w 0x12744c084b70fe6 0x111c31e89410362 0xd541fb80b70a86 0x1fbc3e784e506b2))) (q (q (w 0x1c20f40918162 0x150c05887ef09ca 0x1c1c04589d8816f 0x1fbc3c680b70c52) (w 0x172a05bc7cf0162 0x56418083730302 0x99425981cb0386 0x1fb418e851304d2)) (q (w 0xcac3c68091016e 0x2de5f887ec8123 0x192c47c80b50fc9 0x1eec1aa835303a2) (w 0x4263c680910e7e 0x13941ad855d00b1 0x1eec05887ef0f1a 0xfec05b40598122)))) (q (q (q (w 0x198c0998061063a 0x9943f3870706f6 0xd542c4854306da 0x1e34272828f06b2) (w 0x2443dd80b10fde 0x2de39f81090fc6 0x1fb40c0c31d0cc5 0x1f8c05b822500b2)) (q (w 0x16614780910212 0x246042836f0ea9 0x19343b0883f0fc5 0x2d427f865d00c2) (w 0xcbc3dd873f034e 0xd5c1aa83530666 0x1f9402c80b10fde 0x28fc13240598fce))) (q (q (w 0xf9c27f40b18722 0x1cfc09c835706aa 0x1643d2832d0f9e 0x2d63dd87e50fce) (w 0x2d43f1807705fd 0x4e41ab83550f76 0x1f9c19687cf0e7e 0x235205ac0590f4a)) (q (w 0xcc405a40b784fa 0x1e9205ac0590f4a 0x2d43c68059066a 0x1c4077811e80b3) (w 0x16405e8ab4816b 0x69e42c84a88213 0x992058c0190161 0xb1c36841b1899a))))) (q (q (q (q (w 0x12440bf86b30922 0x29fc268826482ff 0x12920bfc1b102fe 0x88c510873d06ea) (w 0x23d448e83a3043e 0x240408e86650cd6 0x13943e883250116 0xe9c1d687dd11aa)) (q (w 0x9c413287d50992 0xc9c25b875f02fe 0x6c6060845082ff 0xd120e1c70d0e8a) (w 0x4820e8c11f1082 0x21042a5420b915e 0x27da10fc131110a 0x25543fb422387ea))) (q (q (w 0x1072112c81909c6 0x24f4381426190ca 0x19c431880d5068a 0x229c203427d8952) (w 0x129a16ec42d0952 0xb820a3c147042a 0x140c2e581870a8e 0x320c3c31d06e6)) (q (w 0x3618e89b50ae6 0x3450a84110a79 0x2c0e481c50396 0xc7413284b3030e) (w 0x6240b281cc801b 0x43435981fb0426 0xe5c1348613082a 0x12cc0c3800d02b2)))) (q (q (q (w 0x5a006c31d04ca 0x81c0a782a30f5a 0x17fc210844f00ee 0x332086c059088e) (w 0x56602c80f7168e 0x10aa0c3c6210d2d 0x176c1ee80b5161a 0x16421f8489078a)) (q (w 0x61e0c383628313 0x71615388df0199 0x20da0e4c4cd09ed 0xb4c1d384a909ee) (w 0x253c2e9830b0cca 0x22c3a682191132 0xdec19580610fba 0x1c54132881906da))) (q (q (w 0x12a441b41cb8f66 0x174c17486650ada 0x1ecc38a830d043e 0x20343ee874d0272) (w 0xedc00c89d71032 0x30409885b4839b 0xba416a41318572 0x10b40c5847a8427)) (q (w 0x28dc1ff8a108317 0x1b3c1788530842b 0xcc43e4421f8f92 0x9a619687dd05e2) (w 0x20da153c077025d 0x97416b426984d2 0x13ec338840b0b6e 0x9a421684a909ea)))))) (q (q (q (q (q (w 0xcc43e48243106e 0x99c147880d013a 0x1d3419687dd0272 0x4e64a483971032) (w 0x194c05a806307dd 0x10a42158637161a 0x14c43ee425d80b2 0x20dc2b682e9063e)) (q (w 0x199409084a9084e 0x3342cb85d30e5a 0x99e38a81330182 0x1d3440681390f66) (w 0x1642d341399032 0xb4e02c85aa84d3 0x18e216ac0590b59 0x16431d42e180b2))) (q (q (w 0xbfe02c85a085f7 0x266a180c0590b49 0x1644bb430d80b2 0xc4e02c8af8861f) (w 0x2bfa193c05915cd 0x1641c6435380b2 0xd5e02c858286ab 0x2c321acc0590d55)) (q (w 0x16449a435b80b2 0xd8e02c8b0686bb 0x5a1b7c05916f5 0x164063401780b2) (w 0xdce02c8906818f 0x1c9a108c0590421 0x16406d437580b2 0x95602c825481b7)))) (q (q (q (w 0x10aa140c0590501 0x16408c437d80b2 0x3a602c80e88233 0x1ffa02cc059013d) (w 0xcac19881cd0396 0x1a4204fc80d0666 0x49c18241cb8106 0x73627382e4824f)) (q (w 0x1e5a172c4e11149 0x126444643058a86 0xe3627185fa8667 0x25521a7ca73069d) (w 0x4d44eb43958812 0x1edc4b186de826b 0x1ecc3d887a30f42 0xeb6270872a873f))) (q (q (w 0x1df20d5c5d30355 0x275a1d9c4df177e 0x138c41b43ef80ee 0x1504149845087ef) (w 0xfee58d86228527 0x14dc1ff83eb0449 0x2d41df82d505c6 0x47c00a825b0a86)) (q (w 0x89606680c30176 0x75411287610ffd 0x1954406817b0ef6 0xad4030861d0d46) (w 0x47c30c86290682 0xfec4a2861f0bb6 0x5ee36787c90bea 0x16a411a806306b5))))) (q (q (q (q (w 0x7e415b82b502f6 0x18a408f80cd0682 0xfec30f86190bb6 0x1dec41185f5128a) (w 0x162031c6cf0f92 0x48408e801301de 0x22b406c80cd1132 0x30409985c90bb6)) (q (w 0x1664af87da8027 0x1d3206cc32f0115 0x22c37687410a4e 0x3644eb84e509d6) (w 0x6ac44040d98266 0x5f44eb40ef885a 0x5ee0d081a3034a 0x217a0bec6650955))) (q (q (w 0x1f420d0c48d0d3e 0x68e17880f10146 0x6963fa84e31019 0x200a0d5c0c10389) (w 0x21720e2c83709c6 0x8960d2842d07ee 0x1ffa11ac35b06f9 0xb8e10d82271306)) (q (w 0x1d5c3d682d501b5 0x113c44280bf017a 0x2fe21f85db016a 0xf0a06dc24b1125) (w 0x24a125c11f00ea 0x19c2049c34501a6 0x3c43dc40d3802e 0x974125435b8fa6)))) (q (q (q (w 0xf741ef8451023e 0x10fc32a85db07b2 0x89c4eb424b8a86 0x150c060844e84bb) (w 0xf0e18a801e877f 0xb2c36d805b0482 0x1e521f5c1250dda 0x1214132835f07e6)) (q (w 0xfde376817306da 0x150c52380d10555 0x1084068c61504b6 0xc1a1fbc54307ee) (w 0x293a0fdc1fb04c6 0x91c04d81a9033a 0x1fc1cb81fb14fa 0x9941f9805d0de6))) (q (q (w 0x5141f5810b07ee 0x1bb45da832b04be 0x3641968051024a 0x150c107407f8266) (w 0x121c59b833c8137 0x67621f860f0c9e 0x183c564801b10e9 0xbe435f8751090e)) (q (w 0x1d3410d8a7d0ce6 0x81c0b9819c8037 0x150c05984210c06 0x86c3a68a410036) (w 0x19cc53e8351048a 0x1d0406c832d00a2 0xcac0a2825f00fe 0x1b6c0928bb51152))))))) (q (q (q (q (q (q (w 0x14bc2ca401b8266 0x1244564874d0a9e 0xe340b640b39316 0x173407e874b0e9a) (w 0xc7c45585390166 0x6c123835105d2 0xcb402883390db6 0xcac0a2807f0e82)) (q (w 0x4cc09286ed176a 0x2ce00c89fa8037 0xf5c0f0842713f5 0x150c3668665003e) (w 0xc6c02d82410166 0x51400d816b02ca 0x1fc3768bb50656 0xcb4028812501b2))) (q (q (w 0xbcc0da81188037 0x10842fa844d0c06 0xce427280e901f2 0x7e19680510a86) (w 0x1c4c00f84cb0e29 0x275c38180f1060a 0x74c055832b0482 0x1c3c19680510672)) (q (w 0x1c081870b0df6 0xb2418b824480ff 0x17d2055c69b0dfa 0x1394074801f05ea) (w 0x7e19680510672 0x36612382cb06a1 0xcac38180f1003d 0x2ac38a832f13ae)))) (q (q (q (w 0x1bec387800700fe 0x40c37c86ed0e16 0x92422e83a080ff 0x12e40db8369125a) (w 0x10b4001871304aa 0x121c10d87190e2a 0x1c0c1a882f9048a 0xb2418b86bf04be)) (q (w 0x14409281670656 0x1c2c37d870f065a 0x6c5da807f0df2 0x60438940ab93ae) (w 0xfc41ef81b70e12 0x12442a7852f03c2 0x97c16589d7065a 0x1c5208cc6670e06))) (q (q (w 0x10b4222811907a2 0xc7c381871901e2 0x91c06c832b05d2 0x49419780ab0dfa) (w 0x1fc37c86ed0e16 0xd92055c01b176a 0x16c05989fb062a 0x1fc055816b0636)) (q (w 0x6c5da86ed024a 0xbfc23785a88037 0x96c0d781b50a3a 0xf3c51b407f82a2) (w 0x88c324836d07ea 0x13ac27287f71032 0xf0c05940ab93ae 0x26c2a4805b0167))))) (q (q (q (q (w 0x30415982c9068e 0xcac3e0870d0e8a 0x2c92055c32d0156 0x2ca06cc3510216) (w 0x1524490805b0136 0xacc16483470156 0x49419587c101b2 0x1c343a280c1065e)) (q (w 0x16e19680510036 0xb6414f81170411 0x1b1430185b71606 0x12442a7852f08c6) (w 0x297440c80fb04aa 0x204c3b7832d00a2 0x4941a882e90e8a 0xc7c40e8817036e))) (q (q (w 0xc241a887c10bda 0x6c09289210596 0x2ae02d832f13ae 0xd4418f85390019) (w 0xb2c055805b024a 0x2154067405b80b6 0xa6435f8203090e 0x6dc40e82550a86)) (q (w 0x1dbc40b84db01f6 0x2ae40c84e51026 0xd5c1b181af0b51 0x150c074825b003e) (w 0x139419680510672 0x10840bb80d0803f 0x2ac0018543003e 0xcb402882bb04be)))) (q (q (q (w 0x1d14409876f0e1a 0xcbc4eb881909ca 0x7e00d87c104e2 0x117410283a1109d) (w 0x95434e892d0c06 0x3ec40e8461036e 0xc17c8487102e 0x1dbc196825f0d7e)) (q (w 0x206427287451026 0x26c3e0831713ae 0xc5c19587c1003e 0x20642a480c109ca) (w 0x93412382410e8a 0x144081805b0436 0x275c00d870d065a 0x22c3768127065e))) (q (q (w 0x7e04089d68037 0x1c52028c23f13ad 0x6c4fa87090b32 0x26e2cc870880b7) (w 0xd3a055c4d304c9 0xc1438940b3909e 0x3e45c740cf8e06 0xc143ed874b0182)) (q (w 0x12640d840d1819e 0x33c06887c70e76 0x1082067c9d70a86 0x3462728227002e) (w 0x23545bb83a709ed 0x48408e842707ae 0x30407b85d30cca 0x198c030835f0e96)))))) (q (q (q (q (q (w 0x6c1b6826506f6 0xcbc389832d0f62 0x275c00d85ba81b3 0x30406c87fd065e) (w 0x3a6389832d0f62 0x1ec407e832b0f8d 0x3a43a540f9865a 0x1d2a074c0f9105e)) (q (w 0x202c00780e9017e 0x6c06c87fd0c1a 0xcbc4eb8713065a 0x36611c89d6817f) (w 0x1cba074c5f913ad 0xbb41bc40f985e2 0x40e213812081f7 0x222085c6830681))) (q (q (w 0x16344eb891109d6 0x45e243859c8113 0x1c6205fc0bf102d 0xba428441198d6a) (w 0x49e4288804824b 0x2072099c33b0509 0x11ea0a2c12712fe 0x107c31484590266)) (q (w 0x195c099c4251182 0x5440a7820882cb 0x5b643980f682cf 0x20ca0cec3ad0e59) (w 0x2620d4c83709c2 0x167c38d409985e2 0x5e62f581788363 0x7861048417040d)))) (q (q (q (w 0x7ee3e08b650f8d 0x28d2051c42d0145 0x4440415782ae 0x1a6034812e8003) (w 0x292107c0610dcd 0x2e8c097422387ce 0x10a41704241851e 0x12dc18c424582c6)) (q (w 0xbac1bc81e9035a 0x18a4284887705da 0x17642e9891d0bfe 0x1182123c227051e) (w 0x1d82124c46b08da 0x2140e540818102 0x72e16985f6810b 0x1d41b941bd837a))) (q (q (w 0xef4115822f00e2 0x83a126c4e30422 0xf43d3420f87ae 0x11ac236896c807b) (w 0xbbc149812a84ab 0x4ae20f862901c6 0x5a066c23b0199 0x9c64eb8077044e)) (q (w 0x1dea142c0c501ed 0x200a149c14f0c8e 0x201c2d442998cae 0x51a15dc0f106c6) (w 0xf2c53b41478466 0x186445c86bd04b2 0xb2617886290c56 0xb2e0d984bd093d))))) (q (q (q (q (w 0x6ce0d981dd093d 0x1c4117822b06e5 0x11b423140718422 0x132413241dd88de) (w 0x298428742e19392 0x9bc17481ad13ae 0x86c501831101fe 0x61c4508a8b07f2)) (q (w 0x2efc2574187898e 0x9be40e88030dea 0x1c0c035809311d9 0x21cc2e188cf0dc2) (w 0xbc409a40938c62 0x215c3e08127066a 0x233c3de41358276 0x4d433886310126))) (q (q (w 0x23fc10d802504de 0x61c17083d707f2 0xf8a049c48d0a86 0x2a2c10d856b05d2) (w 0x9bc22c87c0826b 0x99447f821b0912 0x12a09dc25f07ae 0x2a6c19f8349051a)) (q (w 0x15ac15982e9012a 0x272410d84c90b9e 0x4d409d801d1306 0x12e246825f0126) (w 0xb82049c3031141 0x126a025c04b0606 0x29844fd820710f2 0x2a9411c89d7029a)))) (q (q (q (w 0x86c0cc8aab0012 0x2e1426983ab075e 0x5cc246826511fe 0x834127400994a2) (w 0x4d600e89831232 0xabc127816b0da1 0x23fc0128199041a 0x4d409d83f90a86)) (q (w 0xd7c528848d0012 0x296c56e40098096 0x260c06d80df047e 0x4d6181848d003a) (w 0x1cc404a83c706d5 0x200c03b83b28277 0x202c178861a82d7 0x16ca0c3c7bf0fea))) (q (q (w 0xb743e0884f05e2 0x44406e816b030e 0x2a6c297828d0276 0xa1c4eb8bed055e) (w 0x37c10d823f096e 0x260c4e483b501b6 0x29440b9825f003a 0xdfc246847d06ce)) (q (w 0x12c1af8009026a 0x992004c0090606 0xe001831d03ce 0xab2025cb8504c9) (w 0x12e1c8804b0156 0x18ac39880950efd 0xacc14489030226 0x97c13182870a9e)))))))) (q (q (q (q (q (q (q (w 0x1cdc09d89d68227 0x44c13a80df13f6 0xed45f7801d029a 0x272425b89830436) (w 0x9bc246804b0006 0x8c3e341138096 0x233c37087bf0f7a 0x19c447f86310436)) (q (w 0x394137885704ca 0xc025811307ae 0xb0c19b40238012 0x260c06d823f01be) (w 0xc0c0118009003a 0x49c0e140098046 0x942a18489003b 0x180c0b380168047))) (q (q (w 0x1dec411824a802f 0x36e26e86cf0ffe 0xba40a182cd0afd 0x234c214810681cb) (w 0x188c16b81930a2e 0x18a428380e50682 0x133c2ea85d31182 0xf641ee8a1d03a6)) (q (w 0x1f245b9871510c2 0x137412f86cf0ffe 0x230428b89168227 0x28741c385d509fe) (w 0x1ffc3e4882f10c2 0x178434680348277 0x29400a80708287 0x1eac2a1824d00e3)))) (q (q (q (w 0x19940818578814b 0x47c09d85d3099a 0x1dc3678bf500d2 0x1da2081c4dd07be) (w 0x1c9416681851566 0x1ef41718265135a 0xf5c12f84dd0206 0xcd44eb85470922)) (q (w 0xaf40a181e88207 0x247431481af057e 0x17642e9877903a2 0x1c3444083db044e) (w 0x1fdc40281271032 0x213c3e0876f1026 0xcd44eb81030287 0x48c5e341038012))) (q (q (w 0x742a184dd01b6 0x7601284d90a86 0x40e004825f0206 0x44e26e81130275) (w 0xbfc0b5c37d0241 0x174c4568985017a 0x18a4317806f00e6 0x1d9c219870903a2)) (q (w 0x89c43b87f90f7a 0x206205ec3df07d2 0x204c3fb8805014a 0xb5a052c7c10ede) (w 0x394460841314aa 0xb1c26685d50906 0x44c09d8a1d110e 0x1b3c3ff87c917ea))))) (q (q (q (q (w 0x137452d828f04be 0xf1c0d7824481cb 0x10a427d41138d2a 0xbb42d782fb0802) (w 0x2f415f82bd0226 0x1ef43b384330e12 0xf941f482270ff2 0x394034411387be)) (q (w 0x137408986cf0ffe 0xcd44eb814304be 0x97c00e81030012 0x2184373401d8012) (w 0x1a3c01a40698d9e 0x1d9c384810906f2 0x5c36b807700de 0x1dd4235827903be))) (q (q (w 0x89c2ce88770926 0x210c132839b00d2 0x18c43018873123a 0xd642b86710cd6) (w 0x89c56b84cd1389 0x213c13280b30562 0x1fdc40281271032 0xcd44eb80350f82)) (q (w 0x150c3664069851e 0x2ce12a87ad0d26 0x74034825f0045 0xfbc1e6401d8012) (w 0x20dc3e482f1066a 0xb24284402387be 0x1ef4401885d05e2 0x137401180698ffe)))) (q (q (q (w 0x142460589d68047 0x207440c82f1066a 0x3963e087f7100a 0x9c2081c22f0689) (w 0x10b40e78671066a 0x1d6c3df87cd0f92 0xa9c07741138f86 0x50e40688370277)) (q (w 0x275c50e85d302f9 0x1d407b4187866a 0x3b6076830f0212 0x12944d5837706a5) (w 0xcd44eb8227018e 0x18bc47a88ad039e 0x204417885090c52 0x50c0c3876b100e))) (q (q (w 0x1a43fa40c78226 0x97c0728023018e 0x200c12d82588047 0x10841ef85b70f7a) (w 0x24ac26e854301b6 0x1ecc17885f480d3 0x31e36788370f92 0x1f343d0854301cd)) (q (w 0x1c422840db8f7e 0x1e0c3db8bbf0a86 0x17d401240719022 0xad415d411381e2) (w 0x8bc11580c50287 0x17d4108824d0cf6 0x44c3b587a90a86 0x36c059807105e2)))))) (q (q (q (q (q (w 0x200c178811280e3 0x31c06d80710fea 0x7401180a500d2 0x1ef200ec00904be) (w 0x72441740238aee 0xcd44eb82651746 0x1a63ff828f0032 0x45405e84871485)) (q (w 0x15b425b89d705d2 0xe4400c8067066a 0x1a626e802300d2 0x28745d18247102d) (w 0x204c3fb88051032 0x1c614787c10ede 0x275c03880690069 0x1c2201ac28f066a))) (q (q (w 0x642b682e90a62 0x8c078826707be 0x1c32034c92b09ba 0x1eac1d882e90a62) (w 0x4c3444071824e 0x1c0c22e849d0572 0x640338529096e 0x1e843ad87c304be)) (q (w 0x1f1c3df87bd070e 0x9cc3d68046814b 0x64c14d815103aa 0x188c1a082d905ae) (w 0x13e433886310b6e 0x15b4174848910ae 0x29412f80f10032 0xba4082854a808f)))) (q (q (q (w 0x1ea400c856d0e16 0xbc0388069008e 0x21840ad402f806a 0xd641b833513ae) (w 0xbc428484450c55 0x8c01a83df1006 0x121c0c1404789ba 0x2e418e819513ae)) (q (w 0xbf40df87c70cd2 0x142405a867d12f6 0x180c43989270d7a 0x199433381710c62) (w 0x73c33785f30ce2 0x39c21685e50bce 0x1d6c3e687bd0f92 0x1a6147825f0f86))) (q (q (w 0x34120813b1065 0xcd412e88b080e3 0x2940388802814b 0x142201ac069006a) (w 0x204440682f1020a 0x39402380350f7e 0xd6004801d005e 0xa6c4c6865908f5)) (q (w 0x8ec44189850776 0x3c41ef88370d6a 0xee445b847a808f 0x8ec4c2800d0536) (w 0x1d9440182f101e2 0x11c3ff880310ba 0x11e49584dd0046 0xd0a034c2b70205))))) (q (q (q (q (w 0xbfc33f81630b0e 0x1c6075897b061a 0x7ea03ac0750509 0x1a403a8071001a) (w 0x22e448e86bd016a 0x19ac333863110e6 0x10b40e786710cca 0x1f343de87c90f42)) (q (w 0x1ec2038c7c30eb6 0xbc421688cd001a 0x3c43db87a70f66 0x62c14d8b0e814b) (w 0x3c427c40b381ce 0x2d40608718816b 0x11c03880a50166 0x50a038c25f005e))) (q (q (w 0x18c4439847b00ea 0x8ac06688570ce2 0x202c25c86f1045e 0x1dac12f824d001a) (w 0x1efc178880d100e 0x1fd440887a90652 0xbc12f804700e2 0x11e01a8009003a)) (q (w 0x1c64c2823b0871 0xa8423d889f04b1 0x3440b80990536 0x207440c87ab00e2) (w 0x1dbc4098805024e 0xbc01a80470f82 0x2612f8009003a 0x11ec10d82b30341)))) (q (q (q (w 0xd7c09a402f88b2 0x1e0a01ac48d0126 0x5440aa87770986 0x1ec45d188ea808f) (w 0x265c17a82ba80e3 0x5d401382db1606 0x19340a7829f02ee 0x17542ec87911182)) (q (w 0x3f443e8077036e 0x47425484dc804f 0x2fc01388ea80eb 0x2612013c00d04be) (w 0x1fd43fb8803034e 0x7ac4a84027804e 0xcb41c885290ada 0x3c421686088127))) (q (q (w 0xca438687190e2a 0x30438480bf065a 0x24c07e8027001a 0x210c47540278032) (w 0x12a43388873014b 0x6404987cd0f7e 0x30438140b38f82 0x176c05240b38166)) (q (w 0x1c32052c25f087e 0x29406083290232 0x6404980b3004e 0x340384027865a) (w 0xcb43d087a70f52 0x28744754027804e 0xca42a1843f0bb6 0x3043848007065a))))))) (q (q (q (q (q (q (w 0x1c60138543014a 0x1ef40c4844f11d5 0x1f0c3ad87c10f7e 0x9c003854300e2) (w 0x9e1968027004a 0x1222038c15d02ad 0xdb41e9812707ae 0xca44408702814b)) (q (w 0x2ce060876100c2 0xef422880610149 0x176c013832d0166 0x942a1825f087e) (w 0xfb436f40a5865a 0x1eac3d986e70eb2 0x232c3a98061072e 0x2ec132876112aa))) (q (q (w 0x2d619680a5004e 0x174c1f4866502d5 0x26143d984f90a8a 0x232c3a987ab0872) (w 0x1e8405a82650f52 0x294013832d0f5a 0x18f416a8a8c816b 0x109434281b70c6a)) (q (w 0xef42ed80b28173 0x8d205ec25f087e 0x1b9c083838b07d2 0x175407883ff11f2) (w 0x2fc38786fb0e2a 0x304059832912aa 0x2d405280bb001a 0xdec030875304be)))) (q (q (q (w 0x9c1b6832d04ca 0x26041898afc819b 0x201c406881107d2 0xd8404e807081cb) (w 0x20dc1ff83e913fa 0x12a421481291056 0xe0c02980bf01ca 0x109c46a87950126)) (q (w 0x199408e812107ae 0x3dc2ea85d30d0a 0xe6c12f80a5019a 0x9941bd80610ea6) (w 0x24e2029c02706da 0xcbc4eb8917053e 0xcbc0c0409d817e 0x17fc04e40cd865a))) (q (q (w 0x22042ea85d91182 0x18405e8053100a 0x2d41b6826506f6 0x9c05280cd065a) (w 0x109c04987cc80a7 0x174c33281210952 0x1efc3e087031132 0x9941bd806100a6)) (q (w 0x9c05280b506da 0x1fdc2718818804f 0xde01b87bc80a7 0x16c416d81fd0555) (w 0x210c2ea85d71182 0x10cc3de858d0b16 0x83c3ca409d89d6 0x1b3c1b682650ec2))))) (q (q (q (q (w 0x275c48f84e51032 0x5b2052c027065e 0x47407886710652 0x2940e340b58dce) (w 0xcbc5f640a5804e 0x292072c32d06be 0x9b404e40eb92fa 0x13ac3de87a704b6)) (q (w 0x9c07588eb065a 0x40e001860c813b 0x8f44c5410593ae 0x27405280eb020a) (w 0x117c03f4027804e 0x108c3518205108a 0x1fe2ae84210c06 0x86c0f8821306a1))) (q (q (w 0x2960b881b2813b 0x6f2013c01b004d 0x30c0a8804103ae 0x10600a85f5089a) (w 0x3ae03c83010b7d 0x9c39d4015802a 0x255433a8214820b 0x1fa083c25b0176)) (q (w 0x117c03c851d04f6 0xb5413486790b82 0xacc0c78177013a 0x275c08386870556) (w 0x1d0c07980f5065e 0xcb424a8ac904b6 0x1a8c21085b70c2a 0xedc04781050846)))) (q (q (q (w 0x5203cc0270e66 0x27200ac03f0142 0x10842db84050566 0x1fe1af8a34807f) (w 0x106450284f30a55 0x8dc03f80b902e2 0x2c0c33b860703b6 0x5cc0bb829d06de)) (q (w 0x541998939031a 0x16dc30183b70672 0x1ccc21286850842 0x3d407980270e96) (w 0x19dc052401593ae 0xfc1b7835d04b6 0xccc49c818d02ee 0x109434284210c06))) (q (q (w 0x3d401387330e8e 0x12a4455403f93ae 0xaa410d82b306a2 0xfc07581770406) (w 0xcbc4eb81b7002a 0x1d0c5b480f301ea 0x22b419c80790e96 0x108430a8603087e)) (q (w 0x1ccc1db808f020a 0x18ca00ac0270e8a 0x100c4bc827904b6 0x58c32282d3071e) (w 0x1a1c0bb818f04f2 0x6bc0da81070556 0x2b242fa825b089a 0xedc196832f13ae)))))) (q (q (q (q (q (w 0x108c35184210c2a 0x1cec3998747092a 0x9c3a1874503fe 0x9c454403f802a) (w 0xffc213819a80f3 0x9c3a182430ada 0x23e254875080ff 0x181412982e900fe)) (q (w 0x1d143a183050582 0x10fc45680270e76 0xfc00a8079017e 0x1c6c2138a58802b) (w 0x2b142c2852b0746 0x107c34988650e9a 0x1d0c3a2873b058a 0x1e4047803f804e))) (q (q (w 0x1d0c3a2843f115a 0x1f2200ac015004e 0x1efc37087cd159e 0x1d34567875080f3) (w 0x2e9203fc7430db2 0xeac1b2408f804e 0x212c054409d8126 0xdec1f9805d00fa)) (q (w 0x5bc45440a186da 0x1c6c17480a110ca 0x22e435e82f7086a 0x19c433286670b6e) (w 0x1d4412884a91246 0x9c39d87450e86 0x9944be809d017e 0x2760478543019a)))) (q (q (q (w 0x9c4be81690e99 0x56047809d002a 0x1ce2047c229032d 0x56013832d002a) (w 0x14aa011c02301b5 0x2764738a4104a2 0x1d043a285990e99 0x9c0a98543002a)) (q (w 0x2b341a684ca8143 0x117428e852f1536 0xb1429c848d15ba 0x96c21186a30142) (w 0x1cec0a9874109d6 0x9c196832f1152 0x2b72052c543002a 0xd7c050832f0d36))) (q (q (w 0x2b22050c32d014a 0x1b82052c495004e 0x24a047c7bf011e 0xe044a340938032) (w 0x1d0c0498751152e 0x2fc3a087450e9a 0x4b2049c0270e76 0x2a618f86ff0d6e)) (q (w 0x1a041eb8a3b0db1 0x2a43a88a9701ce 0x1b2c0a584b70e36 0x10fc32a87430376) (w 0x2e540db809301fa 0x1d143a080a5017e 0x284454802d0e76 0xcb439c8015004e))))) (q (q (q (q (w 0x10042e24015804e 0x11340ff83e90092 0x17c2c2814b1626 0x10fc32a87470e36) (w 0xfc454402d8a86 0x22b4016814900fe 0xedc2a18015087e 0x54c3a2873b092a)) (q (w 0x5a401387430e9a 0x132016c0270e9a 0x52c06783d70706 0x52438d8b690b0a) (w 0x10fc32a873b0672 0x9c3a18543073a 0xfc1e486d8807f 0x10fc456874d0aca))) (q (q (w 0x1d142a1839d120a 0xfe00a802d004e 0x22a2024c43b0c21 0x1c6c0a4878f158a) (w 0xfc3a889230092 0x241420f86930d76 0x54013873b0e8a 0xb6016839d0a86)) (q (w 0x166201fc4b90091 0x1d042a1874d02a6 0xb40138745004e 0x10da024c0a5005b) (w 0xec2026c52504d6 0x17e01680150696 0xfc36188ad08b5 0xbcc018403f8e9a)))) (q (q (q (w 0x1d0c54b82dd12a6 0x8b448e86bd05ca 0x115c33586670462 0x52436c8865023a) (w 0x1d44491803f0e36 0x1d1c399873b0e9a 0x5402f825f004e 0x164c02480bf005a)) (q (w 0x9c3a2802d004e 0xb60a08a9e802b 0x1d0a018c027002a 0x9c2e6803f8d6a) (w 0x9c0188751065a 0x13ac4be87408093 0x12400a832f13ae 0x1adc4c54049804e))) (q (q (w 0x9c24680e50d7e 0x1d1400a80490062 0x7044eb4015804e 0x1260f780868063) (w 0x93a02fc1ef1091 0x7bc19b407f83de 0x24e10b89d6810f 0x247a041c08313ad)) (q (w 0x21344eb40a183de 0x2a64e789d6814b 0x2fb205cc1ef146d 0xe644eb40bf83de) (w 0x33e0f783fc819b 0x60206dc1ef1211 0x2444eb40e583de 0x2260f780888123))))))))) (q (q (q (q (q (q (q (q (w 0x275a075c8fb13ad 0x2044eb4085810a 0x1ce400d80148103 0x15aa00ac027065a) (w 0x11a428e402785d2 0x10e43e940f388de 0x41627783fa81eb 0x2e84037807306e5)) (q (w 0x1a417687510f06 0x107c31484930cae 0x1d32037c42110e6 0x1142037c06f018e) (w 0x1d445d08bbf0082 0x21cc35180f30266 0x10612d84210846 0x1f4a04ec09d0e89))) (q (q (w 0x31e3f0832501ce 0x1f4a083c4c102bd 0xae40d541138d6a 0xae410e854a822b) (w 0x107c31487510e32 0x6340a781788233 0x173c52382ed05d6 0x3cc21086150cf6)) (q (w 0x157412d84230d46 0x16dc38b8464823b 0x4a617886310c2a 0x992096c0c10e09) (w 0x2a41b841339326 0x174c3e8866504ca 0x1c1409186d309c6 0x1cf43e987dd0a86)))) (q (q (q (w 0xa3c00a80870f72 0x96c08a84788247 0x4d60d2803701e2 0x150c00a81330012) (w 0x47409988e68277 0x48c2a1813b0e76 0x4ce1478015010e 0x4cc15c813b0df1)) (q (w 0xf9c05e41338246 0x150c1478015003a 0x18c298809a817b 0xe9417488bd016e) (w 0x13344a1857b059a 0x97c24a853f04ca 0x14bc364409b8a86 0xdc1c281ed04b6))) (q (q (w 0x9940c883a50752 0x97c26780310962 0x4d209dc45d0a86 0x4d62a180e906da) (w 0x4ec0c882b908f1 0x4d455e803104ca 0x5404380bd0136 0x26e0998123051e)) (q (w 0x4741d280b711cd 0x1be426682b91286 0x16a09ac54304ca 0xdb4473811d0572) (w 0x4ee2a1828f01d2 0xe944738a630361 0xc413284b10322 0x4d409d8abd099e))))) (q (q (q (q (w 0x26c39d87430a86 0x21c12f81230266 0x1c32018c28f002a 0x543ea8127022a) (w 0x26e2a187c104b6 0xab2018c0310e8a 0x3ac45080df0a7e 0xc42468141098e)) (q (w 0x6c1478015010e 0x1ee4004873a8063 0xa643ff40eb802a 0x5409b80ea8247) (w 0x1f0401b80228267 0x10406387d48047 0x150c12f8495002a 0x4d614780310046))) (q (q (w 0x68c03180f10209 0x71447488e7044a 0x5409a81a500a6 0xc4011825f092a) (w 0x1941864053851e 0x1cec059844901ee 0x21cc31182fd02c6 0x19c415a82b70c62)) (q (w 0x1e41f681470466 0x1f343df86e1085a 0x1f0c3dc87c90f82 0x18e14780150eb6) (w 0x1043ea81130fc1 0x150c12f8495002a 0x9843a240418062 0xf5c05a4065802a)))) (q (q (q (w 0x1d8446a809b00c2 0x18c1c98065051e 0x223c01882650152 0x18e13280150152) (w 0x26e3ea88e9018d 0x14e031801b00a5 0x1f2439d84e50179 0x3d2031c0150f72)) (q (w 0xa3c00a873d0166 0x1bc12f842110e6 0xa3c21186a301e6 0x96c018854304be) (w 0x20340f9874c80df 0x1bc27287dd106e 0xc42a1801500c6 0x20340b2881080c7))) (q (q (w 0x96c21186a301e6 0xad4036406f8a86 0x20dc3a7848b00d2 0x150c12d80f30f06) (w 0x18e00d806280db 0x6bc11082b5020d 0x1164094842d0ef6 0x1b432b86af0942)) (q (w 0x26c12d812300de 0xa3c00a850b0046 0x18a42108031092a 0x108c351841f0cca) (w 0x150c12f806316b6 0x25f4011c0530036 0x23fc10d827c80a7 0x1ee4011828f04ca)))))) (q (q (q (q (q (w 0xc43e687c1002a 0x10602080638f7e 0x1f4c3e8835b0145 0x5439e87d50fc2) (w 0x2efc08a871880db 0x18c12d85430ea2 0xc4029804100da 0x4c4385406f84be)) (q (w 0x10b41c440a38e86 0x1d14098870c8153 0x1b403780a30152 0x8c018825f0082) (w 0x10600d806300a6 0x200c27580090ea1 0x10401880150fc2 0x243c35a406380a6))) (q (q (w 0x4ca036c7d50fa6 0xf12037c7bd09d6 0x1efc3de842d09d6 0xba051c25f0f82) (w 0xe22017c41f0c52 0xbc27587f710ba 0x14c031806d0146 0xc42a1825f002a)) (q (w 0x3400d80410046 0x1ee401b80088047 0x540044031802a 0x1d8400f8370806f) (w 0x150c20f86650083 0x14c25587d080a7 0x138420f86650faa 0x543ed85430fba)))) (q (q (q (w 0x14e00d80231396 0x3ac3b088630e05 0x150c21088730e76 0x18e3e080231396) (w 0x1c5400f83c90da9 0xa3c02d876113ea 0xae44e5841f0cca 0x18c0118543023a)) (q (w 0x79403d405b80a6 0x150c3b08061120a 0x16c44e825b1682 0x14e00d802300a6) (w 0xa3c02dc015010d 0xa4a029c05300db 0xa0c26d407b82a2 0x8c1478525009a))) (q (q (w 0x2fcc10c404d80a6 0x1d543818061003e 0x543dc803106da 0x13da018c73b0f92) (w 0x18bc25b88ad04fe 0x271a043c493027a 0x15b42968427096e 0xc2043c08705d2)) (q (w 0x1a4c0f4403180da 0x122c20f82b505fa 0xc2051c2270e9e 0xe9c05240318036) (w 0x29616689890af2 0x15f40c280e91765 0x2f61c8826506da 0xc9438280c109f1))))) (q (q (q (q (w 0xba434c8664818f 0x15f43918b830082 0xd6c0638265017a 0xc400a87d50fa6) (w 0xb42020c0530722 0x21cc018828f0166 0x42059c25f0842 0x124419183211122)) (q (w 0x2cc159853b05f2 0x14c12f841f0cca 0x18bc45688908023 0xc8456840bd868a) (w 0x14ec17c84910646 0x1bbc4b880bd0566 0x54052801109c2 0x4602980230722))) (q (q (w 0x31e00a8b410011 0x4ac05982b90ded 0x1c4a059c25f0062 0x67407182ef0a62) (w 0x31c00880b309c2 0x4602080230062 0x1bac17c8233004d 0x1ca40298391014a)) (q (w 0x8c40b84e10256 0x44020825f0062 0x4440b84e10012 0x460208023002a) (w 0x1c45278397015d 0x2441bd80830126 0x1634004826506da 0xe4400a80410022)))) (q (q (q (w 0x22bc06b401180a6 0x1be417486d9027e 0x1d14132857d0102 0xba4085849c804f) (w 0x1be42b684b70572 0x1d0400c80670376 0x241439e874b004e 0x117412f80150022)) (q (w 0x460298023009a 0x1d8436781390109 0x1f743a680c70e9a 0x14c01180150022) (w 0x1d02008c06d0036 0x1cf43a2874d010e 0x12a442c86d28033 0x1f4a013c7050fa6))) (q (q (w 0x9c3ea404181de 0x5401880110fc2 0x9e00d80150e7a 0x2e640d481190061) (w 0x13600880270046 0x11c3b2809916ed 0xbc420f86bb03ba 0x13407c80530e2a)) (q (w 0x445cc8031004e 0x32c3c540478046 0x1c4c3a582b90182 0x134013803109c2) (w 0x1c52023c023008e 0x1340138067843e 0x136023874d008e 0x18437a82330781))))))) (q (q (q (q (q (q (w 0xdec04082b90182 0x24132836d0e32 0x15ba036c0150ea2 0x2cac46a86e90706) (w 0x18405a83d707da 0x9941b6837b0102 0x9c00880150012 0xc4026828f0b1a)) (q (w 0x44040806480e3 0x1d0412880e080cb 0xbc40388ac900ca 0x9c008805300da) (w 0x13602680310b1a 0x20dc029c0670e99 0x1360138011009a 0x5438681270bdd))) (q (q (w 0x1d14008881d0062 0x18410c404d809a 0xdb438c875106f6 0x12ac401406584ca) (w 0x2f14145867100ca 0x9c11380230022 0x202a023c047009a 0x174c389874b0da6)) (q (w 0x11c46786a10c52 0x445cc8031044e 0x8c02680a1004e 0x20dc0298026808f) (w 0xa52023c0470022 0x205c40e8227036e 0x13402388190a16 0x440188023002a)))) (q (q (q (w 0x22008c01b004e 0x36a013c73b12fa 0x86c4c540318156 0x2aaa026c5cf008f) (w 0x33406f833f0156 0x8c147835f0062 0x12c008848d0282 0x1443b6404b8022)) (q (w 0x1ee407e897d1316 0x14600d80150022 0xa042b4801b0a55 0x80c021817502ee) (w 0xf5c10d87d5108a 0x18f425b89c9152a 0x6dc22e82cb140a 0x16dc3428051017e))) (q (q (w 0x3f421084250c06 0x1ee43eb87db0fc2 0x2e64008828f002a 0x1c62021c0230096) (w 0x18c017811d0572 0x150c021804b1732 0xbe00d80110046 0x2e64021804d0021)) (q (w 0x1c0a028c04b0046 0x14e02180510572 0x3640bd84590f09 0x98c13288ff0436) (w 0x14c02882b31536 0xbc02180110096 0x9e07e8026805f 0x10c0088015005e))))) (q (q (q (q (w 0x135c37a402f8036 0x11ec2e7859b0436 0x2812028c41f0c52 0x20cc3c182ed098a) (w 0x23fc10d84590ad6 0xad415b82650736 0x1094342805300a2 0x117402184ed1732)) (q (w 0x12c008802f017e 0x540138023051e 0x9e00d80110086 0x2cba017c97d0021) (w 0x2a2453984310152 0x8c00a802f0042 0x6c013804b0022 0x8609780250023))) (q (q (w 0x2f415984bb0a75 0x1d8400f86df0466 0x1eac3d980150f46 0x44010800d0202) (w 0x1b7c1f6839e803f 0x20400887b3002a 0x8400687ab003e 0x4bc00887390022)) (q (w 0x16200fc97d0036 0xbac07d4023802a 0x1084245874f0c06 0x16c00f4027844e) (w 0x5c3388078805f 0x89c3e1806100fa 0x7c00a87b90f92 0x644185805e8087)))) (q (q (q (w 0x12e13287610726 0x1460178005003e 0x1843ca83d701dd 0x1f4c132876106da) (w 0x1ee439e87d50fc2 0x122029c051002a 0x1d841c980430616 0x1cec3e084e504ca)) (q (w 0xbc002801f0f92 0x43c04a404380a2 0xe5405d863f05d2 0x1240a6800b009e) (w 0x1e5418580b7075e 0xdb403082650726 0x7c00a82270ec2 0x14c028802f000a))) (q (q (w 0xbc41f383cc809f 0x13c40c8837101a 0x13e021805300a2 0x1d0c3a8822701a9) (w 0x10c027874d0e8a 0x10e00f805100a6 0x15cc1ea839304c9 0xbc021831d136a)) (q (w 0x22e40ec40438036 0x18a404683e907ca 0xbc4458803901e2 0x1ab45bb880b119e) (w 0x24e2027c8171066 0xd6c0b9811f10f2 0xd7c3b08a3500c2 0x543ed87b9003e)))))) (q (q (q (q (q (w 0x1f4c1f3800080a3 0x543dc87db00a2 0x7c02180a10022 0x1f241f380d080a3) (w 0x1084301807b0f86 0x14e00f825f0142 0x924111889b004d 0x1a4c00f8011044e)) (q (w 0x2032013c25f083e 0x1ec02980270446 0x97c05084210c06 0x1740884027803e) (w 0x4841748049084e 0x1424132800b015a 0x2554367849b024e 0x3dc06e80bb072a))) (q (q (w 0x176c4568629023e 0x1840f0860110aa 0xd7c51a876102e6 0x14400f80a1000a) (w 0x18fa005c02f0086 0x15f401c82e90212 0x179c381875d00c2 0x44064876104ca)) (q (w 0x144013875b000a 0x9e005802f0086 0x3243b0807d0eb9 0x1f0401387cd011e) (w 0x10c01780050f8e 0x7c02882270016 0x1d8410780ce804f 0x1ab4078803986da)))) (q (q (q (w 0x10c00288171016 0x143a024c02f003e 0x994030857d05d2 0x1240db80538ec2) (w 0x14411380430142 0x3240058027003e 0x1dc2024c00b005e 0x201c1aa40598c4e)) (q (w 0x51401c80f1177e 0x540278059036e 0x89c002825f076e 0x1440138049003e) (w 0xbc064802f0086 0x1b3c01c40278016 0x1b3c09c4039803e 0x9c40c80390d22))) (q (q (w 0x1601780050016 0xf5c25b884b0b01 0x19042ad86b905d2 0x5cc243854700c2) (w 0xd7c51a850d0ec2 0x6dc3a88053044e 0x1d143a58355044e 0x1cec3a3873d0e9a)) (q (w 0x10c0508015000a 0x164be801b003e 0x1e8c39c803d0011 0x4400a812f0017) (w 0x54005401f800a 0x1b9a005c0050022 0x29e400a87d506b6 0x5439e87d5064a))))) (q (q (q (q (w 0x492013c005003e 0x10f4338857f0c62 0xbe13284ab099a 0x1d0c01785910e35) (w 0x1d143a083df044e 0x9c004806f0e9a 0x54002801f16b6 0x22c43a1400b8016)) (q (w 0xf7c113800b0ea2 0x243a0874d0e8a 0x2d6c00a806f004e 0x1f4a005c005003e) (w 0x143e8835b05ce 0xe653c802f802a 0x15d41b381170901 0x23d436081730e86))) (q (q (w 0x7c0db817d10aa 0x1d343a2874b07be 0x3ac01380090e82 0x2c5a0801506be) (w 0xc9401c4027800a 0x5400487d50fb6 0x7c002800b1682 0xd5400c87508013)) (q (w 0x1cf43a687450e96 0x7c004873b0e8e 0x1400a800b004e 0x1f6c035802e8013) (w 0x5439e87d10dc6 0x43ed400b800a 0x1ee439e8a790fa6 0x60028011002a)))) (q (q (q (w 0x78a004c01b0011 0x1e2200fc011002a 0x86c13280ff06b6 0x243c24688a11516) (w 0x2c0048005002a 0x2401a86e307c2 0x243c53c87d50fa2 0x2e0108015000a)) (q (w 0x5fc4e483d70081 0x543f080110f46 0x3b41ba40278012 0x18042ed88ad023e) (w 0x8c52881730412 0x1f84382802706be 0x1f5453c890f0016 0x543af87d70fa2))) (q (q (w 0x14010806f0012 0x1400a801c8017 0xf5c219802a803b 0x7430684eb1142) (w 0x2401a8a61091a 0x7600580050042 0x224011c005006d 0x54010800b003a)) (q (w 0x4bc019400b800a 0x4600f80230022 0x8c00480030001 0x1400580110206) (w 0x2a9c54f40018012 0xe22002c0090007 0x143a8874504a2 0x5439e873b0012)))))))) (q (q (q (q (q (w 0xb3c000c01b0002 0x261958000800b 0x2005c005037d 0x256400040118662) (w 0x7616f8000802b 0x2002c00515f5 0x27c000401f80ae 0x75c2f880048003)) (q (w 0x95c15a82a4800b 0x111c2ff82048043 0x1140e5800a8047 0x8640fb82a88017) (w 0x124a013c0c10572 0x89c0348647000a 0x544149875e800b 0xa8c15a83268057))) (q (q (w 0x7d443b848b00d2 0x1d843fc87d10ffe 0x1cc03084510186 0xac20f862900ee) (w 0x58a017c4210c06 0x1fd2019c67f0b0e 0xce15a803302b2 0x1ffc43b848b00d2)) (q (w 0x18a403b87f90fa2 0xac439841f0d26 0xe742a184210c06 0x18401787610236) (w 0xc41ce8543002a 0x28201bc35f002a 0xd7c00a80370062 0xa405c40378012)))) (q (q (q (w 0xef2014c0150ec2 0x26fa01cc543025a 0xe411380211046 0x82410381b905a6) (w 0xef406280c30c2a 0x150c210860302ce 0x21dc38a4021802a 0x18a401082970072)) (q (w 0x2841de80c1083e 0x861ce8543002a 0x20bc40f80d10fb5 0x108430181670042) (w 0x54050839d0a86 0xa8c10340218012 0xdc01880208073 0x1be2010c35f002a))) (q (q (w 0x18a400a803793b2 0x106004873c807b 0x1d2c274841f007a 0x1d341ce8543002a) (w 0x541af80310042 0x18a401b873c8043 0xde00a874d083e 0xda010c0210049)) (q (w 0x13940048543000e 0xb600a802d0e9a 0x123c132801d01fd 0x2a544e4803500fe) (w 0x540a084c70062 0x1c5200ec0210012 0xc60608039044e 0x150c21083bd0c06))))) (q (q (q (w 0x745ad802d000e 0xefc3824035802a 0x540038009006f 0xb400480350fa2) (w 0x46c15b8032806b 0x1d3c245869310e6 0x2420f8421005e 0x1d9c3fc8b5b0a86)) (q (w 0x2184003801500ee 0x5400e803514f2 0x12a00ec02d0012 0x8400a87610cc2) (w 0x26a00ec025003a 0x14ca010c5430012 0xc3433b89bf08be 0x5841138823101a))) (q (q (w 0x31403d8039023e 0xef430188730d46 0xce400384210846 0x2d6c24a85430042) (w 0x1472010c01d002a 0x81c14881ad14ce 0x122c25b85670046 0x180c05182270e9e)) (w 0x150c21186a30842 0x1d443a68a9d0082 0x545ad80210e66 0x21803a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16107061360),(1,16980516894),(2,29233400312968945371557322268490665994186437967904),(3,1007731),(4,193),(5,32038157726939637056946182),(6,1925234),(7,1917051),(8,183),(9,8701401337294232373236341236031513),(10,46),(11,8782555735415359860523572008312846),(12,626470203028502609021546790942),(13,33),(14,139100435669024),(15,16980090994),(16,594282250849763168141720158222),(18,12214755382),(19,6287839164531378999927886040997902),(20,15168299190),(21,1360219041746509859),(23,326702976190745921648053848907572169621519),(24,411100978555093549441164137644035766673422),(27,3894524736030238541929798391037983),(28,50180831567218675422620883022971592718),(29,309519165923762285324668370958),(31,4612217503663066972190),(35,1974321),(38,72842282168820626438422560),(42,294663884419202946561789394975),(50,9298091326446563156016),(58,12987588805060180320288),(67,626432118433662489287721345056),(69,1572897),(75,1135035762783248462),(78,76171182000685619957989406),(80,131957099716655),(81,170161456581009092627969521627895305617440),(88,139104395837554),(95,9298244509317838848047),(105,58654416626673469248371032388874264590),(114,1058459724100288559),(115,37783285790007848596013088),(123,1288047087694561294),(134,30242411650265579258620803377854152735),(143,1288047087694594062),(144,193520556802080),(177,14905419600110310195234),(190,1855545175393820704),(207,302093036956031999753815719961),(211,1292601819042373664),(230,12322906976431257542670),(261,176478126571552),(268,2398324453952106733582),(296,16912195614),(306,204),(310,927784407883046935),(315,1080969473349263407),(337,302090617443996643330334392343),(368,16175161552),(402,8855365002463449587776),(418,1441187618644951072),(428,14942074387581001416719),(431,15705333875),(462,15704481907),(478,36876591425261138560073742),(480,19647110820264355939139598),(527,227057339383918),(528,237502699847790),(529,230905630081134),(543,235303676592238),(581,36876591438790081330405408),(596,1585335794821455904),(655,36876591452328371358941234),(702,139101979770994),(711,294653607738034443126019719199),(728,3449143),(745,3383583),(749,3514655),(769,3547439),(773,35665710003085513230376985),(774,128656685785135),(792,3547457),(806,3481935),(849,3449203),(935,36876591438790081061969952),(944,1695886),(970,1058460275534569670),(1063,113256140496911),(1070,1135020362305347662),(1072,1080977167783157775),(1090,86441110935733452277014553),(1110,3514721),(1132,294649376460740778028737757198),(1169,1080992561818869790),(1173,8855364996965891448886),(1194,14094557334),(1214,1974479),(1221,1974448),(1241,111225344855148633803726895),(1260,96718234826095207838384153),(1340,927847080649941007),(1358,8389615646),(1453,131955220668463),(1499,9298240005716868702286),(1517,13614206068893428342816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2540917 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x1f843e88551006d 0x180c02380388047 0x150c00a8421077a 0x9c384402d800e) (w 0x13ac2a185d70b62 0x9c13680f6804f 0x8c00a802d09d6 0x2a011c0150012)) (q (w 0x2e103820903aa 0x8e010801d0045 0x2a7437c82b90099 0x13ac2a1801d0ea2) (w 0x9e004873d002a 0x8601187410042 0xd6414880a70a3d 0xad42b38163000a))) (q (q (w 0x18c430184bf056e 0xbc051874f0916 0x150c5ad88610842 0x1f442a887670ff2) (w 0x39c3fa400580ee 0x5417083d7109e 0x142a1801d1006 0x7403b88030012)) (q (w 0x1600a84950042 0x8040fc860b0e11 0x150c00487d1000a 0x16010801500ee) (w 0x543a0817d109d 0x1d04275841f10c2 0x743a88a9d002a 0x8c01387408047)))) (q (q (q (w 0x162a18021000a 0x30401880090e09 0x18342108603077a 0x542a18005073a) (w 0x28c0048a788043 0x21843b38803176e 0x183400e802100ee 0x141ce8543002a)) (q (w 0x541af801d017e 0xe7404e4021800a 0x8400e80050a86 0x54002835f017e) (w 0xd7c0144005803a 0x148414e800a8043 0xa44aa845d07fe 0x30c062811f0056))) (q (q (w 0x176c30186a30176 0x10fc2108423077a 0x9da005c543002a 0x1c543ca821907e6) (w 0x1f7400a836d04ca 0x5424a800b09ca 0x12003c021000e 0x1400380610ec2)) (q (w 0x1e002897d0012 0x1d34272803f0e89 0x743a88543002a 0x25f40024007800e) (w 0x160088025000e 0x12003c1cd0fa5 0xae43d340058036 0x14006400b8e12))))) (q (q (q (q (w 0x2c41928006801b 0x29e400687db000a 0x1cf444285d90c9a 0x5438287d10f46) (w 0x1f4a003c08b0faa 0x1f5400387e10952 0x1cf444285d30cca 0x5438287d10f46)) (q (w 0x8643d540078116 0x411380870e1a 0x5403b80050162 0x18bc00987f4803b) (w 0x1c243d3800b13b2 0x743fc87670fee 0x2c400280150002 0x4e003808b000a))) (q (q (w 0x3e00a800f0219 0x1c243d38097033d 0x54306800f0fee 0x89c4c58000801f) (w 0x54002800f0436 0x24ac01d87a8801f 0x1543d887b70f56 0x1dc0028001044e)) (q (w 0xa8c1e0401d802a 0x1dc2c4858f11b2 0x1ea433884a88043 0x1eb43db87ab002e) (w 0x262c10d8021002f 0x183400e801500ee 0x1d2007c00f002a 0x44ec862f115a)))) (q (q (q (w 0x1c0458005002a 0x1e9c38488030fee 0x22b442e8120803b 0x262c10d83450c5e) (w 0x3c3fb800b003a 0x4c003808b001a 0x5400180188017 0x2f6c4d94003800a)) (q (w 0x1400a89230002 0x22b42548742801f 0x262c10d83450c5e 0x340018751001e) (w 0xae43a287410116 0x2c37c80070e72 0x7c2be40038022 0x3da003c00504ca))) (q (q (w 0x1f4c3f080c1034e 0x1cf438287a30faa 0x1c2c06984a88017 0x864386870f0df6) (w 0x1d84030801500ca 0x1840088015002e 0x82c4ec400d8ec2 0x1be439c82510e8a)) (q (w 0x1840058227001a 0x3943b080010142 0x140018011002a 0x6c001897d000e) (w 0x12 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h79 h95 h97 h107 h108 h109 h115 h124 h128
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u44 := (R u108 Z2223 108)
  have u106 := (R u124 (R u108 (R u107 Z2252 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2255 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2257 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2259 107) 108) 124)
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
  have good : Claims4 f s2540917 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4111,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1148,Z2070,Z3542⟩,⟨Z336,(R u82 Z1316 82),(R (R u115 Z2644 115) u123 123),Z3800⟩,⟨(R (R Z670 u79 79) u109 109),Z1525,(R (R Z2906 u119 119) u128 128),(R Z3923 u76 76)⟩,⟨(R u115 Z953 115),(R Z1824 u44 44),(R Z3229 u128 128),Z4012⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4144,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1187,Z2299,Z3596⟩,⟨(R u1 Z417 1),Z1357,Z2724,Z3835⟩,⟨(R Z749 u31 31),Z1545,Z2938,Z3945⟩,⟨(R u82 Z1007 82),(R u34 Z1922 34),Z3317,Z4034⟩⟩,⟨⟨(R u1 Z206 1),Z1222,(R (R (R Z2377 u106 106) u109 109) u112 112),Z3654⟩,⟨Z518,(R Z1418 u60 60),Z2776,Z3877⟩,⟨Z793,(R Z1629 u31 31),(R Z3016 u106 106),(R Z3969 u79 79)⟩,⟨Z1053,Z1979,Z3385,(R Z4056 u112 112)⟩⟩,⟨⟨Z300,Z1268,(R Z2512 u51 51),Z3741⟩,⟨Z620,Z1478,(R u63 Z2808 63),Z3902⟩,⟨(R u18 Z891 18),(R u34 (R Z1729 u2 2) 34),(R u63 Z3139 63),Z3988⟩,⟨(R u82 Z1103 82),Z2020,Z3489,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4126 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1155 u31 31),(R (R (R Z2115 u97 97) u106 106) u109 109),Z3553⟩,⟨(R Z350 u79 79),(R u82 Z1328 82),Z2666,Z3808⟩,⟨Z701,Z1529,(R (R Z2910 u119 119) u128 128),(R Z3928 u76 76)⟩,⟨Z964,Z1867,(R u63 Z3237 63),Z4018⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4148,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1192,Z2330,Z3614⟩,⟨(R u65 Z437 65),(R Z1366 u31 31),Z2736,Z3847⟩,⟨Z779,Z1551,(R (R Z2960 u123 123) u125 125),(R Z3952 u112 112)⟩,⟨(R u82 Z1012 82),(R u98 Z1938 98),Z3323,(R Z4040 u109 109)⟩⟩,⟨⟨(R u1 Z213 1),Z1226,(R u63 Z2392 63),Z3680⟩,⟨(R u107 Z554 107),(R u124 Z1433 124),Z2782,Z3881⟩,⟨Z817,(R u95 Z1634 95),(R u124 Z3112 124),(R Z3974 u79 79)⟩,⟨Z1065,Z1984,Z3437,Z4061⟩⟩,⟨⟨Z308,Z1280,(R u34 (R u18 Z2551 18) 34),Z3760⟩,⟨Z630,Z1500,(R u63 Z2821 63),(R Z3908 u109 109)⟩,⟨(R u82 Z909 82),Z1753,Z3197,Z3994⟩,⟨(R u82 Z1115 82),Z2028,Z3496,Z4087⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4132 u109 109),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u95 Z1163 95),(R u108 (R u107 Z2198 107) 108),Z3574⟩,⟨Z377,Z1343,(R u124 (R u115 Z2682 115) 124),Z3823⟩,⟨Z722,Z1534,Z2920,(R Z3933 u76 76)⟩,⟨(R u18 Z974 18),Z1877,(R u63 Z3244 63),(R Z4024 u109 109)⟩⟩,⟨⟨⟨Z150,Z4159,Z150,Z150⟩,Z1201,Z2339,Z3619⟩,⟨(R u65 Z449 65),(R Z1391 u123 123),(R (R Z2750 u119 119) u125 125),Z3854⟩,⟨Z783,(R u127 (R u95 Z1592 95) 127),Z2971,Z3960⟩,⟨Z1027,(R u98 Z1948 98),Z3333,Z4045⟩⟩,⟨⟨(R u65 Z232 65),Z1230,(R Z2456 u44 44),Z3688⟩,⟨Z571,Z1453,Z2789,Z3885⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1658 u128 128),(R u63 Z3125 63),(R Z3980 u79 79)⟩,⟨Z1074,(R (R Z2008 u111 111) u119 119),Z3458,Z4067⟩⟩,⟨⟨Z315,Z1288,(R u98 (R u82 Z2577 82) 98),Z3764⟩,⟨Z634,Z1504,Z2869,Z3914⟩,⟨(R u82 (R Z916 u66 66) 82),(R u115 Z1791 115),Z3201,(R Z4000 u112 112)⟩,⟨Z1130,Z2040,Z3517,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4137 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1178 u119 119),Z2285,Z3589⟩,⟨Z403,Z1350,Z2710,Z3830⟩,⟨Z729,Z1539,Z2932,(R Z3939 u76 76)⟩,⟨(R u82 Z997 82),(R (R Z1903 u97 97) u109 109),(R u63 Z3268 63),Z4029⟩⟩,⟨⟨⟨Z194,Z4166,Z194,Z194⟩,Z1212,Z2344,Z3639⟩,⟨(R (R (R Z509 u66 66) u76 76) u106 106),Z1400,Z2755,Z3868⟩,⟨Z787,Z1606,(R u124 Z2992 124),(R Z3964 u79 79)⟩,⟨Z1039,Z1961,Z3341,Z4050⟩⟩,⟨⟨(R Z272 u2 2),Z1247,(R Z2460 u44 44),Z3733⟩,⟨(R Z590 u44 44),(R Z1471 u31 31),Z2799,(R Z3897 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1669 1) 34),(R u63 Z3135 63),Z3984⟩,⟨(R u18 Z1083 18),Z2013,Z3464,Z4072⟩⟩,⟨⟨Z322,(R u18 Z1299 18),(R u115 Z2623 115),Z3774⟩,⟨Z643,Z1512,Z2883,(R (R Z3919 u76 76) u79 79)⟩,⟨(R Z940 u51 51),(R u34 Z1803 34),(R (R Z3224 u125 125) u128 128),Z4008⟩,⟨Z1139,(R (R Z2059 u100 100) u112 112),Z3525,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4113,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1151 u31 31),Z2083,Z3543⟩,⟨Z342,(R u82 Z1319 82),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3801⟩,⟨Z671,Z1526,(R (R Z2907 u119 119) u128 128),(R Z3924 u76 76)⟩,⟨(R u115 Z961 115),Z1852,(R u63 Z3232 63),Z4015⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4145,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1189,Z2300,Z3602⟩,⟨(R u1 Z421 1),Z1361,Z2726,Z3837⟩,⟨(R Z750 u31 31),Z1546,Z2947,Z3946⟩,⟨(R u82 Z1008 82),(R u98 Z1932 98),Z3318,Z4035⟩⟩,⟨⟨(R u1 Z207 1),Z1223,(R (R (R Z2378 u106 106) u109 109) u112 112),Z3661⟩,⟨Z524,(R u124 Z1424 124),Z2778,Z3878⟩,⟨Z795,(R Z1630 u31 31),(R u63 Z3031 63),(R (R Z3971 u79 79) u109 109)⟩,⟨Z1058,Z1980,Z3399,Z4057⟩⟩,⟨⟨Z302,Z1271,(R u115 Z2525 115),Z3756⟩,⟨Z621,(R u95 Z1484 95),(R u63 Z2814 63),Z3903⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1740 98),(R u63 Z3140 63),Z3989⟩,⟨(R u82 Z1107 82),Z2021,Z3491,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4128 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u95 Z1157 95),(R u34 Z2125 34),Z3560⟩,⟨(R Z351 u79 79),(R u82 Z1332 82),(R (R Z2671 u51 51) u60 60),Z3809⟩,⟨Z718,Z1530,Z2912,(R (R Z3930 u76 76) u109 109)⟩,⟨Z970,Z1872,(R u63 Z3238 63),Z4019⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4151,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1197,Z2331,Z3615⟩,⟨(R u65 Z440 65),(R Z1367 u31 31),Z2745,Z3849⟩,⟨Z780,(R u127 (R u95 Z1583 95) 127),(R (R Z2961 u123 123) u125 125),Z3956⟩,⟨Z1021,(R u98 Z1942 98),Z3325,(R Z4041 u112 112)⟩⟩,⟨⟨(R u65 Z225 65),Z1227,(R u63 Z2396 63),Z3682⟩,⟨(R u107 Z558 107),(R u124 Z1438 124),Z2783,Z3882⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),(R u95 Z1635 95),(R u124 (R u108 Z3113 108) 124),(R Z3976 u79 79)⟩,⟨Z1069,Z1985,Z3439,Z4062⟩⟩,⟨⟨Z309,Z1282,(R u34 (R u18 Z2557 18) 34),Z3761⟩,⟨Z631,Z1501,(R u63 Z2826 63),(R Z3909 u112 112)⟩,⟨(R u82 Z910 82),(R (R Z1770 u43 43) u51 51),Z3198,(R Z3997 u109 109)⟩,⟨(R u82 Z1120 82),Z2029,Z3498,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4133 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u95 Z1166 95),(R u108 (R u107 Z2205 107) 108),Z3575⟩,⟨Z378,Z1344,(R u124 Z2691 124),Z3826⟩,⟨Z723,Z1535,Z2922,(R Z3935 u76 76)⟩,⟨(R u18 Z981 18),Z1881,(R u63 (R Z3247 u31 31) 63),(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z159,Z4161,Z159,Z159⟩,Z1202,Z2341,Z3620⟩,⟨(R u65 Z452 65),Z1394,(R Z2751 u125 125),Z3857⟩,⟨Z784,(R u127 (R u95 Z1594 95) 127),Z2972,(R Z3961 u79 79)⟩,⟨Z1032,(R u98 Z1949 98),Z3335,Z4046⟩⟩,⟨⟨(R u65 Z233 65),Z1235,(R Z2457 u44 44),Z3691⟩,⟨Z573,Z1455,Z2793,Z3886⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1663 1) 34),(R u63 Z3126 63),Z3981⟩,⟨Z1076,(R (R Z2009 u111 111) u119 119),Z3460,(R Z4069 u109 109)⟩⟩,⟨⟨Z317,(R u18 Z1290 18),(R u98 (R u82 Z2583 82) 98),Z3765⟩,⟨Z637,Z1507,Z2875,Z3915⟩,⟨Z917,(R u115 (R u107 Z1792 107) 115),Z3220,Z4002⟩,⟨Z1132,Z2041,Z3519,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4138 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1182,Z2294,Z3591⟩,⟨Z405,Z1351,Z2720,Z3831⟩,⟨Z735,Z1540,Z2933,(R Z3940 u79 79)⟩,⟨(R u82 Z998 82),Z1905,(R u63 Z3272 63),Z4030⟩⟩,⟨⟨(R u1 Z199 1),Z1215,Z2345,Z3641⟩,⟨Z512,Z1402,Z2757,Z3873⟩,⟨Z790,Z1617,(R u124 Z2995 124),(R Z3965 u79 79)⟩,⟨Z1044,Z1962,Z3351,Z4051⟩⟩,⟨⟨Z287,Z1248,(R Z2461 u44 44),Z3735⟩,⟨(R Z591 u44 44),(R Z1473 u31 31),Z2802,Z3899⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1715 34),(R u63 Z3136 63),Z3985⟩,⟨(R u18 Z1087 18),Z2014,Z3465,Z4074⟩⟩,⟨⟨Z323,(R u18 Z1303 18),(R u115 Z2630 115),Z3793⟩,⟨Z650,Z1513,Z2884,(R Z3920 u76 76)⟩,⟨(R Z941 u51 51),(R u34 Z1811 34),(R (R Z3225 u125 125) u128 128),Z4009⟩,⟨Z1141,(R (R Z2062 u100 100) u112 112),Z3536,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4124 u109 109) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1153 u31 31),(R Z2088 u43 43),Z3546⟩,⟨Z345,(R u82 Z1323 82),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3803⟩,⟨Z677,Z1527,(R Z2908 u119 119),(R Z3925 u76 76)⟩,⟨(R u115 Z962 115),Z1854,(R u63 Z3233 63),Z4016⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4146,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1190,Z2302,Z3603⟩,⟨(R u1 Z423 1),(R Z1363 u31 31),Z2732,Z3840⟩,⟨Z777,Z1547,Z2958,Z3949⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),Z3319,Z4036⟩⟩,⟨⟨(R u1 Z211 1),Z1224,(R u63 Z2385 63),Z3668⟩,⟨Z529,(R u124 Z1427 124),Z2779,Z3879⟩,⟨Z796,(R Z1631 u31 31),(R (R (R Z3042 u43 43) u51 51) u60 60),(R (R Z3972 u79 79) u112 112)⟩,⟨Z1059,Z1982,Z3417,Z4058⟩⟩,⟨⟨Z305,Z1274,(R Z2539 u97 97),Z3758⟩,⟨Z622,(R u95 Z1485 95),(R u63 Z2815 63),Z3904⟩,⟨(R u82 Z906 82),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u106 106),Z3177,Z3991⟩,⟨(R u82 Z1109 82),Z2025,Z3493,(R Z4083 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4129 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u95 Z1160 95),(R u34 Z2134 34),Z3561⟩,⟨(R Z352 u79 79),(R u82 Z1334 82),(R u124 (R u115 Z2678 115) 124),Z3813⟩,⟨Z720,Z1532,Z2914,(R (R Z3931 u76 76) u112 112)⟩,⟨(R u18 Z971 18),Z1874,(R u63 Z3241 63),Z4020⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4152,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1198,Z2332,Z3617⟩,⟨(R u65 Z441 65),(R u95 Z1368 95),(R (R Z2747 u119 119) u125 125),Z3850⟩,⟨Z781,(R u127 (R u95 Z1586 95) 127),(R (R Z2964 u123 123) u125 125),Z3957⟩,⟨Z1023,(R u98 Z1943 98),Z3327,Z4042⟩⟩,⟨⟨(R u65 Z226 65),Z1228,(R u63 Z2398 63),Z3684⟩,⟨(R (R Z559 u76 76) u79 79),(R Z1441 u76 76),Z2787,Z3883⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),(R u95 Z1637 95),(R u124 (R u108 Z3117 108) 124),(R Z3977 u79 79)⟩,⟨Z1070,Z1988,Z3445,Z4064⟩⟩,⟨⟨Z310,Z1283,(R u34 (R u18 Z2560 18) 34),Z3762⟩,⟨Z632,Z1502,Z2859,Z3911⟩,⟨(R u82 Z912 82),(R u115 (R u107 Z1789 107) 115),Z3199,(R Z3998 u109 109)⟩,⟨Z1126,Z2031,Z3500,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4134 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u95 Z1169 95),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3579⟩,⟨Z401,Z1345,Z2700,Z3827⟩,⟨Z725,Z1536,Z2926,(R Z3936 u76 76)⟩,⟨(R u18 Z983 18),(R (R Z1899 u97 97) u109 109),(R u63 Z3266 63),Z4026⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4162,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1205,Z2342,Z3632⟩,⟨Z459,Z1395,(R (R Z2752 u119 119) u125 125),Z3861⟩,⟨Z785,(R u127 (R u95 Z1597 95) 127),(R Z2989 u60 60),(R Z3962 u79 79)⟩,⟨Z1037,(R u98 Z1950 98),Z3337,Z4047⟩⟩,⟨⟨(R u65 Z239 65),Z1236,(R Z2458 u44 44),Z3697⟩,⟨(R Z587 u44 44),(R Z1469 u31 31),Z2794,(R Z3895 u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1666 1) 34),(R u63 Z3127 63),Z3982⟩,⟨(R u18 Z1077 18),(R (R Z2010 u111 111) u119 119),Z3462,(R Z4070 u112 112)⟩⟩,⟨⟨Z318,(R u18 Z1293 18),(R u98 (R u82 Z2586 82) 98),Z3767⟩,⟨Z638,Z1509,Z2880,Z3917⟩,⟨Z922,(R u34 Z1800 34),Z3221,Z4003⟩,⟨Z1133,Z2047,Z3521,(R Z4104 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4140 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1184,Z2296,Z3593⟩,⟨Z406,Z1355,Z2721,Z3832⟩,⟨(R Z747 u31 31),Z1541,Z2934,Z3943⟩,⟨(R u82 Z999 82),(R u34 Z1906 34),(R u63 Z3273 63),Z4031⟩⟩,⟨⟨(R u1 Z201 1),Z1217,Z2375,Z3644⟩,⟨Z513,Z1406,Z2762,Z3874⟩,⟨Z791,Z1620,Z2998,(R Z3966 u79 79)⟩,⟨Z1046,Z1968,Z3373,Z4053⟩⟩,⟨⟨Z288,Z1259,Z2488,Z3738⟩,⟨Z618,(R u95 Z1474 95),Z2804,Z3900⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1716 34),(R u63 Z3137 63),Z3986⟩,⟨(R u18 Z1089 18),Z2016,Z3467,Z4075⟩⟩,⟨⟨Z330,(R u18 Z1305 18),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3794⟩,⟨Z652,Z1515,Z2901,(R Z3921 u76 76)⟩,⟨(R u115 Z950 115),(R u34 Z1812 34),(R (R Z3226 u125 125) u128 128),Z4010⟩,⟨Z1142,(R (R Z2063 u100 100) u112 112),Z3538,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4125 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1154 u31 31),(R u107 Z2106 107),Z3550⟩,⟨(R Z347 u79 79),(R u82 Z1325 82),Z2647,Z3806⟩,⟨Z694,Z1528,(R (R Z2909 u119 119) u128 128),(R Z3926 u76 76)⟩,⟨(R u115 Z963 115),Z1866,(R u63 Z3234 63),Z4017⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4147,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1191,Z2329,Z3613⟩,⟨(R u1 Z424 1),(R Z1364 u31 31),Z2733,Z3841⟩,⟨Z778,Z1548,(R (R Z2959 u123 123) u125 125),(R Z3951 u109 109)⟩,⟨(R u82 Z1010 82),(R u98 Z1937 98),Z3321,Z4038⟩⟩,⟨⟨(R u1 Z212 1),Z1225,(R u63 Z2390 63),Z3670⟩,⟨(R Z536 u43 43),(R u124 Z1429 124),Z2781,Z3880⟩,⟨Z797,(R u95 Z1633 95),(R u124 (R u108 Z3111 108) 124),(R Z3973 u79 79)⟩,⟨Z1064,Z1983,Z3427,Z4060⟩⟩,⟨⟨Z307,Z1277,Z2541,Z3759⟩,⟨Z628,(R Z1498 u125 125),(R u63 Z2820 63),Z3906⟩,⟨(R u82 Z907 82),Z1746,Z3195,Z3993⟩,⟨(R u82 Z1113 82),Z2026,Z3495,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4130 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1161,(R u34 Z2135 34),Z3572⟩,⟨Z353,Z1341,(R u115 Z2680 115),Z3817⟩,⟨Z721,Z1533,Z2915,(R Z3932 u76 76)⟩,⟨(R u18 Z972 18),Z1875,(R u63 Z3242 63),Z4022⟩⟩,⟨⟨⟨Z146,Z4158,Z146,Z146⟩,Z1200,Z2333,Z3618⟩,⟨(R u65 Z446 65),(R u95 Z1372 95),(R (R Z2748 u119 119) u125 125),Z3852⟩,⟨Z782,(R u127 (R u95 Z1588 95) 127),Z2965,Z3958⟩,⟨Z1025,(R u98 Z1944 98),Z3328,Z4043⟩⟩,⟨⟨(R u65 Z231 65),Z1229,(R u63 Z2402 63),Z3686⟩,⟨Z568,Z1447,Z2788,Z3884⟩,⟨(R u18 (R u1 Z833 1) 18),(R u95 Z1640 95),(R (R u124 (R Z3119 u123 123) 124) u128 128),(R Z3978 u79 79)⟩,⟨Z1072,(R (R Z2005 u111 111) u119 119),Z3446,Z4065⟩⟩,⟨⟨Z314,Z1286,(R u34 (R u18 Z2561 18) 34),Z3763⟩,⟨Z633,Z1503,Z2863,Z3913⟩,⟨(R u82 Z914 82),(R u107 Z1790 107),Z3200,(R Z3999 u112 112)⟩,⟨Z1129,Z2034,Z3505,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4136 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u95 Z1172 95),Z2284,Z3582⟩,⟨Z402,Z1349,Z2709,Z3829⟩,⟨Z726,Z1538,Z2928,(R Z3937 u76 76)⟩,⟨(R u18 Z985 18),(R (R Z1900 u97 97) u109 109),(R u63 Z3267 63),Z4027⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),Z4164,(R (R (R Z191 u66 66) u76 76) u100 100),(R (R (R Z191 u66 66) u76 76) u100 100)⟩,Z1208,Z2343,Z3635⟩,⟨(R Z484 u2 2),Z1399,Z2753,Z3866⟩,⟨Z786,(R u95 (R Z1600 u79 79) 95),(R Z2991 u60 60),(R Z3963 u79 79)⟩,⟨Z1038,Z1958,Z3339,Z4049⟩⟩,⟨⟨Z244,Z1239,Z2459,Z3703⟩,⟨(R Z588 u44 44),(R Z1470 u31 31),Z2795,Z3896⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1668 1) 34),(R u63 Z3128 63),Z3983⟩,⟨(R u18 Z1081 18),Z2011,Z3463,Z4071⟩⟩,⟨⟨Z320,(R u18 Z1297 18),(R u98 (R u82 Z2587 82) 98),Z3773⟩,⟨Z639,Z1510,Z2881,(R Z3918 u76 76)⟩,⟨Z934,(R u34 Z1802 34),Z3223,Z4007⟩,⟨Z1136,Z2053,Z3524,(R Z4105 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4143,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1186,Z2297,Z3595⟩,⟨(R u1 Z411 1),Z1356,Z2722,Z3833⟩,⟨(R Z748 u31 31),Z1542,Z2935,Z3944⟩,⟨(R u82 Z1000 82),(R u34 Z1916 34),(R u63 Z3274 63),Z4033⟩⟩,⟨⟨(R u1 Z205 1),Z1218,(R (R (R Z2376 u106 106) u109 109) u112 112),Z3651⟩,⟨Z517,Z1411,Z2768,Z3875⟩,⟨Z792,(R Z1628 u31 31),(R u124 Z3004 124),(R Z3967 u79 79)⟩,⟨Z1048,Z1974,Z3384,(R Z4055 u109 109)⟩⟩,⟨⟨(R Z296 u66 66),Z1265,(R Z2511 u51 51),Z3739⟩,⟨Z619,(R u95 Z1475 95),Z2805,Z3901⟩,⟨(R u18 Z890 18),(R u34 Z1720 34),(R u63 Z3138 63),Z3987⟩,⟨(R u18 Z1094 18),Z2019,Z3488,Z4076⟩⟩,⟨⟨Z333,(R u18 Z1306 18),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3799⟩,⟨(R (R Z666 u79 79) u109 109),Z1516,Z2904,(R Z3922 u76 76)⟩,⟨(R u115 Z952 115),(R u34 Z1815 34),(R (R Z3227 u125 125) u128 128),Z4011⟩,⟨Z1145,Z2064,Z3540,Z4110⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
