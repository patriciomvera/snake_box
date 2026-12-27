import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2568399 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 95667175669776) (lf 155655) (lf 155655)) (lf 1318945) (lf 1581121) (lf 1908841)) (node (node (lf 112711552966797) (lf 131951999451166) (lf 112711552966797) (lf 112711552966797)) (lf 3288670247) (lf 50033081294923) (lf 134706483716275)) (node (node (lf 7748434236364146507923) (lf 126456320278586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 792729753094504590) (lf 132505178579089) (lf 3383707)) (node (node (lf 32437673631771) (lf 16242221170) (lf 32437673631771) (lf 32437673631771)) (lf 11437233557518980268054) (lf 136903762043093) (lf 3211591))) (node (node (node (lf 4765048839) (lf 10200834072) (lf 4765048839) (lf 4765048839)) (lf 35736342700049) (lf 696393) (lf 9150666052578913616040)) (node (node (lf 113809185431687) (lf 14631067738) (lf 113809185431687) (lf 113809185431687)) (lf 15637749897) (lf 981897982156300426) (lf 991347)) (node (node (lf 1237015) (lf 13825065027) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 133605361377491) (lf 3408159)) (node (lf 102814874558611) (lf 106115288604825) (lf 121510733439179) (lf 3359067))) (node (node (node (lf 92919001391241) (lf 133051108442136) (lf 92919001391241) (lf 92919001391241)) (lf 811043) (lf 113812943986823) (lf 13429734148748914294828)) (node (node (lf 82209907429036952849072140) (lf 113261375242286) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8633859947400709554314) (lf 15906513101) (lf 66527500640313)) (node (node (lf 118208171532423) (lf 131955220676686) (lf 118208171532423) (lf 118208171532423)) (lf 63225878454323) (lf 14832836821) (lf 3408175)) (node (lf 33537051025429) (lf 12550824091) (lf 121510733389981) (lf 3178857))) (node (node (node (lf 10403045515) (lf 133051376877596) (lf 10403045515) (lf 10403045515)) (lf 1482925) (lf 7047159881) (lf 1657386792259289136)) (node (node (lf 5570207763) (lf 786486) (lf 5570207763) (lf 5570207763)) (lf 15906349229) (lf 1712209) (lf 16376496316)) (node (node (lf 101715631349911) (lf 131956025983066) (lf 101715631349911) (lf 101715631349911)) (lf 12416622771) (lf 118211661586583) (lf 3277117)) (node (lf 8117414157133615939724) (lf 12685107357) (lf 827491) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 9664225296) (lf 1138823) (lf 1138823)) (lf 53328528793629) (lf 1441187618644951072) (lf 136905372803303)) (node (node (lf 25840603766799) (lf 11678277678) (lf 25840603766799) (lf 25840603766799)) (lf 3288670217) (lf 99740291233316286277107722) (lf 134156727894194)) (node (node (lf 29139004497941) (lf 136351925076026) (lf 29139004497941) (lf 29139004497941)) (lf 35737416622121) (lf 1080978823360118928) (lf 3522833)) (node (node (lf 32437539397643) (lf 131956831289446) (lf 32437539397643) (lf 32437539397643)) (lf 35737953558553) (lf 136903762043033) (lf 3162443))) (node (node (node (lf 13355786375) (lf 102264782405656) (lf 13355786375) (lf 13355786375)) (lf 88521357631641) (lf 1876169) (lf 1630362445917470762)) (node (node (lf 113810124955787) (lf 15436374118) (lf 113810124955787) (lf 113810124955787)) (lf 58827831894059) (lf 5436448843) (lf 942183)) (node (node (lf 47830836387863) (lf 15435874371) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849681) (lf 981902380739747986) (lf 3522847)) (node (lf 120409073885339) (lf 864792845361676440) (lf 120960977617050) (lf 3539291))) (node (node (node (lf 900812294652502150) (lf 95667980976156) (lf 900812294652502150) (lf 900812294652502150)) (lf 1859747) (lf 118211393151111) (lf 15906726093)) (node (node (lf 97316511015049) (lf 15369355310) (lf 97316511015049) (lf 97316511015049)) (lf 4094042157) (lf 15906480269) (lf 136905641107641)) (node (node (lf 1253401) (lf 14362083414) (lf 1253401) (lf 1253401)) (lf 133603213615283) (lf 14832803989) (lf 3162419)) (node (lf 121506840682651) (lf 35738222026797) (lf 995415378645057692) (lf 3359083))) (node (node (node (lf 13624369291) (lf 10603642910) (lf 13624369291) (lf 13624369291)) (lf 1368103) (lf 14027399367) (lf 132506789224625)) (node (node (lf 3422773267) (lf 15704342582) (lf 3422773267) (lf 3422773267)) (lf 26941189349391) (lf 62128917192783) (lf 134156258083004)) (node (node (lf 101715094446217) (lf 1876064) (lf 101715094446217) (lf 101715094446217)) (lf 12685090997) (lf 972895731106496662) (lf 3408193)) (node (lf 17044242358287) (lf 12953559213) (lf 1908965) (lf 3252619)))) (node (node (node (node (lf 1335435) (lf 15369109520) (lf 1335435) (lf 1335435)) (lf 35736342749201) (lf 12953460897) (lf 136904835915945)) (node (node (lf 43432789794827) (lf 12483584058) (lf 43432789794827) (lf 43432789794827)) (lf 12416524455) (lf 129207314784459) (lf 16712114419)) (node (node (lf 117108257235091) (lf 119859653066816) (lf 117108257235091) (lf 117108257235091)) (lf 62125695688721) (lf 63228026200147) (lf 3424537)) (node (node (lf 32437673615371) (lf 133056611369066) (lf 32437673615371) (lf 32437673615371)) (lf 66524816023605) (lf 977398781112287384) (lf 3490127))) (node (node (node (lf 11208417415) (lf 117657945423896) (lf 11208417415) (lf 11208417415)) (lf 106113677893785) (lf 125358554317000) (lf 130307900334251)) (node (node (lf 113811198828687) (lf 16241279011) (lf 113811198828687) (lf 113811198828687)) (lf 129204361732267) (lf 5436448781) (lf 843831)) (node (node (lf 47832447049751) (lf 16643981379) (lf 47832447049751) (lf 47832447049751)) (lf 106114751733905) (lf 5973385299) (lf 3260709)) (node (lf 120409073868947) (lf 1414163272303001626) (lf 53332555817045) (lf 3408225))) (node (node (node (lf 2885804043) (lf 113260167282716) (lf 2885804043) (lf 2885804043)) (lf 434217) (lf 1035941177416278150) (lf 16175177901)) (node (node (lf 7674566190327676371080) (lf 133052584837166) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7315234829) (lf 1504246261309063182) (lf 1121530463204868280)) (node (node (lf 48932092846101) (lf 128657222615126) (lf 48932092846101) (lf 48932092846101)) (lf 1089973376486105250) (lf 5973401683) (lf 3424567)) (node (lf 103914386186381) (lf 11658617006051033448476) (lf 1585320401323032608) (lf 3539307))) (node (node (node (lf 86321394720907) (lf 113260301500446) (lf 86321394720907) (lf 86321394720907)) (lf 88859811120682653817520134) (lf 14564335817) (lf 132506990543024)) (node (node (lf 12013707411) (lf 105565599039546) (lf 12013707411) (lf 12013707411)) (lf 1360112928808026126) (lf 62128917192777) (lf 3260675)) (node (node (lf 6789122479188201341064) (lf 16241279072) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16443220149) (lf 66526963769431) (lf 3522881)) (node (lf 1288047087694561294) (lf 7084401006900703232156) (lf 128108608643271) (lf 3187075)))) (node (node (node (node (lf 1006706695) (lf 133050571571216) (lf 1006706695) (lf 1006706695)) (lf 53328528777241) (lf 614467) (lf 136904835670185)) (node (node (lf 87420906365067) (lf 13825761358) (lf 87420906365067) (lf 87420906365067)) (lf 11879653513) (lf 120410416439435) (lf 16443662517)) (node (node (lf 117108525703317) (lf 128655746220096) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446929) (lf 120410953392339) (lf 3391773)) (node (node (lf 50031738707979) (lf 136355683172466) (lf 50031738707979) (lf 50031738707979)) (lf 94300641405253634983526424) (lf 1558296054712647754) (lf 3277139))) (node (node (node (lf 9740205152083120300038) (lf 15369175064) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 864779649745649808) (lf 56630151012359) (lf 1062978719843958954)) (node (node (lf 7600842271574581174406) (lf 11677384750) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 129204361715851) (lf 14832738507) (lf 8121131097)) (node (node (lf 87421443301511) (lf 13825253454) (lf 87421443301511) (lf 87421443301511)) (lf 7084346957107568115856) (lf 14564368595) (lf 3211559)) (node (lf 8043618172539944263818) (lf 12685107371) (lf 12839352759550854397980) (lf 3514795))) (node (node (node (lf 9597722763) (lf 15369207836) (lf 9597722763) (lf 9597722763)) (lf 1482915) (lf 5973286983) (lf 1974385)) (node (node (lf 7674638256168252833928) (lf 548918) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685025453) (lf 936862535504150670) (lf 16443613373)) (node (node (lf 88520954929301) (lf 14630518874) (lf 88520954929301) (lf 88520954929301)) (lf 4094107701) (lf 5839052823) (lf 3391803)) (node (lf 121508719730837) (lf 103916399665309) (lf 133606435250403) (lf 3342701))) (node (node (node (lf 112710479093899) (lf 10604027934) (lf 112710479093899) (lf 112710479093899)) (lf 783718705347707014) (lf 14564270217) (lf 7718330451)) (node (node (lf 14161207443) (lf 119859250413626) (lf 14161207443) (lf 14161207443)) (lf 97318524477583) (lf 114912858316945) (lf 3449251)) (node (node (lf 7969822190145161560200) (lf 15705350250) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825655831) (lf 66526963769417) (lf 3227973)) (node (lf 10671579287) (lf 1532079) (lf 127558852821158) (lf 83572547584016))))) (node (node (node (node (node (lf 286727) (lf 9664118800) (lf 286727) (lf 286727)) (lf 18144022470681) (lf 1441187618913452080) (lf 66528037642343)) (node (node (lf 918828891648401546) (lf 133051511095326) (lf 918828891648401546) (lf 918828891648401546)) (lf 3825541159) (lf 58829979639883) (lf 134706483585203)) (node (node (lf 1220629) (lf 128655343566906) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 132505178546321) (lf 3326217)) (node (node (lf 50029859676187) (lf 16643981413) (lf 50029859676187) (lf 50029859676187)) (lf 1515577) (lf 119311441764505) (lf 3293511))) (node (node (node (lf 9597689991) (lf 10939990040) (lf 9597689991) (lf 9597689991)) (lf 53328528744465) (lf 11953940565911115726914) (lf 1925227)) (node (node (lf 96217938927759) (lf 786467) (lf 96217938927759) (lf 96217938927759)) (lf 1400875) (lf 1053955576194228362) (lf 991335)) (node (node (lf 17044108140563) (lf 14362001475) (lf 17044108140563) (lf 17044108140563)) (lf 97318524493969) (lf 120410953375891) (lf 3440927)) (node (lf 120407060603027) (lf 136902151184553) (lf 121510733439131) (lf 3391835))) (node (node (node (lf 110511187435657) (lf 136349643374616) (lf 110511187435657) (lf 110511187435657)) (lf 1368227) (lf 127008023060679) (lf 16175177963)) (node (node (lf 82209907429036952849072136) (lf 117659421818926) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1417261) (lf 14027432077) (lf 13872496542763149099064)) (node (node (lf 711652314142883974) (lf 133054732320846) (lf 711652314142883974) (lf 711652314142883974)) (lf 63225878470707) (lf 16443449557) (lf 3457327)) (node (lf 51131384569877) (lf 846779546229620890) (lf 14832853149) (lf 3211625))) (node (node (node (lf 11476787339) (lf 136349911810076) (lf 11476787339) (lf 11476787339)) (lf 1876141) (lf 5973286921) (lf 132507057856721)) (node (node (lf 1812127763) (lf 827446) (lf 1812127763) (lf 1812127763)) (lf 15906218125) (lf 53331750412365) (lf 16376365244)) (node (node (lf 101715094462601) (lf 133055537627226) (lf 101715094462601) (lf 101715094462601)) (lf 12685058227) (lf 118761685926086) (lf 3326269)) (node (lf 8117414155484147122316) (lf 106115557138589) (lf 860261) (lf 3506545)))) (node (node (node (node (lf 1204359) (lf 113259361976336) (lf 1204359) (lf 1204359)) (lf 18144022437905) (lf 12953559225) (lf 132506789404873)) (node (node (lf 43432789811215) (lf 442403) (lf 43432789811215) (lf 43432789811215)) (lf 7046897705) (lf 120410416455883) (lf 134156727763122)) (node (node (lf 46731190542357) (lf 12885450816) (lf 46731190542357) (lf 46731190542357)) (lf 62125695688745) (lf 1080978823360086160) (lf 3424531)) (node (node (lf 50031738724379) (lf 133056342933606) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023607) (lf 136903762026649) (lf 3359055))) (node (node (node (lf 10134610055) (lf 105563317338136) (lf 10134610055) (lf 10134610055)) (lf 88521357631633) (lf 1745101) (lf 1630362445917274154)) (node (node (lf 113811198697611) (lf 15704809578) (lf 113811198697611) (lf 113811198697611)) (lf 58827026554891) (lf 6241755211) (lf 942167)) (node (node (lf 47832447000599) (lf 15704342595) (lf 47832447000599) (lf 47832447000599)) (lf 106114751766673) (lf 1089988771796639890) (lf 3178789)) (node (lf 120407194820755) (lf 1116998273120764072) (lf 120960977551514) (lf 3244381))) (node (node (node (lf 1138699) (lf 10469425180) (lf 1138699) (lf 1138699)) (lf 368675) (lf 127007486173319) (lf 15906726061)) (node (node (lf 97316510998665) (lf 126455514972206) (lf 97316510998665) (lf 97316510998665)) (lf 3288702989) (lf 8707854109071898132620) (lf 136905574121688)) (node (node (lf 31337759301653) (lf 14362124374) (lf 31337759301653) (lf 31337759301653)) (lf 133602810945683) (lf 16443416725) (lf 3309875)) (node (lf 86322065875085) (lf 35738222026781) (lf 1585320401323098192) (lf 3391851))) (node (node (node (lf 13624500363) (lf 102265185058846) (lf 13624500363) (lf 13624500363)) (lf 30239724216359) (lf 14564270279) (lf 132506990739664)) (node (node (lf 5570256915) (lf 16107044918) (lf 5570256915) (lf 5570256915)) (lf 1360113478899417126) (lf 53331750412305) (lf 3162371)) (node (node (lf 119307280490633) (lf 15435874400) (lf 119307280490633) (lf 119307280490633)) (lf 12416622741) (lf 118761685827734) (lf 3440961)) (node (lf 10551681742394114621454) (lf 12953559197) (lf 1941733) (lf 3342711)))) (node (node (node (node (lf 1335443) (lf 126453501706256) (lf 1335443) (lf 1335443)) (lf 53328528793617) (lf 106115557171377) (lf 136905372803273)) (node (node (lf 25840603750407) (lf 12886237248) (lf 25840603750407) (lf 25840603750407)) (lf 11342766217) (lf 120410282221707) (lf 136905641320661)) (node (node (lf 99516339626131) (lf 12885688384) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446957) (lf 63228026216531) (lf 3490073)) (node (node (lf 50029859659787) (lf 136355146301546) (lf 50029859659787) (lf 50029859659787)) (lf 35737953443865) (lf 1117012018828214424) (lf 3539279))) (node (node (node (lf 13355901063) (lf 119856968712216) (lf 13355901063) (lf 13355901063)) (lf 106113677893777) (lf 1630279) (lf 129758144512202)) (node (node (lf 6420178585566483398790) (lf 16241680498) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 102815948431499) (lf 7315628109) (lf 712759)) (node (node (lf 84023517546404981246148614) (lf 117661569302606) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 132504104607913) (lf 6241853525) (lf 3309861)) (node (lf 120409073868939) (lf 1414163272302936090) (lf 53332555817037) (lf 3440993))) (node (node (node (lf 5033287691) (lf 117658213859356) (lf 5033287691) (lf 5033287691)) (lf 10773348927599370633250) (lf 1035945575462789254) (lf 132507057627309)) (node (node (lf 7674638247921714299016) (lf 136351119769646) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879686315) (lf 1504246261309030414) (lf 136904768684216)) (node (node (lf 84626873552489231146975240) (lf 131955757547606) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1482805) (lf 5973401671) (lf 3522871)) (node (lf 121506572230797) (lf 11658630518499183001628) (lf 1585320401054597152) (lf 3178861))) (node (node (node (lf 95117487743115) (lf 117658348077086) (lf 95117487743115) (lf 95117487743115)) (lf 127005338443943) (lf 15638077641) (lf 132506722107568)) (node (node (lf 14161191059) (lf 12482797626) (lf 14161191059) (lf 14161191059)) (lf 11879702699) (lf 62128917192721) (lf 3293443)) (node (node (lf 7969714099905612644488) (lf 16643981408) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9002857885867424759956) (lf 53332287348761) (lf 3547567)) (node (lf 1288046537603203086) (lf 1581243) (lf 128108608643239) (lf 3219847)))) (node (node (node (node (lf 2617368583) (lf 136349106503696) (lf 2617368583) (lf 2617368583)) (lf 35736342732817) (lf 680003) (lf 9150666052579048063144)) (node (node (lf 96216999387275) (lf 14362001443) (lf 96216999387275) (lf 96216999387275)) (lf 15637815465) (lf 129206509461643) (lf 16712114389)) (node (node (lf 117110136348821) (lf 131954281152576) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783085) (lf 133605092925651) (lf 3490077)) (node (lf 87421711769747) (lf 106115288703129) (lf 1558296054712647706) (lf 3342675))) (node (node (node (lf 84122371432583) (lf 126454038577176) (lf 84122371432583) (lf 84122371432583)) (lf 319523) (lf 98531217821732469624815622) (lf 129207784521898)) (node (node (lf 7600842271574514024582) (lf 102266258800686) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 129205167022219) (lf 15906480331) (lf 8121032793)) (node (node (lf 118208171548823) (lf 15369617486) (lf 118208171548823) (lf 118208171548823)) (lf 8855301943827497320616) (lf 14832804051) (lf 3309863)) (node (lf 8043618171440365453450) (lf 12685107355) (lf 14832853205) (lf 3539297))) (node (node (node (lf 10403029131) (lf 126454307012636) (lf 10403029131) (lf 10403029131)) (lf 1417385) (lf 7047028807) (lf 1657386792527921232)) (node (node (lf 1204243) (lf 13825065014) (lf 1204243) (lf 1204243)) (lf 11879686285) (lf 114363102478478) (lf 16443482301)) (node (node (lf 84122774184073) (lf 14630559834) (lf 84122774184073) (lf 84122774184073)) (lf 3825639445) (lf 119311441748167) (lf 3473723)) (node (lf 6936696433977169445004) (lf 12685107381) (lf 1053968771944571042) (lf 3285391))) (node (node (node (lf 95118293082253) (lf 15369224222) (lf 95118293082253) (lf 95118293082253)) (lf 1035920284480454790) (lf 15638012041) (lf 7718330419)) (node (node (lf 12013756563) (lf 12483035194) (lf 12013756563) (lf 12013756563)) (lf 11879702671) (lf 132505178595529) (lf 3482023)) (node (node (lf 1269787) (lf 16107044965) (lf 1269787) (lf 1269787)) (lf 3691405351) (lf 53332287234073) (lf 3293509)) (node (lf 10671579279) (lf 1532063) (lf 1044962122311188646) (lf 85771570872336))))) (node (node (node (node (node (lf 548871) (lf 102264245534736) (lf 548871) (lf 548871)) (lf 18144022470673) (lf 1441187618913452064) (lf 62129454243913)) (node (node (lf 918828892453707914) (lf 136350046027806) (lf 918828892453707914) (lf 918828892453707914)) (lf 7046766631) (lf 50033081278475) (lf 133605898215603)) (node (node (lf 15944596496403) (lf 131953878499386) (lf 15944596496403) (lf 15944596496403)) (lf 35737416622125) (lf 1080978823360118984) (lf 3457297)) (node (node (lf 32437539397651) (lf 16644874360) (lf 32437539397651) (lf 32437539397651)) (lf 35737953558581) (lf 136903762043081) (lf 3342663))) (node (node (node (lf 10134560903) (lf 95667712540696) (lf 10134560903) (lf 10134560903)) (lf 53330676293657) (lf 1679561) (lf 59930564976683)) (node (node (lf 113810124972175) (lf 1335392) (lf 113810124972175) (lf 113810124972175)) (lf 32438747504683) (lf 1053962173263995018) (lf 991319)) (node (node (lf 17044108140551) (lf 14630469699) (lf 17044108140551) (lf 17044108140551)) (lf 132503030849705) (lf 133605092909203) (lf 3473695)) (node (lf 102814874558603) (lf 136902151184537) (lf 121510733373595) (lf 3473755))) (node (node (node (lf 110512261243017) (lf 86871887822876) (lf 110512261243017) (lf 110512261243017)) (lf 1400995) (lf 118210990497927) (lf 132507057873101)) (node (node (lf 97316511015053) (lf 119858445107246) (lf 97316511015053) (lf 97316511015053)) (lf 3288703019) (lf 15906611405) (lf 136905641238745)) (node (node (lf 963853893275631750) (lf 136353267253326) (lf 963853893275631750) (lf 963853893275631750)) (lf 63225878437907) (lf 14564368533) (lf 3506479)) (node (lf 85837127663781805736280084) (lf 1548349) (lf 14832803997) (lf 3309929))) (node (node (node (lf 13624270987) (lf 10940039198) (lf 13624270987) (lf 13624270987)) (lf 1876149) (lf 7047028745) (lf 132507057856689)) (node (node (lf 3422740499) (lf 1876022) (lf 3422740499) (lf 3422740499)) (lf 8707709976289488486540) (lf 53331750412361) (lf 15839494332)) (node (node (lf 119307280507017) (lf 136354072559706) (lf 119307280507017) (lf 119307280507017)) (lf 12148170901) (lf 972895731106496662) (lf 3350935)) (node (lf 8117414157133615890572) (lf 12953559221) (lf 893029) (lf 3539313)))) (node (node (node (node (lf 1335431) (lf 117657408552976) (lf 1335431) (lf 1335431)) (lf 35736342749209) (lf 12953559217) (lf 132506789404841)) (node (node (lf 43433863553039) (lf 1335350) (lf 43433863553039) (lf 43433863553039)) (lf 7046766601) (lf 129206509478091) (lf 133605831098546)) (node (node (lf 10182981059645284720658) (lf 113262583201856) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 35737416622097) (lf 1080978823225868432) (lf 3277077)) (node (node (lf 32437673615379) (lf 136354877866086) (lf 32437673615379) (lf 32437673615379)) (lf 66524279136281) (lf 136903761928345) (lf 3408207))) (node (node (node (lf 11208351879) (lf 10201096216) (lf 11208351879) (lf 11208351879)) (lf 88521357598865) (lf 1876173) (lf 1630361895557480490)) (node (node (lf 113810124955783) (lf 16107044899) (lf 113810124955783) (lf 113810124955783)) (lf 90068884478223274941366282) (lf 7315497035) (lf 942135)) (node (node (lf 30238650327059) (lf 16107044931) (lf 30238650327059) (lf 30238650327059)) (lf 132504104607917) (lf 1089990970819895442) (lf 3195173)) (node (lf 120407194820747) (lf 1531963) (lf 120410617757850) (lf 3318163))) (node (node (node (lf 1006739467) (lf 102265050841116) (lf 1006739467) (lf 1006739467)) (lf 434211) (lf 127008023044231) (lf 130307900154029)) (node (node (lf 114910844559497) (lf 128654538260526) (lf 114910844559497) (lf 114910844559497)) (lf 7315267629) (lf 1695823) (lf 136905574121656)) (node (node (lf 48932092846103) (lf 15369683030) (lf 48932092846103) (lf 48932092846103)) (lf 133603213598867) (lf 9003002018649834406036) (lf 3473717)) (node (lf 103914386186389) (lf 33539064504349) (lf 12986944727638820388896) (lf 3457387))) (node (node (node (lf 7453250302387237781643) (lf 105563719991326) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 30239724199943) (lf 15638012103) (lf 132506990739632)) (node (node (lf 82814444134824463330082835) (lf 16241279030) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1360113478899417102) (lf 62127843434513) (lf 3187075)) (node (node (lf 119309428007061) (lf 15704342624) (lf 119309428007061) (lf 119309428007061)) (lf 16443187381) (lf 118211594469526) (lf 3473729)) (node (lf 1288047087694594070) (lf 12685058205) (lf 2007269) (lf 3424633)))) (node (node (node (node (lf 89070240874630) (lf 128652524994576) (lf 89070240874630) (lf 89070240874630)) (lf 53330676293663) (lf 869298094524989600) (lf 136905372803241)) (node (node (lf 43432789794823) (lf 548899) (lf 43432789794823) (lf 43432789794823)) (lf 15637749927) (lf 129206375243915) (lf 136905641320629)) (node (node (lf 117108525670547) (lf 15369502784) (lf 117108525670547) (lf 117108525670547)) (lf 35737416572945) (lf 63228026183699) (lf 3522841)) (node (node (lf 50031738740763) (lf 133057014022256) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023593) (lf 1794139) (lf 3211601))) (node (node (node (lf 13356032135) (lf 10201333784) (lf 13356032135) (lf 13356032135)) (lf 106113677861009) (lf 56630151028807) (lf 129758144512170)) (node (node (lf 7600842263877932630150) (lf 16643981347) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 129205167038635) (lf 6241755149) (lf 13798705061769037660214)) (node (node (lf 87421443301523) (lf 119860592590926) (lf 87421443301523) (lf 87421443301523)) (lf 132503030800529) (lf 5973385237) (lf 3326245)) (node (lf 6862900449933387776138) (lf 1414162721943142426) (lf 53332555816989) (lf 3473761))) (node (node (node (lf 2885902347) (lf 119857237147676) (lf 2885902347) (lf 2885902347)) (lf 1384611) (lf 1646665) (lf 15906480301)) (node (node (lf 7674638256168252850316) (lf 12482723894) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12684992683) (lf 1504245711217672206) (lf 1121530463204868280)) (node (node (lf 84628054252200188107210772) (lf 133055269191766) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3825639475) (lf 5973401623) (lf 3211577)) (node (lf 121508719763613) (lf 106115557187741) (lf 1859683) (lf 3244397))) (node (node (node (lf 112709673787531) (lf 119857371365406) (lf 112709673787531) (lf 112709673787531)) (lf 127004935774343) (lf 14027399305) (lf 1085497268139327664)) (node (node (lf 10403111059) (lf 113262180548666) (lf 10403111059) (lf 10403111059)) (lf 97318524510351) (lf 101553901283135817486237712) (lf 3326211)) (node (node (lf 7969822190145161576596) (lf 15436914790) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825655859) (lf 66526426882073) (lf 3178821)) (node (lf 10805829783) (lf 1581231) (lf 128108608413863) (lf 3416479)))) (node (node (node (node (lf 4764852231) (lf 85772107743256) (lf 4764852231) (lf 4764852231)) (lf 53328528777233) (lf 811075) (lf 8855486620552901755048)) (node (node (lf 113809185431691) (lf 14362632278) (lf 113809185431691) (lf 113809185431691)) (lf 12416524425) (lf 129207314768011) (lf 16712114357)) (node (node (lf 954862087250813074) (lf 133053792796736) (lf 954862087250813074) (lf 954862087250813074)) (lf 97318524526737) (lf 118211795902611) (lf 3522845)) (node (lf 87421711769739) (lf 136902151184565) (lf 1558296054712582170) (lf 3211609))) (node (node (node (lf 92919001325703) (lf 128653061865496) (lf 92919001325703) (lf 92919001325703)) (lf 352291) (lf 118211393167559) (lf 1941613)) (node (node (lf 1187857) (lf 105564793733166) (lf 1187857) (lf 1187857)) (lf 6862972516324592599178) (lf 13758980237) (lf 8121032761)) (node (node (lf 118207768879239) (lf 126457662455886) (lf 118207768879239) (lf 118207768879239)) (lf 8855234388183685070992) (lf 16443416787) (lf 3309867)) (node (lf 8043618172539877081226) (lf 103916399648939) (lf 121510733455517) (lf 3195235))) (node (node (node (lf 11476770955) (lf 128653330300956) (lf 11476770955) (lf 11476770955)) (lf 1482921) (lf 5973352521) (lf 1657386792527921200)) (node (node (lf 1543675923) (lf 14362001462) (lf 1543675923) (lf 1543675923)) (lf 15906250925) (lf 114363102445710) (lf 15906611389)) (node (node (lf 101715094462613) (lf 15369715802) (lf 101715094462613) (lf 101715094462613)) (lf 4094074901) (lf 119311441748119) (lf 3506491)) (node (lf 8117288054694580748428) (lf 103916399599773) (lf 1089997568963535010) (lf 3375473))) (node (node (node (lf 112710479126669) (lf 126454441230366) (lf 112710479126669) (lf 112710479126669)) (lf 1035923583015338118) (lf 8560262142083443769480) (lf 7718199347)) (node (node (lf 14161240211) (lf 12483076154) (lf 14161240211) (lf 14161240211)) (lf 11745452175) (lf 114912858284177) (lf 3514795)) (node (node (lf 17044376608787) (lf 16108003440) (lf 17044376608787) (lf 17044376608787)) (lf 3691405335) (lf 66526963769369) (lf 3342661)) (node (lf 10671546511) (lf 1433759) (lf 127558852591782) (lf 86871082516496))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 105562780467216) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35736342749213) (lf 1441187618913386528) (lf 108807751456828358694338600)) (node (node (lf 1171471) (lf 11677319203) (lf 1171471) (lf 1171471)) (lf 3825606697) (lf 58829979607051) (lf 134156727894226)) (node (node (lf 29138736029715) (lf 133053390143546) (lf 29138736029715) (lf 29138736029715)) (lf 62125695688749) (lf 941365585509941392) (lf 3490065)) (node (node (lf 50029725442067) (lf 128658296356966) (lf 50029725442067) (lf 50029725442067)) (lf 35737953558569) (lf 119311441666201) (lf 3375433))) (node (node (node (lf 11208302727) (lf 10200989720) (lf 11208302727) (lf 11208302727)) (lf 53330676293649) (lf 1745097) (lf 1630362445917470794)) (node (node (lf 113811198713999) (lf 1876131) (lf 113811198713999) (lf 113811198713999)) (lf 58827026571307) (lf 1679437) (lf 991287)) (node (node (lf 30238650343447) (lf 786499) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607919) (lf 133605361344659) (lf 3490079)) (node (lf 120407060603019) (lf 136901614182553) (lf 120960977617098) (lf 3490139))) (node (node (node (lf 900812294115631238) (lf 10940022812) (lf 900812294115631238) (lf 900812294115631238)) (lf 1466531) (lf 127008023109831) (lf 132507057873069)) (node (node (lf 114908697059469) (lf 11677728814) (lf 114908697059469) (lf 114908697059469)) (lf 4094009387) (lf 14832738445) (lf 136905641238713)) (node (node (lf 963857191810515078) (lf 119861129461846) (lf 963857191810515078) (lf 963857191810515078)) (lf 92487031301390908245950482) (lf 16443482325) (lf 3522863)) (node (lf 85837127663781805736280076) (lf 35738222026805) (lf 14832738461) (lf 3342697))) (node (node (node (lf 11476885643) (lf 95668115193886) (lf 11476885643) (lf 11476885643)) (lf 1026919682631073954) (lf 99135754527527676485877768) (lf 132507057660081)) (node (node (lf 5570224147) (lf 15435874358) (lf 5570224147) (lf 5570224147)) (lf 1433647) (lf 62127843434569) (lf 134156258083004)) (node (node (lf 119309428007063) (lf 827488) (lf 119309428007063) (lf 119309428007063)) (lf 16443154611) (lf 118761685926038) (lf 3375425)) (node (lf 1302559) (lf 106115557073053) (lf 1876195) (lf 3162487)))) (node (node (node (node (lf 1204363) (lf 9664462864) (lf 1204363) (lf 1204363)) (lf 53328528793625) (lf 12953526449) (lf 136904835915977)) (node (node (lf 25840603750411) (lf 12482723875) (lf 25840603750411) (lf 25840603750411)) (lf 11879653543) (lf 113813212455051) (lf 2007157)) (node (node (lf 86321931657363) (lf 117660629778496) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446959) (lf 1728595) (lf 3211543)) (node (node (lf 50029859659795) (lf 131957099724906) (lf 50029859659795) (lf 50029859659795)) (lf 35737953542169) (lf 1117012018962530504) (lf 3457359))) (node (node (node (lf 13355835527) (lf 113259898847256) (lf 13355835527) (lf 13355835527)) (lf 88521223381137) (lf 1876181) (lf 130307900334283)) (node (node (lf 113811198697607) (lf 16107462768) (lf 113811198697607) (lf 113811198697607)) (lf 96218878664843) (lf 6241787981) (lf 843863)) (node (node (lf 30238650327047) (lf 16241279043) (lf 30238650327047) (lf 30238650327047)) (lf 132503030833297) (lf 1089990970954113170) (lf 3227941)) (node (lf 120409073901723) (lf 1414163272303001642) (lf 1810525) (lf 3375457))) (node (node (node (lf 1812062219) (lf 105563585773596) (lf 1812062219) (lf 1812062219)) (lf 368681) (lf 963883583378350214) (lf 16175177933)) (node (node (lf 6493974569610265067656) (lf 131953073193006) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315365933) (lf 1504246261309063238) (lf 136905573990584)) (node (node (lf 31337759285257) (lf 126458199326806) (lf 31337759285257) (lf 31337759285257)) (lf 837768498751226002) (lf 1761367) (lf 3359031)) (node (lf 121506572230805) (lf 35738221912093) (lf 1585320401323098144) (lf 3506539))) (node (node (node (lf 1155085) (lf 10603749406) (lf 1155085) (lf 1155085)) (lf 56628540203047) (lf 13490512009) (lf 1085497268139327664)) (node (node (lf 10403094675) (lf 16643981366) (lf 10403094675) (lf 10403094675)) (lf 1360113478899384334) (lf 62128917192781) (lf 3195139)) (node (node (lf 119309428007049) (lf 16107044960) (lf 119309428007049) (lf 119309428007049)) (lf 12685058197) (lf 1777753) (lf 3506497)) (node (lf 1288047087694594062) (lf 12684992669) (lf 1892455) (lf 3449251)))) (node (node (node (node (lf 1105927) (lf 131951059927056) (lf 1105927) (lf 1105927)) (lf 35736342732825) (lf 581699) (lf 132506789159081)) (node (node (lf 43433863667727) (lf 13825064995) (lf 43433863667727) (lf 43433863667727)) (lf 12416589993) (lf 129207314800843) (lf 16443662549)) (node (node (lf 99516339658901) (lf 126456722931776) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446953) (lf 102158438002440724053245970) (lf 3375389)) (node (node (lf 50031738707987) (lf 136355548954736) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023577) (lf 51133398212635) (lf 3162451))) (node (node (node (lf 7305658333200028598407) (lf 10201374744) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 864779649745649816) (lf 56630687948871) (lf 129758144315562)) (node (node (lf 7600842271574581174410) (lf 16644333688) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 129205167055019) (lf 14027432139) (lf 2039929)) (node (node (lf 118207768879251) (lf 13825212494) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607889) (lf 6241820693) (lf 3162407)) (node (lf 8043618172539944263826) (lf 12685107379) (lf 53332555767837) (lf 3490145))) (node (node (node (lf 5033517067) (lf 10469769244) (lf 5033517067) (lf 5033517067)) (lf 1417379) (lf 5436416071) (lf 8855504637150434525356)) (node (node (lf 7674638256168252850312) (lf 12885426230) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218155) (lf 114363102478534) (lf 16443613405)) (node (node (lf 84628054252200188107210760) (lf 136353804124246) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 4094074931) (lf 5839151127) (lf 3359035)) (node (lf 121506572181645) (lf 12953559227) (lf 106994141352965631956762658) (lf 3309933))) (node (node (node (lf 95118293049483) (lf 10603986974) (lf 95118293049483) (lf 95118293049483)) (lf 127005338427527) (lf 15638143177) (lf 1990771)) (node (node (lf 12013723795) (lf 117660227125306) (lf 12013723795) (lf 12013723795)) (lf 11879702695) (lf 132505178595533) (lf 3350935)) (node (node (lf 7969822190145161576584) (lf 15704342629) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825655847) (lf 53332287332377) (lf 3195205)) (node (lf 10805829775) (lf 1581215) (lf 127558852821190) (lf 3383707)))) (node (node (node (node (lf 2617434119) (lf 86871619387416) (lf 2617434119) (lf 2617434119)) (lf 53330676293661) (lf 630851) (lf 9150634525732254580904)) (node (node (lf 87420906365063) (lf 14630469667) (lf 87420906365063) (lf 87420906365063)) (lf 15637881001) (lf 1053962173398221003) (lf 9150688575524852891828)) (node (node (lf 954862087519248530) (lf 136352327729216) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030849709) (lf 133605361361107) (lf 3359007)) (node (lf 120407194837147) (lf 136901614280857) (lf 1558295504352788506) (lf 3293529))) (node (node (node (lf 110511187370119) (lf 131951596797976) (lf 110511187370119) (lf 110511187370119)) (lf 417827) (lf 127007486189767) (lf 13429720636300764741676)) (node (node (lf 44532435656719) (lf 11677491246) (lf 44532435656719) (lf 44532435656719)) (lf 8633913991695816810658) (lf 14832771277) (lf 8120901689)) (node (node (lf 118208171532435) (lf 128656685744206) (lf 118208171532435) (lf 118208171532435)) (lf 1466419) (lf 14295916693) (lf 3359023)) (node (lf 1286173) (lf 12550824107) (lf 14832853197) (lf 3228003))) (node (node (node (lf 13624254603) (lf 131951865233436) (lf 13624254603) (lf 13624254603)) (lf 1876137) (lf 5436416009) (lf 1657386792527724592)) (node (node (lf 1812111379) (lf 14630469686) (lf 1812111379) (lf 1812111379)) (lf 12684992653) (lf 113813011087502) (lf 16376496348)) (node (node (lf 119307280507029) (lf 126458467762266) (lf 119307280507029) (lf 119307280507029)) (lf 93091568025198314593337364) (lf 119311441649815) (lf 3522875)) (node (lf 8117414157133615939732) (lf 12685107373) (lf 1089999767986790562) (lf 3457393))) (node (node (node (lf 112711552868493) (lf 128653464518686) (lf 112711552868493) (lf 112711552868493)) (lf 1384489) (lf 1663051) (lf 134706483716307)) (node (node (lf 14161436819) (lf 15369453626) (lf 14161436819) (lf 14161436819)) (lf 11745419407) (lf 132505178595473) (lf 3547567)) (node (node (lf 17044376608779) (lf 16241279077) (lf 17044376608779) (lf 17044376608779)) (lf 3691307031) (lf 103972048106303450790821912) (lf 3162439)) (node (lf 720663361889681550) (lf 105565599940766) (lf 127008761233574) (lf 10939924496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x231a4cdc5210ac5 0x18fa4cec80f0622 0xc6445e499f8bca 0xc3c40349a18622) (w 0x133a4d0c9a11002 0x25cc4a289a389d2 0x11c421849a5932e 0x137c23484da934f)) (q (w 0x26ae3fb871e9353 0x26be0f689ad8ece 0x101a4d8c7f70ecd 0x6540f649b3935a) (w 0x26de03180b2936b 0x29c4dcc4f909b5 0x1dc637f87709377 0x1bf43b749bd8812))) (q (q (w 0x1fb24dfc7270812 0x65447d47ed8fde 0x270e2ec85f69383 0x1cfa4e2c5870861) (w 0x8542e949c78fee 0x272e4d587ae9393 0x1fdc3ab49cd83e2 0x1ff24e7c7af0eaf)) (q (w 0x1cca4e8c88109e6 0x274e129877b0f5a 0x89c2e949d58846 0x27664d8873e93af) (w 0x18824edc4970b4d 0xac26e49dd852a 0x278625b89a693bf 0x1fdc3ee49e389ba)))) (q (q (q (w 0x13e427e843093cb 0x27a6247843093cf 0x1f52394c6ff0e51 0x108c31f87790fd2) (w 0x1c1e3dc87068c7f 0x217a4f5c30f0811 0x1c924f6c9610b6a 0x174a4f7c7430fc2)) (q (w 0x15aa4f8c4f30446 0x6540f749f3827a 0x234c35288c293eb 0x1a9435988ee93ef) (w 0x255c35388dc93f3 0x137a4fec9f913f7 0x1a9c47349e393c6 0x1ac44c649ff8d46))) (q (q (w 0xbb24c6c9ff11de 0x84440749ff8552 0x1b043304a01842a 0x1ebc3ee84090ba6) (w 0xd3400a46c18ece 0x1fc43a44a03848e 0x1d2612983470e56 0x281623484710ad5)) (q (w 0x281e107812703e1 0x1b82504c361069d 0x1d9a505c2d505ae 0x190c3354a0d8eae) (w 0x28461f581e0941f 0x1a2a509c53913c1 0x26b40f84a158d22 0xf844784a17880e))))) (q (q (q (q (w 0x184c3654a1987d6 0xfdc1fa88669437 0x287e3dc87b6943b 0x288e2e88a218ede) (w 0x1f843c74a25880e 0x1e463dc87908f1f 0x1be43a84a278e8a 0x1d464e585d08df3)) (q (w 0x1fdc3d041eb83d6 0x1d72514c7af0f43 0x1fd43ac4a2b8dfa 0x1e9a516c7210eb3) (w 0x228400a4a2b9456 0x224e44980149143 0x52452c8a50029 0x1f6c39848919122))) (q (q (w 0x43608682530e1a 0x16aa386c44709ad 0x2712517c5bf0916 0x288420349c58b06) (w 0x1d0e37d87429463 0x1b82519c76d05de 0x9942f585ed07e2 0x1cfc1774a3584c6)) (q (w 0x3c0db47018e02 0x229c00a41b78372 0x1fdc3a741b98862 0x17ac2f686de8e7f) (w 0x1c7e4f2871e8e9f 0x229e33086ff0fc9 0x28de4a286a711b5 0x235a51cc0f5028d)))) (q (q (q (w 0x21ca51dc90f0d66 0x5251ec8690d66 0x1bfc3a3488d911a 0x23741c58956947f) (w 0x16fc2184a41921e 0x23742b888ee9487 0x1bf43934a4591c2 0x1c9e2c486ce8dfb)) (q (w 0x2384489838b12e5 0x25243528972948f 0x253444e82669493 0x292e3ba8422913b) (w 0x29362f585ed0dc1 0x293e43486a71109 0x1bde12986f70e69 0x1cd6211835b13a5))) (q (q (w 0x1a224e9c6910d9d 0x18da528c5e70bda 0x1a9c48f42b7856e 0x1a9c4b94a5391ae) (w 0x1a2252bc8e114ab 0x176431a4a598d22 0x2976519840694b7 0x1ebc52fc7f70f15)) (q (w 0x298e3fa87a294c3 0x1b2a532c43d09b9 0x1e3c3924a678d22 0x253a535c4d314d3) (w 0x19c2536c9530c12 0x18342fe4a6f8c9e 0x76408f4a7184e6 0x2ca539c36f0a92)))))) (q (q (q (q (q (w 0x29d626e84d700ca 0x241a53bc4990b4d 0x7c253cc8610796 0x222400a4a7b937e) (w 0x226644c801494fb 0x29fe2f385ed0d0d 0x2a0617789ef03e1 0x2a0e2c1851d0acd)) (q (w 0x2a1614782950ce5 0x2a1e2f485ed0d99 0x2a2623884770ce5 0x137c23884b70a19) (w 0x1bec3ef4a8b89ba 0xb541708636951b 0x109c215850c951f 0x1fde3fb87c89523))) (q (q (w 0x1022549c44b09b9 0x28cc2044a95861a 0x17403180ce9467 0x10144d887c880bb) (w 0x26c628c85648f93 0x16a42d684b90945 0x2a6614b8338952f 0x101254dc29f08f9)) (q (w 0x28341d84a9d8ece 0x1baa550c405153f 0x1c3958aa38fe2 0xa9c1558aa584a6) (w 0x2a9e18186708557 0x5c2554c2a905e1 0x11e402340c98192 0xbb44ec84069557)))) (q (q (q (w 0x1bb4375800693b3 0x1bb623484528dd7 0x2292556c03309b9 0x1bb426d4aaf8356) (w 0x1fd43a046ed89be 0xe241c588429563 0x2ad650684049567 0x234a506ca0d0765)) (q (w 0x10c255bc9090552 0x1bfc3af4ab989f6 0x9242f385dc8dff 0x19c034863a8bbb) (w 0x2aee24b84de8ebf 0x2af603180650c75 0x1e2a55fc6430c69 0x1bec3b6478b93ca))) (q (q (w 0x190c36f46fb8fbe 0x27962dd8a428fbf 0x150c34f4a438b4e 0x271409b85649583) (w 0x2b0e1b386e28acb 0x1f32562c1b10b51 0xdc436f4ac78fc2 0xaa43154ac98dca)) (q (w 0x2b363fa87ca9597 0x1b92567c6670cad 0x19aa568c3c50c7a 0x2ac43e54ad38c16) (w 0x1dd43f887968f97 0x1e263f887888f2f 0x2ac605680b114f9 0x1b8a56ac4970b59))))) (q (q (q (q (w 0xc3440b4ad78d36 0xb9c1878ad9919e 0x2b664d08ad895b7 0x13721c6c38d123d) (w 0x14842d64add887e 0x2b8622384de95bf 0x2b8e01880350ad9 0x159c572c5410861)) (q (w 0x135a573c4bf140a 0x284c2b54ae9887a 0x19c414d861e9427 0x150c2184aeb8cd6) (w 0x2bbe224856c95db 0x2bc621885410b51 0x10c2579c46b0861 0xd8c1f84af58a76))) (q (q (w 0x2be61b083a895ef 0x1b2c367829f0c39 0x1d1e453874695f7 0x1dd2411c8230029) (w 0x1dd621180071546 0x229e03b83e703b5 0x1b3212ac2550029 0xf143724aa38c02)) (q (w 0x2bfe2a186de95fb 0x176a580c5390b4d 0x11ac22745db8bce 0x2c1651885ce9607) (w 0x137a583c4f30ba5 0x1ee43f14b0980d2 0x2c3629085669617 0x2c3e2df84910b55)))) (q (q (q (w 0x1a1a4f9c9c513e5 0x147c2d48b118a8e 0x2c5624b84d69627 0x2c5e30c85850d95) (w 0x2c66365829f0d9d 0x2c6e2b6846b0acd 0x2c7645c80891005 0x2c7e25f84c701a5)) (q (w 0x195a168c2d113a9 0x1a1c25d82e10c5e 0x173a590c6e30dbe 0x2c960f68b239396) (w 0x2c9e2d684b90b51 0x1dd2594c7f50e41 0x17f2242c481090a 0x1a1a595c47308d2))) (q (q (w 0x1a42514b2d8bb2 0x99a597c5a90b4e 0x2c6436f836905c2 0xccc3364b318d9e) (w 0x134453085ca9667 0x11bc0244b3589d2 0x2ce614e8b378052 0x7c259dc6090ce5)) (q (w 0x15542e74b3d963a 0x1e8e59487a2967f 0x2ca60ca859d136a 0x2d0624181830b39) (w 0x1f363e687e10f49 0x2d0e241862d0b32 0x7bc5a2c9cb0ba5 0x2d2604584eb168f))))))) (q (q (q (q (q (q (w 0x1225a5c18103d9 0x8e06c80d50046 0x136a5a6c4470ad9 0x173a5a7c06900c2) (w 0x2d4e2cd8b519452 0x18ca5aac29d008d 0x2c2c3db4b578c92 0x2c2e29088c48f6f)) (q (w 0x174c5acca61099d 0x2d765a281ec96b7 0x1a1a5afc4e90cb5 0x174a5b0c5d90d2e) (w 0x13a44674b6389ca 0x2d9e1f0884896cb 0x1df42114b698b6a 0x2dae01d81708efb))) (q (q (w 0x2db645c86b11195 0x232a5b7c6b11171 0x198c3654b718d5e 0x2dc65b888c296e7) (w 0x1d4a5bac9cb03d9 0xcc2b347538ee6 0xbc26b4b778ac6 0x1e2c32d4b7989b6)) (q (w 0x2d865b08b6c96f7 0x2df65bb84510ac5 0x114a5bfca1d1179 0x7ba229c4d716f2) (w 0x13a432f4b819396 0x2e1632484309707 0x17425c3c8c916c2 0xa443694b899452)))) (q (q (q (w 0x1b8a5c5c6110bf2 0x10c429c853b1662 0x22e2598c6490d22 0x2cc45c34b8d8d66) (w 0x108a598c8891192 0x23245c247798ef2 0x17e401a844e971f 0x146c4fb444f8bee)) (q (w 0x2cc65988b87171e 0x27762fb89dd0bfd 0x1a1a5c3c6090d95 0x1a4436f4b8f8d22) (w 0x84c1138b7e9723 0xa8c23f86369727 0x2e5e0ca83b4972b 0x16725ccc2271001))) (q (q (w 0x1dec2114b9b832a 0x134453085d08ef7 0x22ea5cfc08b173b 0x22ee0ca818316ce) (w 0x1b3a3cbc7970845 0x1ee43d34b678b16 0x2e860d985ac8f4f 0x2dfe107822516fd)) (q (w 0x1b7a5d1c1190a99 0x1ac2504ba58b76 0x1b7a5d3c6350c66 0x4c445c4ba98b5e) (w 0x2eb623f86329757 0x2ebe1de82d50579 0x1b925d8c4470ac5 0x23245b084310972))))) (q (q (q (q (w 0x1a34319806b175e 0x2cc45b68a5b0bb2 0x182433548899112 0x2ebe04581ee96c3) (w 0x7ba5d9c3890811 0x176a535c08b14d6 0x90c13c45db8492 0x9f6121827c84f3)) (q (w 0x177a34fc5ed0d3d 0x91415e45df8492 0xafe12282be857b 0x9ea160c2450581) (w 0x91c1a8427b8486 0xd3e123834e86a3 0x186a32bc5eb0cad 0x17a430e461b8bd2))) (q (q (w 0x18862f486208c3b 0x282230fc5e90c3d 0x100456c4a09848e 0x2ac60548ab095b3) (w 0xab2560c5ed1581 0x105c21d42ad847a 0x122620c84888877 0xd1a303c5e30c0d)) (q (w 0x17943204347847e 0x145e20d85168c83 0x175a138c23b04e1 0x4dc54142418482) (w 0x2a0e2f58ace8baf 0xaaa3a4c23f0e91 0x106424242ab847a 0x1bce3798006890b)))) (q (q (q (w 0x1a37ac6f5000d 0x1bc400346ef8dde 0x3b638580ec800f 0x94a378c72b04a5) (w 0x1cbc129470b8e5a 0x1cb639882528e57 0xd7a129c73304a5 0x1ddc211435f8e9a)) (q (w 0x119e3c384668847 0x1ad2397c7eb0d69 0x1fd438c46b58fce 0x1c463f787108e33) (w 0x1c12076c7ef01d9 0x1ee438947058fc2 0x1c6e3dc871a8e27 0x1c52384c7730e11))) (q (q (w 0x1dcc38e47158ee6 0x1cc63f8877e8e3b 0x1ad2399c7f10e6d 0x1fcc3de46b58fe2) (w 0x1bbe3f986ee8e6f 0x108a385c7f30e15 0x1fa43df44238fe6 0x1cae3f4872a8e9b)) (q (w 0x1a3b9c7e90ef1 0x1f6c39640078fb6 0x1dde3d687828e5b 0x1bca3bcc7ad0f3d) (w 0x1eb43bd46f38f5a 0x1c0e3b287028ef7 0x1bd23b1c7650ec5 0x90c00a46f58eca)))))) (q (q (q (q (q (w 0x96612c80148487 0x52124c2490029 0x91c00a4245848a 0x95e12b8014848f) (w 0x523b2c8650029 0x22cc00a477f9152 0x1e1e45780148f07 0x523cfc8470029)) (q (w 0x22ac00a47ad916e 0x563ff80148f73 0x99a006c00d04cd 0x4c13340118022) (w 0x178420e82408027 0x99e2f385de8483 0x2d222efc4c11505 0x1d641d847bd8426))) (q (q (w 0x4400682468f7f 0x1f861e584048fb7 0x197a3f3c4c50ce1 0x122c22947e98df6) (w 0x1efe3df87208fd7 0x2c423f7c64f15d5 0x14f434647f18a76 0x29a40f747f38d12)) (q (w 0x219a3ffc4d50feb 0x194252484783de 0x22a626e84d710cb 0x195a455c6a71171) (w 0x2e1a457c6e305c2 0x146c5d848b38d26 0x2a0e546865e916f 0x1fdc567c5d50c4d)))) (q (q (q (w 0x2d262878b4c9623 0x14a25dac0f90a51 0x17543464bb781fe 0x2eee03182c09773) (w 0x23023f4c7e9080d 0x2ef623f84830e1a 0x44009800d14f9 0xcfc287868a977f)) (q (w 0x180413485fc9783 0x1fd63fa84d09787 0x1fd20ddc00b0375 0x2ee25e2c08b09da) (w 0x28725dcc33f0a1e 0xb6419c4a1d9756 0x19ac33886e50c1a 0x122c26d4bab8c9e))) (q (q (w 0x121628a8484978f 0x2efa5e4c7710809 0x2f2e464839d0746 0x1b8a5e6c7a30b35) (w 0x4842b54bcf87c2 0x2f4e016824297a3 0x29f25eac643174d 0x1a453e4bd780ca)) (q (w 0x2ddc2d385a901ea 0xda45df4bd98ace 0x1b3c36f86e30c96 0x2f6e464869b1632) (w 0x1a6c457c8af0dbd 0x2f7e0bd85aa97bb 0x1a6c36f4be188fe 0x102437d866097c7))))) (q (q (q (q (w 0x2f9e1b886e497cb 0x4725f4c3710d3d 0x2fae0f281e101de 0x1b925f6c02f0ad9) (w 0x158a5f4c6df17d2 0x16645f7c4330a1e 0x2fc652f87a11346 0x12e43194bf38f5e)) (q (w 0x14045cc840697eb 0x2e66336866b0606 0x275a567c63d159d 0x14043b78801143e) (w 0x2efa4ebc66b1732 0x13844eb4b999192 0x22f45cc860d0cd6 0x1a641e283eb07de))) (q (q (w 0x16bc3278ba90dca 0x2c124ebc5b51092 0xf9445e8bbf843e 0x183418182d91732) (w 0xf1433586711092 0x1b7c37084bf0b8e 0x1e5c28b4bf78c9e 0x2fe624185988f2f)) (q (w 0x2da62d78b690dc9 0x1dd25fdc01d0875 0x101445e4bfd812a 0x300609d856697ff) (w 0x300e2e285c70861 0x60c45d88490dca 0x11fc2cc48bb9192 0x22242ec850f0c66)))) (q (q (q (w 0x1a5c28d8ba2980b 0x301e15081769747 0x2bfa3ecc6f70fb1 0x2dfc2e74aff8a82) (w 0x1f263e486269813 0x1012605c2251049 0x3e42964c0d844a 0x110c607c56b0ac6)) (q (w 0x110c30585f69823 0x30462138c109827 0x15aa60ac4430bed 0x22ac4694c178886) (w 0x306e2ec8c129833 0x307623684690cd5 0x307e33884730cd9 0x133a610c13b0ad5))) (q (q (w 0x19ca5fdc4d117f6 0x193c2184c23866e 0x145c2108bfa984b 0x1c37787990f02) (w 0x1664027801d01d6 0x1e8426784d10b3a 0x1e2e587af14be 0x1a1a075c5d90c65)) (q (w 0x1052210c6970a36 0x110c2fe479987d6 0x30a634c8688984f 0x30ae321864f165d) (w 0x2324218851f1111 0x1dcc3d585b8985b 0x1dce1f180108b73 0x134c26780530911)))))))) (q (q (q (q (q (q (q (w 0x1eae25e80d08913 0x1f1a5ecc52117b1 0x1b5c3354c2f8dee 0x30ce22185629863) (w 0x101461aca210b9d 0x270c23b8562986f 0xaf261cc8890886 0x110c4f24c3b85aa)) (q (w 0x30fe0d38ade987b 0x17e2620c49d0b55 0x1b92621c5ff08da 0xf2c5df4c458776) (w 0x3ac25c8ba6988f 0x11342b54c498bb2 0x307660e85629897 0x283a626c75103d9))) (q (q (w 0x3074627c47108ee 0xd243444c1d8c86 0x3f42954c518d32 0x11a46074c538b56) (w 0x11fc2d54c55884e 0x2f365e681ec98af 0x10c262cc3830809 0x312a62dc5c10b7a)) (q (w 0x1ab445c4c5d8282 0xd413c4c5f91a2 0x318632786de806b 0xd62fc80350bed) (w 0x15aa631c56f0ba5 0x1022632c4430b0a 0x2e2c01a4c678706 0x31ae322863298d3)))) (q (q (q (w 0x10c2636c6130861 0x17da637c5850b02 0x183c60a4c718c1e 0x17dc235844e982b) (w 0x319e3b88c6698e7 0x31d62c6858b0861 0x269a5fec09117f9 0x169a4d3c541097e)) (q (w 0x2a3c3724c5398a6 0x2e143724c778c96 0x31ee1d286d298f3 0x16a263ec7c50c0d) (w 0x18246344c7f8346 0x320e14882789903 0x1b4c2b585fb0062 0x12445ab4c858886))) (q (q (w 0x1a741ed86e296af 0x2c3c3248c44990f 0x32261f786e4988b 0xa5c3694c8b8c96) (w 0x323632186150cda 0x22f2647c69d1731 0xfbc5cc4c0b9816 0x22ec4334c9187da)) (q (w 0x325632a86e49927 0x1b8a242c5110909 0x16bc2da88491922 0x16d46458848992f) (w 0x13843394c998b5e 0x13a43d885ca9937 0x182460288cf14c6 0x22223d8cb6d1662))))) (q (q (q (q (w 0x17642358c730ab6 0x11b42b14c059386 0x22262908889193b 0x1ec264fc5270d19) (w 0x15bc23b8b311752 0x1ec46028b6c8f63 0x2e423d8c691099a 0x2db43078b311892)) (q (w 0x13342ca87b10d96 0x2e423d8c691118e 0x23245988ba993ca 0x16144e18b70980b) (w 0x2dc2650c46b08ee 0x328436588890c1e 0x1a443d888c5180a 0x2d923d8cc1918be))) (q (q (w 0x22fc46580070c12 0x319c3664889910e 0x2e642e786950f76 0xc0c1978335044a) (w 0x20046118673117a 0x138427484eb119e 0x19dc44388bf000e 0x325a003cc1918be)) (q (w 0x221e46588890c22 0x1014444ca210ba5 0xfac27488bd044a 0x1b8c42488cf078a) (w 0xe0c2d785b513ae 0x232c44386cd000e 0x31bc2c4882516de 0x120c33b88c90a9e)))) (q (q (q (w 0x3064348856f119a 0xb84371400798be 0x2d965c688c2910f 0x1e3d888c7000e) (w 0x22f25b7c7b70ba1 0x2e6442483e9043e 0x1fc2424c3691922 0x196c21887dd1622)) (q (w 0x1b8c370863d098a 0x183c5f985d11092 0x13a445c86b11196 0x2c6436784831192) (w 0x317c34886cb0c02 0x18245b64b119832 0x1b2c4668b11119e 0x2d9460c8c5f0d22))) (q (q (w 0x1c3488b19192e 0x1ec44638c1918be 0x3ec1e0834e800f 0x49c0f647b186c2) (w 0x131425d85a69623 0x2dc42df8b9096e3 0x2324602c52118de 0x23145b28c5f1832)) (q (w 0x12fc2184c67800e 0x148464e89e49923 0x1b2c5b288c917b2 0x1c4628c670d22) (w 0x1a2a003cc1918be 0x302a633c6950692 0x2f2e5cc8bcb073e 0x1722605c07b019d)))))) (q (q (q (q (q (w 0x1a445c886e107c2 0x328632886e0993b 0x328e218864f1721 0x1a22652c51f13ca) (w 0x30525dbc687176e 0xa6c30e4ca78bb2 0x32ae22385f69953 0x32b626b846b08a5)) (q (w 0x31d2657c53913b5 0x2ac44234cb18c9e 0x122c6294847810e 0x32d624684309967) (w 0x15aa4eac28113a9 0x2bea4efc44913be 0x137a65bc4270d36 0x14f42184cb9813a))) (q (q (w 0x2f6e29d8bda9977 0x32f6050809d14f9 0x302265fc64b0dc1 0x2f742184c098ae6) (w 0x32ce2158cb297bb 0x2f8e4f28be30861 0x1c344ef8bd709b9 0x7c44334bd7888e)) (q (w 0x17443db865e9983 0x331662d85aa9987 0x111c5eb80f90ad5 0x7f46604bd79762) (w 0x1f7a660c0870242 0x10f46074cc78a7a 0x18c26d4cc9884e 0x333624d863b1997)))) (q (q (q (w 0x31aa657c541195d 0x277c53e4c6b891a 0xb413c4a7d999a 0x333e21385c8999b) (w 0x334618983170ded 0x2dfc5eb85891049 0x10c424680ea99a7 0x232465384211662)) (q (w 0x2db45b28ca78bb2 0x166266ac0071182 0x13745de8cc11692 0x1ebc3d087bb0e52) (w 0x33044f14b49888e 0x23245d88b4d0b02 0x130445d4bbd888e 0x281428688671177))) (q (q (w 0x137c6608cbd1562 0x2d242cc859b08fe 0x1ebc3d087bb0e52 0x143c2928b0b088e) (w 0x2c2e3dd8729177a 0x13f42c488b70861 0x334c400882509f2 0x2d264648b9316fe)) (q (w 0x2db4585c8c71616 0x335446680071182 0x3425decc5f11a6 0x14943708cbd05c6) (w 0x1a1c5e5884908f6 0x1b3c3658b1915f6 0x334c40085890bb6 0x2dfc27084f3104a))))) (q (q (q (q (w 0x2ef42e785cb0402 0x233c00388c11192 0x317c4698cd50d22 0x12e45724849918e) (w 0x21264248b64977b 0x1494239847714f9 0x176461c89c313ba 0x212253ec4471192)) (q (w 0x11cc26b48499156 0x2d5c616843f1386 0x17425e5c5d9092e 0x30b65eb84e11692) (w 0x2e4261cc49b09b5 0x2cb45988bb70a76 0x183c2ec8ca71796 0x1c4608b6d0d22))) (q (q (w 0x15bc62f86910d96 0x30b25e5c8d31092 0x231c00388c11616 0x317c46988490ade) (w 0x230c5b68bcb119a 0x12344dc4849971a 0x21264558848919b 0x182438684bb0cd5)) (q (w 0x123426b49b989ee 0x2ae627b8ab89617 0x159a574c4fb15d1 0x12342294b8d8a4a) (w 0x2c1445e4453884a 0x1b8418183c5081a 0x13dc3278b7f0ce2 0x23242c48c6f104a)))) (q (q (q (w 0x176c5db4bcb8ade 0x10ac5fb84530fd6 0x2bfc2184453884a 0x1eea3f5c643189e) (w 0x302445e89bd937a 0x20941c1840f16fe 0x2a242c686cd0606 0xa5c33948bd8c26)) (q (w 0x2e6430486cd16ff 0x1a1c32883630bb6 0x14e457f86e30d16 0x114c3f584310a82) (w 0x1a445e5856f1192 0xe0c2058bfe88a7 0x198c1e287710d9a 0x2e4437187bb1726))) (q (q (w 0x13fc4d385cb1002 0x230c45e845309c2 0x1a44464856f1796 0x2db2229c0071182) (w 0x234c2298691170e 0x114e4248c5f118e 0x111c386886509b9 0x2f5c28d8ab89093)) (q (w 0xd3a432c8c91762 0x183459948bd86c6 0x149409b856c9667 0x114a5c9c4dd197a) (w 0x12e457a44539156 0x2f2e30786ca9157 0x1a1c5db853917b5 0x1abc34888cb0bb2))))))) (q (q (q (q (q (q (w 0x174a4fbc8c313ee 0x2fde32d8bdb8f6e 0x31fa5ffc44b09bd 0x14e42964c098a4e) (w 0x15ac07c8bb0985b 0x3d45a64c7f888e 0x126c15e4cbd81fa 0x32645b486330c6a)) (q (w 0x11dc4ee4b698c86 0x193c5f44cd38bee 0xe9c3694be98856 0x323c64b4cd58c22) (w 0x2b8c13c4c8f9932 0x31c621f8c709933 0x10c266bc28f04f1 0x329c53e4cd98982))) (q (q (w 0x23042ec8b6913ee 0x231c4628453000e 0x2c5c5984a7d98be 0x234c3488b91191e) (w 0x23142d789f70d46 0x114c62f8a7d1196 0x1a5c59049f7918e 0x158c66084df13c6)) (q (w 0x29f622388c9169a 0x12ec4238ab11925 0x212438684dd084a 0x2c5a590c447118a) (w 0x32ac13c88d30cfe 0x242398b2b0d4e 0x12dc25284311172 0x10c2598c51b1192)))) (q (q (q (w 0x2ac450288671176 0x2cc426f8cc1108e 0x29f428d85251642 0x211e22388c51192) (w 0x10ac25d8b910b25 0x2f5c3868b93084a 0x2c1c27088011092 0x211c4d587af0ba6)) (q (w 0x231c00388c1088e 0x317c4fb84530b5e 0x31bc60c4801919e 0x2d94400886513ae) (w 0x231c00388c11192 0x20064628c5f08a6 0x156c26084bb09ad 0x1a1c58b8b190862))) (q (q (w 0x10843488b91192e 0x1abc35188c311a6 0x232c2ed85af1192 0x317c00388c11002) (w 0x23144fb88c708a6 0x1a4458c8c969003 0x114c4628c5f1832 0x2006400856f118e)) (q (w 0x3062423c4e116b9 0x16bc4648bd9180a 0x2d944008c5f08a6 0x20063db866088a7) (w 0x1372432c4f3160e 0x271461044418882 0x22ee0cd81fe90cf 0x2db45b28b491831))))) (q (q (q (q (w 0x1c46088c708a6 0x14942b1400798be 0x28ac1d94453887a 0x231e21e8562918b) (w 0x313c45448c98a42 0x1b3a465c42508d6 0x49c59448cf8d3a 0x27de2a186cc93af)) (q (w 0x1b7c53ec9a70d95 0x2c8634c86e29563 0x2cc621884c50cd5 0x19aa5a4c3a30da5) (w 0x2d9632786df0d8a 0x166a5b4c4bd0105 0x17644ee4b6d8316 0xc407c82429727))) (q (q (w 0x27f4223898c97af 0xd6c070810c97b3 0xa1c16581510a6a 0x101c0e381c50b36) (w 0x1dc438e87a1080a 0x3861e587bb0f5e 0xb2c25885350e69 0x4360e381c5050e)) (q (w 0x23820a8c19b1119 0xe5c477435b843e 0x15b423589e48e6b 0x4ec4134c198ace) (w 0x317e1e584069843 0x23bc522857d1841 0x323e2ec863a9843 0x324e26f84f90949)))) (q (q (q (w 0x278a64bc4e911c1 0x2bbc224856b0a72 0x5460ce8150994f 0x30da660c48311bd) (w 0x1bd261bc57d072e 0x1bc266dc18d0322 0x311a182c3050612 0xe3c2024cdd8b6a)) (q (w 0x171456b4cdf878e 0x29be2808a6e95af 0x2cdc59c82a10da5 0x4c008888c9673) (w 0xbe466b4ce191ca 0x16d45a942f9805a 0x33860068ce099af 0x338e2a185390d0d))) (q (q (w 0x2382672c9cb13e9 0xff44344ce78426 0x33ae104884a99d3 0x338a676c3fd1171) (w 0x198c57f4cef8bb2 0x33ce05584de99e3 0x23aa67ac5390a51 0x3f42d34cf78fd6)) (q (w 0xfb43714cf98b56 0x33f61fb886899f7 0x89c1098cff91ae 0x340e05884dc9a03) (w 0x12925dac5391769 0x28a42cc4d05896e 0x29842684d078b9e 0x33864728ce09a13)))))) (q (q (q (q (q (w 0x342e434820f11c1 0x34406a8299166d 0xf9c1f18ce09a1b 0x78407781e49a1f) (w 0xa8423d802281df 0xb743724d1181b2 0x2744464d1385b2 0x11dc2184d158142)) (q (w 0x22345018c9e9a2f 0xd2434a8688993f 0x346e16c86709a33 0x13a440180a511b5) (w 0x2d3c4464d1d89e6 0xe846704d1f81ea 0x60c0f74d218736 0x349621f84309a47))) (q (q (w 0x162441a4d27945e 0x2112523c389148e 0x28426e4d29843a 0x27942d44d2b8892) (w 0x34be27d84d69a5b 0x96c16c827b0601 0x2f5c2b5427b87e2 0x1d1c1774d318ac6)) (q (w 0x34ce25b85068e8f 0x2292506ca0d080d 0x3dc1234d358282 0x16ac29d8c909a6f) (w 0xd9c1a74d398b5a 0x34f634686871a77 0x1372682cd0509b9 0x11ac2284a139426)))) (q (q (q (w 0x35062b685671a7f 0x1a326a1c5210d19 0xd9e290868706ce 0x1a326a2c2c71549) (w 0x351e2908367069e 0x2282578cb2715e1 0x9e26a4c141027e 0x352e2fb85ff052a)) (q (w 0x23826a6c2251065 0x14e42b54a47948e 0x2aba6a7c44915de 0x2c6c5784aaf835a) (w 0x110c6a54d518ace 0x18ae3e5862a9aa7 0x17f26aac3f71225 0x4fc4114d5788ee))) (q (q (w 0x111c2ff4d599062 0x136c2348d389ab7 0x110c2184d5d89be 0x35862238d4a9abf) (w 0x1b8c37084c50b91 0x201618888049ac7 0x14326b2ca871309 0x32ac4ba4d67897e)) (q (w 0x2eca6b4c5e70bd2 0x284c5a64bb3861e 0x17f2509c44715c2 0x11b42b54d6b888e) (w 0xd8c5614d6d88ee 0x159c0178d3e9587 0xbc2ff4d3f8ada 0x110c5784d6f805a))))) (q (q (q (q (w 0x16aa578c56d0ace 0x5126b8c19f0b86 0x14aa6b9c009001e 0x9bc4b5452b8a76) (w 0x35de30485f89aeb 0xd4634829113ed 0x10fc6ab49f78bf2 0x32b65b08cac9af3)) (q (w 0x4160c381050389 0x1f6a0c3c6130cd5 0x17a41df86350c96 0x2c643658a0906c2) (w 0x31bc5db4d7b8d9e 0x18ec37185eb0b42 0x1a241df83b70c6a 0x1b326bec6910d0e))) (q (q (w 0xd3c50482651a2e 0x1a1c07f8d7b1afa 0xd3a68bc6910d12 0x12e41b18639077a) (w 0xef632486df0dc2 0x1f6c32583df0dc1 0x1b2c50483610bd2 0x345a31cc6cf1632)) (q (w 0x3fc1de863919c6 0xef634886890d0e 0x18e631a84bb0c75 0x345e04680970ff9) (w 0x345c43880891015 0x35ee27686609a2f 0x23825fbc4e917ed 0x34242e94d759aea)))) (q (q (q (w 0x1f406c4d0989d2 0x21b410988069afb 0x1acc4a34d7f9226 0x28046bf4d8191be) (w 0x13426c1c20101b2 0xc3c4864d8589d2 0x361e32d865d09d2 0x362623884730da1)) (q (w 0x362e486809710d9 0x2604008800d0f05 0x363e2d786e49b1b 0x36462d1853b0a59) (w 0x21ec00680110ec9 0x224a6c9c87b0026 0x245400680110026 0x365e2b781729b2b))) (q (q (w 0x366614883610755 0x17e26cdc5d90bfd 0x14ec2944d9d8bb2 0x368601f81729b3f) (w 0x18d2443c8870dbd 0x13cc4a04da38c96 0x16d44264da589d6 0x297c2684da791f6)) (q (w 0x36ae321866c9b53 0x13426d6c483099d 0x1a443704daf8906 0x35c26180849b63) (w 0x131432b4db3819e 0x50a6dac6e10dc6 0x14126dbc56716ee 0x36e626084730cc6))))))))) (q (q (q (q (q (q (q (q (w 0x16aa6ddc5471921 0x142a6dec49d034e 0x141a284c509084a 0xa5c336450b8856) (w 0x27405087649b7f 0x370e27485d09b83 0x8d46e2c04302e5 0x190c5f387de9b8f)) (q (w 0x37263488ab097cf 0x36ee3708dbb0dc9 0x346a6e5c6090cd9 0x1a40da4d1b8ca2) (w 0x1a741ed86e09b9b 0x346435488829b9f 0x15045c3887d0bb6 0x184c4f28c030b92))) (q (q (w 0x131434e887b0ce6 0x37466e78643190e 0x29f643d866314f9 0x21b411289bd0b9d) (w 0x31d41c1839d103e 0x21ec36586cd0ade 0x21dc6e9c5af0d3a 0x29f46e883030cca)) (q (w 0x1a746438dcf098a 0x19d614b867494fb 0x2c6436986d71b7d 0x18545bf4dd18c2a) (w 0x375643d89a716ff 0x269c6ea8c310d99 0x30c630a887b1ba2 0x1dbc50f8c9b0ba5)))) (q (q (q (w 0x21b440f8225080a 0xe8c1d38297078a 0x185436686e30706 0x1ab44344c9b8ade) (w 0x1a446eac8831ba3 0x21dc6188c9b1baf 0x375e6eb8b189937 0x29f464dcd931936)) (q (w 0x376634e86ca94fb 0x42c22e85730f2d 0x17442e783430962 0x2db408281c7038a) (w 0x1e8438c8a1f0762 0x1d9c3b4876f0eae 0x21141e5818b080a 0x16bc4f28c0310ea))) (q (q (w 0x21a443b82250dc6 0xe741cf886d103e 0x21bc43d838306d2 0x1b3c309869d10f2) (w 0x375c6c9869d1bb2 0x21ca082ca7d10d6 0x1b7c3278c6f0d5e 0x182443e86c510f6)) (q (w 0x21b45538cdc90f3 0x10c432786e107ca 0x269c2a08875108a 0x21dc43c89e51806) (w 0x185430986c51b26 0x15bc53e886b10f6 0xc0c6e94879820a 0x269c32788770ce6))))) (q (q (q (q (w 0x21ec4d3866b10f6 0x29f46188d9294fb 0x1b32082c879020a 0x1a7436f4a7d8746) (w 0x1b8c1b486cc954f 0x21e40828c9b0d3a 0x21e62418874820b 0x10c2618c4830b39)) (q (w 0x31bc67a4c9b8a06 0x375e2ec83bc9ba7 0x1d2c1388251068d 0x6c07486f30e76) (w 0xbac17683af0766 0x100c3b389c70eae 0x13c1d940e98552 0x1d9c4e3875705da))) (q (q (w 0x3a6154840301d2 0x270a128c2a90c51 0x17e21a3c47708d6 0x188401a473b8c22) (w 0x293a158c25b0562 0x28fc3d4474b9bae 0x376e24b84da9bb3 0x1ba660183ef0dd1)) (q (w 0x20d26eec4730c41 0x25ca2b8c5710aea 0x15c62b888430ae6 0x255c4a4857d1061) (w 0x11b45be45718ae2 0x1e9c5b645758ac6 0xf8c6c94ddf8a1e 0x13240414de187ce)))) (q (q (q (w 0x77c0f286e500b6 0xccc1968d929bc7 0x1a1c07b8d3a9bcb 0x1fcc671851b0ace) (w 0xe8c1ce8d929a77 0x21f43a588829bcf 0x109425289a89bd3 0x2c461018b109bd7)) (q (w 0x37b62b1846d0da5 0x1ccc211800504e1 0xa1430387c10f86 0x11bc02340058bc6) (w 0x1ff41138876850b 0x27140bc47c19402 0x33ea500c07d0196 0x31d44fc4def8d32))) (q (q (w 0x32c500817911ba 0x28e2500c07d11ca 0x11e40b880d10056 0x32426d458f8b1e) (w 0x271469584b91a3e 0x15042c788e5134e 0x76c0f288e5134e 0x28e61fb84151402)) (q (w 0x5e401280cd1a3d 0x3d406440cd82ea 0x170425c81bd09b6 0x269c51c8b4f18ea) (w 0x76c0f288e5019a 0xfcc1fb84151402 0x239c62488ec8193 0x120c35786ab11d2)))))) (q (q (q (q (q (w 0x131404b8b3511be 0x79446d85af18b6 0x23ac67081170192 0xcdc195833100fa) (w 0x1034207841111ca 0xfdc43483f51172 0x173467288de8193 0x33647285af18b6)) (q (w 0x7bc06087050e49 0x77c0f2817b00de 0x32b22e6c213019a 0x32b2382c4bd0992) (w 0x1c140f28bbd098a 0x13cc27588eb11b6 0x16242c6856f0b9a 0x173647088e518ea))) (q (q (w 0x13ac4758cad11b5 0x2ef426280cd09e6 0x16342b783f311aa 0x84c4728c750b12) (w 0x3361fb886911c2 0x1c16199832d19c1 0x3040bd806f03c1 0x1eec394870903de)) (q (w 0x1c1447584f3160e 0x84c2e68117019a 0xc0c0648b1d1006 0x21a420683f50822) (w 0x15bc1f988d507ee 0x23744728c750b1a 0x2d2a064c8e10b12 0x2d4c3dd85570e52)))) (q (q (q (w 0x8240c085b50b9e 0x236c25e84da819b 0x21c04b8b1d01a2 0x192437245cd9172) (w 0x16bc656c8e91473 0x1ebc17685cf0552 0x7bc39289ab0e86 0x339610481810ade)) (q (w 0x21c04b8bc711b5 0x15bc06688df19ca 0x237447080c91096 0xc0c472858918ea) (w 0x21a41fa88b9081a 0x3261f988d507ee 0x236c1988b3709b9 0x21c04b8b1d0b9a))) (q (q (w 0x21a41fa88b90822 0x339447040cd87ee 0xfd445c840d0606 0xfcc46a83f710d2) (w 0x300a2e6c0c9019a 0x13a446d4bc791ca 0xaa46564ce591d6 0x32b6392874305da)) (q (w 0x237c2d584bd03c1 0x32b40f789f502f6 0x212c470820f178e 0xc0c21280cd0b9a) (w 0xfd445c840d0822 0xfcc46a83f710d2 0x10c2066c0c9104e 0x1736472840d15ae))))) (q (q (q (q (w 0x17f45e3c6af11cd 0x9a42e6847708d6 0xfd445c83031502 0x83c63788dd0252) (w 0x209c47280cd11c2 0x17361fb88690192 0x187407d8a93048d 0x151436681df06e6)) (q (w 0x343402f84310a86 0x137426d8ce108d6 0x236c19b832b0662 0x17340438097163a) (w 0x1034207841111ca 0xfdc43483f51172 0x236a1b9c0cd0192 0x2394043809713c6))) (q (q (w 0xfdc43483f51172 0x173459181f08b9b 0x16bc2a0843108d6 0x15bc1fb886911ca) (w 0x2c8e5e388dc8b9b 0x2bca656c6c50dc5 0x32b436685fd0a86 0x22e454082691646)) (q (w 0x238410785cd07ea 0x239463788dd0252 0x212591c3f710d2 0x137426d8d0d00be) (w 0x25c58e88db0656 0x17341b98b23010e 0x23744708129041e 0xc0c47280cd18de)))) (q (q (q (w 0x22e4206840f0822 0x209c1fb886907ea 0x130437240c98192 0x23944d3840d019b) (w 0x10c42a186e286e7 0x11c447289a706e6 0x212a064c40d0192 0x5ec0c0837383c2)) (q (w 0x19843f2872903de 0xcf410984f305b6 0x23ac1818b1d1006 0x16bc5b7866085b7) (w 0xb6c10985cd89e6 0x1c12591c32b1006 0x3244674b6f8d3a 0x2c8c6704cad881e))) (q (q (w 0x23845b788eb195a 0x1b3c36986010536 0x103c20883030192 0xfdc43483f5081a) (w 0xb6a064c3f311aa 0x338419588030b9a 0xb6e38288eb0606 0x12d423185330ef9)) (q (w 0x2c1c2e8801f19b6 0x2cf40f780c10186 0x1ca43848a1f05de 0x19843f287e3147e) (w 0xcc458e880309e6 0x238c44588d905b6 0x22e438288eb0606 0x6042d7837285b7))))))) (q (q (q (q (q (q (w 0x7bc2e8806f02f6 0x1c1c37e8a1f0182 0xdce35088ec80df 0xaa431e88e914b6) (w 0x1f8c176865f0546 0x200c279806f0e8a 0x3382037c8b9163a 0x239a231c32b0662)) (q (w 0xc0c16d806f0c06 0x2384231870511d6 0xfcc46a840d0822 0xfdc43480c911de) (w 0xfdc4348ce707ea 0x5e2037c4631006 0x281446e42db822e 0x236a25ac1210252))) (q (q (w 0x170c42545cd812e 0x6540c088df0e0b 0x12d40bb88268e13 0x212a25ac4750242) (w 0x83c104882705b6 0x138423a84b5189a 0x23ac1048cc2896b 0x300c31e86671096)) (q (w 0x269c38484b51b76 0x103c18188e509c2 0x1bc1f988d5081a 0x16bc20883f710d2) (w 0x136c46d44b591c2 0x21c04b847f0ccf 0x1ca43d081ef0b3a 0x136a3f1c7bb0f5e)))) (q (q (q (w 0x25c2b388db1156 0x7b40f78121010e 0x25c3334a5b91ca 0x21a41fa88b9010e) (w 0xcdc401466787ee 0x17446e184eb11d6 0x2c8c5ec88da9647 0x298c2cd850f0ac6)) (q (w 0x173c5228a5b0e42 0x21a41fa88b90fc6 0x32447085af07ee 0x279446f47e3896a) (w 0x2e023f1c8e50fc6 0x15bc5de85cf0cce 0xfdc43488e50fc6 0x199e25a88e10b5e))) (q (q (w 0x15ac53a80f91a29 0x10f44ef84dd0ac6 0x2c8c2b78a4511b6 0x16bc1fb83f50b9e) (w 0x1f8e25a80c911c2 0x23740bb8129104d 0x137421e846b08de 0x484043809711b6)) (q (w 0x1eec39481ed03de 0x22e420786670fc6 0x10441fb886907ea 0xfcc46a8709096a) (w 0x163a333c3f710d2 0x109c02182db0b0e 0x28040ed8c03022e 0x200c413884b022e))))) (q (q (q (q (w 0x199c109820f0412 0x103c47288e1096a 0x21a403780c9081a 0xdca207c41107ee) (w 0x23bc20686e30d32 0x1be064840f00de 0x36ec37184c115d9 0x2892064c471134e)) (q (w 0xb6a1b9c3cb043e 0x2232206cc75073e 0x1b9209ac1350272 0x103e264807d07e2) (w 0x1046212842b0b21 0x2ed225ac2dd0bbd 0x3f46c8458f8aba 0x199e02f8b688bbf))) (q (q (w 0x35fa384c3f51439 0x2946e047c18f82 0x280634b8ba48fc7 0x2e8a3edc0130fb5) (w 0x11c462a4a1d8b06 0x232e23888ca948b 0x37b2523c401148d 0x106c3cb4a5b8b0a)) (q (w 0x2bb62178cb68f2f 0x1ba2591c1e71b05 0x99420646e984c6 0x1fe03f840e881b) (w 0x2de05b80090171 0x332205cc5c51439 0x89461b440f8b0a 0x2cf62df8c44943b)))) (q (q (q (w 0x38203fc4c700fd 0xac5f640e18316 0x2400581b496d3 0x6ee00481ba96df) (w 0x2e9a5c0ca1f0b9d 0x17ac3364ba38bd6 0x11442b54ba58bd2 0x2fb634886cc976b)) (q (w 0x188261bc219109d 0x2272622c5f91886 0x1ac15e4c5587d2 0x181a31ac6350c66) (w 0xdc43664c2f985e 0x203c2768936995b 0x2bc0558764996f 0x4400987ac9987))) (q (q (w 0x1bb266dc985001a 0x167a673c0090936 0x120c3164d7f8906 0x364629e85669b07) (w 0x1226e0c0f50285 0x1f343164ded88f6 0x4400982488f9b 0x90a6f8c5e7001a)) (q (w 0x13b44a14df38026 0x1cb43b04df59032 0x2ffe0578bfe9bef 0x2dda6fcc5210d0d) (w 0x5f437a4dfb8a42 0x49437a417d82fe 0x2e8624e8ba082ff 0x159c2b6846b15c9)))))) (q (q (q (q (q (w 0x176c22685fc9bfb 0x1a6c2a086ce9bff 0x11cc23886d29c03 0x381618887fc9c07) (w 0x1b3453e839d1be1 0x31a44fb8af294fb 0xea436749f78c12 0x153c0a08d5895e7)) (q (w 0x4400988229ab3 0x381e41c800d1072 0x4c008800d0f71 0x3412247b992f2) (w 0x3444c4e098026 0x226649d80130022 0x382e36686d90cd9 0x383636980c90ce5))) (q (q (w 0x383e12f83330c2a 0x383635b8d651c19 0x10c43278dbb0ce1 0x38042184e118d36) (w 0x384437086e30c9e 0x1adc6b28e0d0c26 0x1b8433286cc9c03 0x38460c088549c1b)) (q (w 0x27fa709c1ef13ea 0x3802315c2a90c56 0x182401a4e0d9c1a 0x3634356806e9c2b) (w 0x17b4348869d0026 0x38041968e0f1c1a 0x2e661fa8b989c03 0x1f6c52c86ad1b19)))) (q (q (q (w 0x3594706c0131be2 0x38041f283e90d6e 0x38041f283e919c2 0x380430a8e0a9acb) (w 0x25626b2cd650666 0x3842700c9370906 0x120c5944e0b832a 0x384635687829c1f)) (q (w 0x17ac3288e0d19c1 0x38366b283a3073a 0x338470bc6b10efd 0x38666b2839d0746) (w 0xe741d186b119c1 0x386400689751aca 0x38666b283a3073a 0x386400886b112e9))) (q (q (w 0x35941ce83a319c2 0x17a4209866c9c33 0xe8c7068e190026 0x17b43708d65073a) (w 0xe747068e190026 0xb9c70a8d650746 0x35941ce83a31be2 0x35941d1839d1732)) (q (w 0x2bd657a8b768827 0x359433686c71941 0x383420983e9065a 0x1b1e358898a8827) (w 0x262e09881271061 0x2e6646a82a911d1 0x44009800d1149 0x87410c87f89943))))) (q (q (q (q (w 0x62c0ca88449acb 0x209c09488dc9c1b 0x36bc46d41299316 0x83c407498b91d2) (w 0x27bc4fa420b8416 0x15f42e54e1985da 0x32864b48ca09c37 0x44009800d0efd)) (q (w 0x4c6c64e1d92ea 0x387e1378a809b1b 0x289e1768a2709a1 0xaa410980891c31) (w 0x388627f86729c33 0x266a711c5211aa1 0x266a712c46d08ee 0x15d2713c46908e2))) (q (q (w 0x17c407b82470932 0x1fc46fd899b0d16 0x38942188bbd0a8e 0x16a45938e2315be) (w 0x25c4e64e298a42 0x60458849cd9b86 0x368e15a8da29c57 0x1012716c30f080d)) (q (w 0x2d22717c389041a 0x25c5404b498c22 0xc340448a7a9c63 0x214c2e186e29c67) (w 0x1acc4aa4e35928e 0x17a43654e378d5a 0x268448d4e398bda 0x9bc4c349a195b6)))) (q (q (q (w 0x2b6e17789ff11d2 0xcea71dc2970675 0x38f606a80d10532 0x134a71fc0f70acd) (w 0x23142ce4437886e 0xb8c16e80d49c83 0x2fc06a880c9c87 0x78205fc20109c2)) (q (w 0x2240f74e458b5e 0x392604488729c8f 0x2d8a725c7711819 0x6c1384b638af2) (w 0x2fa00dc2eb05da 0x1ccc00d40bf810e 0x17644a7401b8de2 0x2b12399c6b11c6e))) (q (q (w 0x2845494e4d8a4e 0x18fe259863e8143 0x10ea727c49719f1 0x2f5a728c6f50f0a) (w 0x125c5bc4e538932 0xecc5f0862c9cab 0x1baa5f0c7570fee 0x18243664e578322)) (q (w 0x1cee139873a9cb3 0x191472dc48d0c6d 0x397e10a89489cbb 0x14a26bdc3191af5) (w 0x1b3a730c68d0fe6 0x1baa731c695073a 0xa8c1804e65825e 0xe041d7808704d2)))))))) (q (q (q (q (q (q (q (w 0x26ac39f875703e2 0xde4202473f8ece 0x1d5c37e89b50ece 0x251c0ca83b10eba) (w 0xfbc44e4e6790e6 0x1a9c4ab4e6987da 0xa6c14b8bed12af 0x2e444fe4e6b9cd2)) (q (w 0x39be34889fc9cdb 0x36c44fe4e718dc6 0x39d63d18b409ce7 0x255a60fcc1f13c9) (w 0x39ac37189578d22 0x26ac4da89470b86 0xc0c1c484090ece 0x38ac4d68c0c9cd7))) (q (q (w 0x39de1e583891292 0x254273cc04301ad 0x175423f862f0c4e 0x16ac4a34e7b8c7a) (w 0xec273ec17b032a 0x7b473fc75706fa 0x26ac3fb8e7b1cfa 0x1b7c1e284050ece)) (q (w 0x243c46e8e6f0d12 0x19242ed4e8190e6 0x2e443088c751d07 0x1a4452c8bed0d9e) (w 0x253474083831482 0x365c5a94e819cd2 0x654287852901f2 0x251c022868b1292)))) (q (q (q (w 0x300c36d81d503b2 0x3a042d785c30b8a 0x756439894d1cd2 0x1ea4394837d1369) (w 0x143c737868a83b3 0x237473381d90b36 0x243c4398947032a 0x1b2c307894e83b3)) (q (w 0x2d4c2b789fd0d62 0x365e46e868b0a1e 0x6546cb86d71ce5 0x170c60189471292) (w 0x25340ea8e710b5e 0x21ca0eac87311ee 0x1b7a6cbc8dd1cd6 0x39f44ab86891cf6))) (q (q (w 0x1d9c4d587f703da 0x399e1e28e7092af 0x20c409489571c5e 0x255e47b887311ba) (w 0x173c2878a150ae1 0x26ac53187af0b36 0x25240ca89b50e42 0x255c2d785c3128e)) (q (w 0x243c47b81d50252 0x39fc5a541d590e6 0x237420387671356 0x214c0c0890f0796) (w 0x16d45b6457191ee 0x176c72c89fc92af 0x26ec4994e6b8fbe 0x15bc63a8bf70976))))) (q (q (q (q (w 0x2fb4367880d0c02 0x39ac4a989fd0632 0xb841f8857106d2 0x253434486df0c7a) (w 0x15c64878e711292 0x39c42b886d91cd9 0x1dd22b8c87303aa 0x4bc02685350962)) (q (w 0x7142e885cf025a 0x287c5a581ef038e 0x1da43b789ab0e32 0x1b3a258c1810ece) (w 0x10141c18a410b1a 0x7644f284550962 0x25344a589231292 0xf2c43988dd1136))) (q (q (w 0x15c473785af121e 0x76647b81d510a6 0x214c0ec8e771061 0x243c46e88f703aa) (w 0x38dc46e41d590e6 0xec2258c1d503b3 0x184474145358302 0x3fc5f68c750d0e)) (q (w 0x39a41a783a71632 0x1a445c886e307da 0x12c44a681d913fa 0x1b8c1708af68ae3) (w 0x7644fd86911722 0x25520ecc4b10ae2 0x23dc19f834303aa 0x365c71b41d591ba)))) (q (q (q (w 0x237441888730252 0xe2439f8e2e8687 0xd0c41888dd0252 0x1efc715434390e6) (w 0xd0c42984b18302 0x399c46e883110e6 0x23dc0ea81d9121e 0x1dd20ecc8dd1c6e)) (q (w 0x14c1a1c5310952 0x173c2e8812d025e 0x26d44fa8b9b0b36 0x1d7437e87a7143e) (w 0x11544a481950762 0x248c2e18c03128e 0x21cc44d894d1296 0x60454f45718b5e))) (q (q (w 0x4bc02686ea8e7f 0x6045a581ef025a 0x1bf40e382cb0de2 0xe141d8875d0e36) (w 0x248c2038405070e 0x243c46e889b1296 0x214c39f81810b5e 0x13643988dd0ae2)) (q (w 0x4b409780510685 0x2e6c2cd85cf0ba2 0x287c0f681ef076a 0x1dbc4d587570f42) (w 0x2e6a0e3c1950ece 0x14402983b51456 0x7bc096812f0dd6 0x15fa028c19503da)))))) (q (q (q (q (q (w 0x1ebc2cd85cf0a22 0x14439089ab14c6 0x94c3bc89d312aa 0xe2c1c3858d0de2) (w 0x252c49183831482 0x11540a488dd1136 0x39e2029c90f032a 0x20344a9822f0a06)) (q (w 0x21c3788315062e 0x252c49181ef00a2 0x14618181951136 0xab418a848309e9) (w 0x1cf41298cd10f2a 0x12a43bd877d0846 0x173c2e880570a62 0x1ebc1da8b9b0b36))) (q (q (w 0x1c844d5875914c6 0x71c029840900a2 0x251c22a8949032a 0xf1c42985c31806) (w 0x248c02683c90796 0x237444d894d1296 0x16bc439890f05ce 0xf2429889d4809b)) (q (w 0x12a42cd83810b9e 0x1ebc7178cdf0812 0x71c6268a630df2 0x2ca439087231356) (w 0x11544a48195136a 0x248c2e18c03128e 0x16bc44d894d1296 0xf2c25840518712)))) (q (q (q (w 0x20c4094805110a6 0x23dc0ea81d9009a 0x397c439890f11ba 0x1b8a026c90f10e6) (w 0xdd41d840518d22 0xff40264053880a 0x26a46b384da809b 0x1361fa804c80af)) (q (w 0xeba0e3c4e116c1 0x76617581d586f6 0x17644e18c6b13ed 0xc5631e82508597) (w 0x7664e3875703b1 0x10c21a1c6010069 0xe1e3388a89098a 0x12a64a98a6d1c41))) (q (q (w 0x1bc40c6c18d1cad 0x13d60968e648963 0x254a288c6b111b9 0x18f4181830f1b96) (w 0x2544154862905d6 0x100a2b8c5d50bb2 0x30920ecc1d90ece 0x2e1c6e58a890a72)) (q (w 0x764181830f12a6 0x1a2c39989510552 0x253419f837514b2 0x1ccc1de43758d22) (w 0x12a463946f991ba 0x254c536880d170e 0x15c4181830f061a 0x1d6c3a18ac705d6))))) (q (q (q (q (w 0x1be44a882a9075e 0x1a444a788dd06ea 0x372c65888308ae3 0x1d9c4a98c0d170e) (w 0x7643ab8303061e 0xddc4a882a9075e 0x1a442b883750df2 0x230c46e88f7129a)) (q (w 0x7664a78949009a 0x38da1bac69b1571 0x14444fe88dd03b2 0x2e043e741d9921e) (w 0x25444188251044a 0x17542ec856f18ea 0x170c3078bb70d96 0x16bc2e28c030b8e))) (q (q (w 0x1a446d880510c7a 0x38dc4a78949129a 0xf2c42983c50d62 0x23dc48781d913fa) (w 0x76602688c311ba 0x7a42b8c3f710e5 0x1c6e1f28c5483d3 0x1a22399cb2b15a5)) (q (w 0x184453e473f869e 0x172a38dc3e90e36 0x15bc17885cf017e 0x1f3c3658a3f143e) (w 0xb74171860f0fa2 0x18f432b843104a2 0x36c42d784c50a76 0x1a2c2ea871b0dc6)))) (q (q (q (w 0x253c209894d14b2 0x2fe4a882a90d22 0x1c6c128863d1b61 0x2f7238dc6910baa) (w 0x1da6213842b0fe2 0x183c3bcc9e50dc5 0x28241a78bed07ca 0x1a1c3b480ff176e)) (q (w 0xebc3ad8ac70e36 0x1a44209894d067e 0x23dc6eb89510552 0x7523adc04d1186) (w 0x2fc38d87d10dfe 0x2544154875b14b2 0x14444a788dd1bae 0x134461894903b2))) (q (q (w 0x237471b89fd11ee 0x24c04786f283ab 0xc1c18582530ae2 0x252c49182f105d6) (w 0x23e20989531136 0x9843adc0ff069d 0x1da632b8a590d0e 0x1da23cac6970dc5)) (q (w 0x1444a884c50e36 0x23dc6eb86911b62 0x7541e2804d1186 0x253c4fe81d90826) (w 0x8d420a471b8a22 0xfdc4398129074a 0xbb41818311101a 0xdec05f41e983d2))))))) (q (q (q (q (q (q (w 0x23a3b4ce37067e 0xe041a7835901b6 0x195c1308753017e 0x7a46d88051098a) (w 0x1bfc4a48769076a 0x28fc37c89510552 0x237471b871b0fa2 0x27f4288841312a6)) (q (w 0x230c0ec81d5078a 0x1bca047c8f7009a 0x1d841e98189030a 0x15c205fc2530e5a) (w 0x2fc1e68e35032a 0xed4047826d04d6 0x195c37f82c30ed2 0x254426287d10552))) (q (q (w 0x1a446d880510e36 0x27f42098e370df2 0x226c4a589230a22 0x13446188dd11ee) (w 0xf140ec84011292 0x190c338404d83aa 0x2fe0948872811f 0xbb20eac541070d)) (q (w 0x120c72041d993de 0x2af40338d5c83d3 0x1e742bf43818c76 0xb7431b43878846) (w 0x194c63643d385a6 0x326a2b8c6710ce6 0x15c62b885018a02 0x22722bfc2a9075d)))) (q (q (q (w 0x1b82329c335065e 0x32a232bc36d06d2 0x1c6e4e98bed08ee 0x2fb402884771805) (w 0x140c569472d93a6 0x1d863ec86408ea7 0x1da630585030ce5 0x18b23cec69d1b69)) (q (w 0x25c4fa47bf959a 0x226e56682508fb3 0x230e18784a91019 0x79247bc4831595) (w 0x1834710494780f6 0x7c44f782f092ab 0x173c2ab8b749377 0x15545e6455796a6))) (q (q (w 0xf422abc5570aa2 0x22450b49d59bee 0x1936326863693df 0x27de17082d91b95) (w 0x23aa4f7c30d13dd 0x11a4fdc8e70c12 0x13a440b404788f6 0x2c92515cda51016)) (q (w 0x18442fe4a418306 0x2b2e3598bc6953f 0x1b342a084770b21 0xcd43394af78d9e) (w 0x21a2592c4ff0c2a 0x1cd441345cd8b9a 0xe3441547359566 0x4ac40f438d9566))))) (q (q (q (q (w 0x7c2095c54f0252 0x18241654b29812e 0x2d4e0088e088597 0x2dd634e839f0d9d) (w 0x396a5c0c691176d 0x32d43194bc78c92 0xf6c6504b85970a 0xddc1774bcd87be)) (q (w 0xa3c01a4c25952a 0x31b637d865c98ab 0xe541c883cf04a5 0xe4618789eb080e) (w 0xe5619783350fb5 0x26021e7c5b51481 0x26046c64a4194fe 0x32a632f891a9937))) (q (q (w 0x1ed43b88a8d080e 0xe2c4014cb18f76 0x185c3394d679036 0x2e0e1878b829b1b) (w 0x370a6cbc49d0c6d 0x2d7a6d2cb830f6e 0x370a3dbcdc30f6e 0x27aa400c4e91002)) (q (w 0x2e1a6fbcdc31442 0x39d46914e098d22 0x38d63948d229c57 0xe622abc1950aad) (w 0x62c42843998eaa 0x1d9c6124755926a 0x309639289ab0e86 0x1d7420382e90765)))) (q (q (q (w 0x1a9c4314e578ede 0x18243694e5b9096 0x399e03d81e09ccb 0x39a6004800b0379) (w 0x2352172c3c505c9 0x192c5ee4e6b832a 0x39c603e81dc9cdb 0x77a733c3ef1ccd)) (q (w 0xfc2739c11707da 0x264a73ac6df06e2 0xde47184ab7956e 0xdfc3804e7786ee) (w 0x183433947018ece 0x4ce38781329cf3 0x26ac3ac876700a5 0xfbc6d840538e42))) (q (q (w 0xcd44aa470f8c96 0x6940d088a492ab 0x39f603880d09cf7 0x1fea73fcdc311d5) (w 0x37a2740c21f044e 0x166a6f4c6b10d5a 0x1d02242c59d090a 0x9a417585d50f7e)) (q (w 0xe7c34a86ce8f7f 0x15042a481729d07 0x190c2398dba9d0b 0x772743cdab011e) (w 0x14444a74e89934e 0x4c3cf45119596 0x1b324a7c011001a 0x21f2565c3a70c22)))))) (q (q (q (q (q (w 0x1e1a745c8850d46 0x3a36008800d0026 0x2822747c21f10a1 0x3fe343868901fe) (w 0x1f6a50cca19109d 0x1a543664e9187be 0x3a56104884e9d27 0x213a5cbc2a9172d)) (q (w 0x193c5b04e978b6a 0x3a6e2da8b409d33 0x1f3615487cd1735 0x121e0c984870b3d) (w 0xa6c74ec2d316a5 0x440098e109d3f 0x239a708cce1001a 0x3a8e3568ea18d52))) (q (q (w 0x1b1e75186c711d9 0x3a6c1048e350f51 0x2f12753c0971d4b 0x37c25e2c4830306) (w 0x336a754c3e907ca 0x1d446914eab8d4e 0x1a9c46f4d238b6a 0x18447544ead92ca)) (q (w 0x82410987fa9d5f 0xfa41f28cda9d63 0x9841f28db49d67 0x381670288809d6b) (w 0x263a730c7db1cc1 0x1ff275bc9050552 0x21aa694ceb11a52 0x2412758c8f5012e)))) (q (q (q (w 0x8245a54805900a 0x37a66f488689d73 0x242275dc6a71035 0x3afe46a8ebd8d4e) (w 0x952760c20510ad 0x89448d4ec3893a 0x83c4154ec5907e 0x89440f4ec7842a)) (q (w 0x1a9c4cb4ec9842a 0x1ac441d4ecb91d6 0xfb46ca4ecd904e 0x4c6f88e609d9f) (w 0x4400688a09cc3 0x82440e4ed18026 0x8644224ed3841e 0x3a32769ced3103e))) (q (q (w 0x654484497d92fa 0x25747684e8d92ca 0x207411187fa9da3 0x88c40f47fb9aca) (w 0x83c3fc4d658426 0xbba6b2cd650ffa 0x8644284ed58622 0x86442f4ed7905e)) (q (w 0x152408e4ed9907e 0x105276dc1db03c2 0x2962119c2330656 0x18642c84edd8fb6) (w 0x3b7e5f689d319c6 0x1b2770c6430c69 0xf9c1194ee38972 0x1c3425d86708467))))) (q (q (q (q (w 0x334c2b54ee59092 0x3ba621585929dcf 0x20623b9c3e70ee5 0x3422775c94309d6) (w 0x35a47734eed812e 0x126c65c4ee7888e 0x3044729870c9973 0x334c4ee8ddd1762)) (q (w 0x17bc2238d691956 0x17bc7734e53988a 0x3bbe25d85aa9dcf 0x265a778c5e90bed) (w 0x13ac6d44ef38d42 0x14f46074da98f5e 0x15aa77ac4471762 0xaec31d4ef7888e))) (q (q (w 0x440068df29df3 0x32fe1f48cbe9be7 0x159c2b6846b0b25 0x3bf622389e29df7) (w 0x23e277fc44317a1 0x364434f4da79b4e 0x12ec4544ac19582 0x3c06274882e9b23)) (q (w 0x1052781c2dd0679 0x23e2782c2310ee6 0x352783c84d0306 0x91431d4f098176) (w 0x253e42c894e9e17 0x254a786c6a312e9 0x388a787c9890d5e 0x3c4629081ad14fe)))) (q (q (q (w 0x122789c6a31325 0x3c5606780d508ea 0x3c5e40d808d1289 0x330a6f6c2a11bd9) (w 0xb9c4d04cc38162 0x356609d8d589343 0x27f2714c5e91c51 0x178c61746f98df2)) (q (w 0x18fe2f2863e985f 0x38ca4f7c21113dd 0x8145e24e338422 0x1d862f28760840b) (w 0x7522b8c2630ae1 0xcbc2b841d5974a 0xf3e10483ce8ae3 0x13425e2c2091a45))) (q (q (w 0x109c2854d2389d6 0x335e0c58cd68a17 0xaa475b83111029 0x3ade1f18ca0902b) (w 0x21da78cc2031695 0x34a6694880f1d82 0x2f42760c20310ad 0xa8c1d94bd18866)) (q (w 0x18dc17a84da9e37 0xec45e08b6c85eb 0x394a78ec7570f42 0x32ac6ad8ee7052a) (w 0x3b9e29085a69ca7 0x9c2619cc330861 0x1c2c3a487390002 0x17941284001847e)))))))))) (q (q (q (q (q (w 0xd5c14080010bc2 0x2e5c1d982f10592 0x1d0c000c2a913fe 0x1c843928759159a) (w 0xcfc5cb423f832a 0x17ac3ed868884e3 0xa0665f86e11be2 0x25ca1abc5b512c9)) (q (w 0x30c22f0c96b0d46 0x62c2da8dc31452 0x1ce60c58c308bcb 0x1d2604b823f0fb1) (w 0x21b278fc213160d 0x201a790cec71d92 0x8944144f238446 0x13a46d64f2591e2))) (q (q (w 0x1b9e31e86e69e4f 0x3ca621e8a2f0861 0x27aa795c6a3122d 0x2f6c3304f2d8ee2) (w 0x30e604e8c3897b7 0x2f6c3dd86bd1e59 0x27aa35ec30f0ba6 0x1aec35f86610df6)) (q (w 0x3c8c4154f2d861e 0x43c11781709e47 0x3a5674a886c9e5f 0x42798c6a31311) (w 0x146c3454f338082 0x3cde11781da9e6b 0x211274bce971221 0x3a5674a821f042a)))) (q (q (q (w 0x3ce6486821510e1 0x21f279dc5c30b51 0x243279ec917042a 0x3cfe48c89111afe) (w 0x2aae0ba8aab02e1 0x3d0644982150ec9 0x78a7a1c04301a1 0x14e45da436586ca)) (q (w 0x332a5dac52d084e 0x2ed46a04ccb80d6 0x1fbe3f78430976b 0x35061248245157d) (w 0x109421684bb15d5 0x3b82216c8a909ae 0x307a7a2cabf05aa 0x2ae426b4c1f8dba))) (q (q (w 0x3d261fe80069e8f 0x1a327a5c36907e1 0x1fe27a6c0fb01fa 0x1e7a3fcc227044a) (w 0x14e42184f4f843e 0x213c10e88069ea3 0x85448a421d9d02 0x34e458a4e8190f6)) (q (w 0xad43264f53892e 0x353c2968aee856b 0x1a5c79a464d8016 0x3cd603284dc9a9f) (w 0x169a7aac5610b59 0x17ac3354f578926 0x6cc2d54f598bd2 0x3bc46694f5b8926))))) (q (q (q (q (w 0x34c41248d5a99a7 0x2b1263fc44718fe 0x3d5c5974ac58a46 0x3d5e154862c9de3) (w 0x2d3205fc12b017d 0x126c63f412b8242 0x9e27aec9df0e1a 0x11f454282f7004e)) (q (w 0x9e30586730bfa 0x3d7e38684b91091 0x1baa7b0cccb0579 0x2cba0c2c1850312) (w 0x7fa0c4c42b0a3e 0x4fc5c64f638152 0x90c12a8c44971b 0x31060d68c40988b))) (q (q (w 0x1a226afcd5f1335 0x3d963678b1915f2 0x99412f83a9150d 0x200c6bd88ea9ecf) (w 0x18246394f6991b6 0x3dae234856298e7 0x100a3c1c1ad0f05 0xe3446b44038df6)) (q (w 0x245c70f88d6871b 0x15aa70fc86d1b16 0x166a017c02f0056 0x1a8c49e4f6d832a) (w 0x1e8c7b64f6f928a 0x1ac448b4f71936a 0x1a9c4c94f7391ae 0x275c43b4f7591d2)))) (q (w 0x23844b688351c02 0x24d470c880a93af 0x386649b8871127e 0x359441a820b10ed) (w 0x417 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,33069976172687890742095584226902422332824149508110),(2,297137347494770285183347638311),(3,1425454),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(13,411078048925814595148352666896638757109794),(17,515043509127709532471063355532),(19,8892371093803142553798),(23,118761685377159),(26,1044962122310992040),(35,1049431081818857606),(38,14362820694),(40,136905506914492),(41,86742825904327642453377050),(43,8855432564711244300430),(46,6494024117452704669832),(55,12953460790),(63,7564029863616033464461),(71,132506923434160),(80,1040445877024596103),(91,927837191354318991),(92,1094492921246490777),(95,963857191876878359),(100,125358889902268),(102,120960306487484),(112,58654213782778251633642296189116481565),(116,1271288134118283426971757827006145081196797986),(117,1094504467595583690),(118,127242468005662085500534803),(119,8117414157133615882380),(127,1099011914909302969),(130,1121528809910419486),(134,212523165492200682788326650029407069528578917757329434),(148,117657944973335),(149,1040449725517127703),(153,118477903405421912725274630),(154,716156463526002742),(168,716158662817660982),(190,123615100178952994481725446),(191,1012654900665982928595003260938),(194,117570471193471488559898630),(195,1121528814205796553),(196,8966171583096624423118),(198,117570471193471488694116358),(219,981886983952629915),(220,7822338331537795268742),(221,981886983818403975),(227,1121528814205984849),(234,1085489020795486384),(236,1292559484488859662),(244,264946977058585754074440089626),(245,240188175866838093827227697166),(258,34156102417216046910119953),(261,86871620321313),(270,864776900026572833),(281,869295894763380881),(287,47688366808428672603897123629693132814),(288,194621209362531),(289,91819019944070),(290,94018043199622),(291,98416089710726),(292,124804368777350),(296,13355929156955920621615),(297,14905419600110310195234),(298,92918531571846),(299,95117554827398),(300,99515601338502),(307,16242262243),(312,94907281256061970101428255),(316,95668787273862),(317,38219199569457789008807764962986541190),(318,126455515504774),(320,73753441172564230421250216),(322,896308694488260742),(341,2170465435547780508135207559380998),(342,10994736874783114616842),(344,614090803705735664516096958635),(346,1058458625931436205),(347,1062978718233223343),(350,837765199746654346),(351,1053944579064430763),(352,1053937981860438154),(357,616567590700050082071458734254),(360,18112759891526742782501742838389424141),(365,65288783476248604570755208),(370,8707655931444491026493),(378,71335294263840300300902575),(380,11879637135),(386,117269494144196338226946082),(394,13356510121307851415599),(417,1040455770414841961),(419,1094503917571219657),(423,102266662445202),(424,133053390684339),(427,9150566911255912357917),(429,35737752051741),(431,128150416794022560659816468),(434,66497856869826268782346380),(435,1094498968963571893),(441,29319845686888028321480733),(442,9187582063122516156623),(448,71032804635591001771688075),(451,2434136767347830231678982132613144),(454,1116998270905221177),(456,67132504457827065467285634022837059613),(458,8892357563211104788625),(460,118479157797546218477649944),(478,136905507037410),(487,3579078226246335963158),(489,129206173704365),(513,1661864000654606384),(518,75263159357832243644145800),(519,9187568539678377894089),(520,119311374590104),(521,16712081601),(528,133605831139541),(529,14499591248083033849922),(534,614091105900292572028834799814),(539,12322888959833724805134),(541,12027736550504451858438),(544,936862535436583047),(551,8560329705974331457736),(553,8966090515553747280019),(561,869293696008462390),(563,124523196739434889154707464),(578,57491443542417847953778846112267059206),(579,12765628834200420605963),(580,827043686533867342118183862342),(596,616558824733213519332892262486),(600,16616688732437931716369072554770653190),(602,130307833077937),(634,117570471175457090184601610),(640,1085492868750647441),(644,131955422773392),(645,117112015798416),(648,1884374),(651,12470512451469814947858),(661,1089992620221554834),(666,11584825526706189361181),(683,29319845736439718850330655),(690,68916704763853643288092819),(696,1121528812594897041),(698,8597218685024632193230),(703,11585037196439035723823),(711,119861331779735),(732,247616118703174372530829410332),(742,927828388281180175),(747,118211795427475),(749,15705358563),(750,16242229475),(751,133055739748507),(752,16644882528),(754,279806791223248854758038175773),(771,13282196222757367775272),(781,1117024664621465768),(782,1080992019110232232),(783,1117020816129196200),(784,1117024664621220008),(789,32644945066125572801159182),(794,8707921672960638042284),(796,129207784546474),(799,32947139713123221101887532),(800,1639371844329504812),(806,8929206034605582499975),(809,8892294512816187121750),(811,15839207605),(819,111611974123661),(826,8892393620597372297385),(847,1117027414004367540),(858,14352107383980324208694),(862,299615645240530850851462701088),(864,1020099166546597742856454406176),(867,1982694),(883,134155184078957),(884,1099008064873668765),(885,14351864145614343323654),(886,8486466158039661658246),(887,14499438098204019736582),(888,14315123789751604543522),(889,14942159955973048975366),(890,15089733908562725388294),(891,15089887040847405711394),(892,133606435110998),(893,3023169),(894,3514655),(895,3547451),(896,11843057419692470886414),(897,3350793),(898,121510732152860),(899,3514641),(900,106108710928407),(901,14499591230488700059682),(902,1040449725382910154),(903,1121529913650028701),(904,3449113),(905,3514649),(906,3547417),(908,3416349),(909,9187573055373639614641),(910,3547421),(911,3023135),(915,1121530462063755417),(916,3547423),(917,14647165183078376472610),(918,9187573048773751275677),(919,15053083658781287170102),(920,3187015),(921,1085497268072161446),(922,136349642924089),(923,3219811),(924,104576031414278396255363101),(925,1121523315976298665),(927,9003105606937009881234),(929,3481903),(931,34155991687194967395319822),(932,18943669410329915909079727572120764447),(933,1094503917570736158),(934,3252579),(935,1876188),(936,1292586425543950368),(937,1085497268072161425),(938,8043708243427744768027),(939,3383611),(940,3416379),(941,116010960453811),(943,129207784136843),(944,33853944681719847509622818),(945,3350845),(946,711649014735487006),(948,1085494517279621265),(952,3547457),(953,8412584596254762442891),(954,2028448957264014187361744988487686),(955,3318087),(956,1099003668102447292),(957,14942313105852063088706),(958,15052993570294320398402),(959,1035908187906162790),(961,73148092476746912555384946),(963,1080944184179867760),(964,3187019),(965,3023183),(967,3481935),(968,3514703),(970,133605428469948),(971,282280555275775397087943393298),(972,869295894964732061),(974,9187559541273404022956),(975,702641815480746012),(976,3383643),(977,2842911),(979,3514715),(981,62871706699349633019265160),(982,1116972981198831736),(984,12416606363),(987,34156139369260889183739936),(988,1053941280395296874),(990,3579064710499651502097),(991,68612701957576669935296554),(992,105563720646689),(996,267427390867211971266286649376),(997,2973999),(998,264948790484262715057731133471),(1004,86441553765684210439553055),(1005,1026919683100868776),(1007,134156593750236),(1008,11806208973589243494429),(1009,932325396946477086),(1011,1085489020191482032),(1012,34156139261156903793066016),(1013,1085496718115152076),(1014,3449209),(1015,74962293182703809685225672),(1016,133605831188693),(1017,133605831123122),(1018,24181431311140196295327758),(1019,3383659),(1020,684626314707607585),(1021,702645114417979425),(1023,23879015370781403396653070),(1024,34155991763780352463994912),(1026,8855274904080005603375),(1034,594281947880267333963476230187),(1041,684627416971264024),(1059,63169953139549035506647062),(1060,70730683825120790760251596),(1074,34155991763778151360233489),(1075,8412683683694915084441),(1084,8043492043707663343646),(1091,16376365229),(1092,1445708812606111776),(1094,80273610948662),(1096,837749804301860922),(1097,864771402066083904),(1100,927840490828922958),(1101,15385071005063971299375),(1102,963869287847886934),(1104,981864992377716826),(1106,80273610948704),(1107,58337054090517623562469515),(1108,8634058125577939419334),(1109,1026942225236975816),(1111,1099010266179010764),(1113,9187573055923462799573),(1115,8966158070098450620623),(1117,5903674262249538740366),(1118,103916332540050),(1121,41376562317021060765335333297044447248),(1122,1562782060006162458),(1123,972895731106570441),(1124,8966104026902922125513),(1125,1085487371528036553),(1126,1058459725644046478),(1127,136903694680245),(1147,109411771653779054783848495),(1187,66497856833787026402869393),(1191,810742502202245148),(1194,1085494517682217105),(1195,12765583798204147130397),(1214,1080962878159519856),(1221,100953939941839588544659470),(1222,2031846),(1229,1094495120471548102),(1230,783705507583754289),(1231,1639370194860736556),(1232,1080969473349263407),(1233,12322934001327489499206),(1234,100954456603859264345817158),(1235,125359158403281),(1236,113813011112078),(1237,3383583),(1238,2629919),(1239,1445673074652561430),(1240,8080646800016091431062),(1241,1292568831210160160),(1242,10551947470165694996502),(1243,6420237140058287759494),(1244,9187564043225576104141),(1245,14206428078128464511811598),(1246,1589806406348177440),(1247,1292568830941724704),(1248,837722313356206107),(1249,1094503917638443206),(1250,1026940026482163865),(1251,3383599),(1252,12986944725439260139551),(1253,2892063),(1254,279803768724178316658479456278),(1255,2892091),(1256,8855148803293056737310),(1257,136905506881720),(1258,247606446115881701997610811420),(1259,38884340952081439710282822680394031136),(1260,19647258394225192691040270),(1261,1058466873409683663),(1262,74962256293719262832951494),(1263,972895730972352647),(1264,1026940026280878283),(1265,8412692695292820635790),(1266,125359158419656),(1267,1026937277300465809),(1268,8412670174545636294795),(1269,11806425149669892284448),(1270,8855419025868775497821),(1271,2398346971400487747601),(1272,12987016787981636935697),(1273,8412683683694915035271),(1274,10551947470165694996494),(1275,1121528813870096557),(1276,2031703),(1277,1121524407836917814),(1278,2031830),(1279,11142315338119512449038),(1280,133606502260949),(1281,1094477525801844870),(1282,118211527385238),(1283,10551974489564368805902),(1284,102266997989522),(1285,16375980203),(1286,19647258443765338347929626),(1287,132506923630800),(1288,8117436675131752792204),(1289,8523422700980246069390),(1290,136905506832562),(1291,19647258394216945615552526),(1292,864795036599402524),(1293,1121530463808848073),(1294,4464548965583463874585),(1295,3514721),(1296,2892097),(1297,1445708812874547232),(1298,29319845686888028388589600),(1299,24181431311148993462222862),(1300,2892123),(1301,1080977169931051089),(1302,2580767),(1303,120410416455834),(1304,1589806406616612896),(1305,19647110820272602746191886),(1306,125906967806108),(1307,16644685902),(1308,129207381893308),(1309,14362869824),(1310,14362591262),(1311,3547439),(1312,15369650290),(1313,1026941125658230984),(1314,1089990971021205705),(1315,977399323082367033),(1316,16644751456),(1317,14315123807345938333762),(1318,1876156),(1319,16644292638),(1320,16309330098),(1321,16644571200),(1322,16643784759),(1323,2031712),(1324,136905506963634),(1325,1121514518809747640),(1326,19647258394225192422604814),(1327,3383631),(1328,2892111),(1329,3416411),(1330,968388282987126926),(1331,136905507012824),(1332,2744607),(1333,24181431293125797785845777),(1334,9187528005075795230806),(1335,132504909906065),(1336,1085494517078286505),(1337,121508719665298),(1338,62871780463815627174445190),(1339,990912328639307915),(1340,8929061886975671803965),(1341,19647110820264355939139598),(1342,9187577554575019221164),(1343,16309330130),(1344,14508844000472858901004302),(1345,1914091971287842864),(1346,132505111175335),(1347,16711983288),(1348,132505715417264),(1349,8855414550312466382990),(1350,3481969),(1351,129206173802669),(1352,131955691233424),(1353,1040445877024571527),(1354,11806208971939372072977),(1355,8634062630277010899082),(1356,7084382987553988771984),(1357,65289669010057027776749704),(1358,1855518784631537696),(1359,1121523314097201318),(1360,19647258443769736931311642),(1361,136905573728361),(1362,2028404384168011861222355525255174),(1363,136905037152437),(1364,11142315338119445266446),(1365,455612715245090992391564951686),(1366,936862532081139847),(1367,986375739971518560),(1368,9187577556774378307793),(1369,1116976274834137143),(1370,1418669620776599584),(1371,9150639005139001606187),(1372,1085492868750647503),(1373,1058466322848465038),(1374,129207784038539),(1375,132506923581610),(1376,9150688575523980214422),(1377,14765433011),(1378,990912328974688403),(1379,3481963),(1380,15839494325),(1381,1121530463137374361),(1382,3416427),(1383,1630433372470599754),(1384,14764843069),(1385,1085497268072218825),(1386,1058466323049865370),(1387,136903493386397),(1388,1080959577744744497),(1389,91282533492991351870316558),(1390,1040445877025054862),(1391,1094495120404332698),(1392,1040449725315760270),(1393,118211594215559),(1394,1026942225639637192),(1395,8412710711340798976150),(1396,1085485721589465289),(1397,74962293209726508034818248),(1398,1121528264047395029),(1399,968389382498336903),(1400,69823878784448976383066262),(1401,75264635255001721095913624),(1402,68916926151810173283926151),(1403,9187577548526832779416),(1404,864792845294567576),(1405,75264635363109006095352008),(1406,15839494205),(1407,15839469781),(1408,990912329109119178),(1409,977398780709625990),(1410,29319845722916825407553568),(1411,12987016787981636993041),(1412,932353984919879819),(1413,1058460275534569670),(1414,1094495120471548054),(1415,129207314784410),(1416,10551785325185745502233),(1417,1094498968963555482),(1418,1058466322915647686),(1419,1121530462063894697),(1420,136905573990569),(1421,118211594494102),(1422,783705503623798799),(1423,8154384215269987958920),(1424,133605428265141),(1425,62871226962395530910769183),(1426,1121528812259319953),(1427,120410617782426),(1428,10551893420373096783894),(1429,127007620407462),(1430,1099011915513651410),(1431,8634067138824709456076),(1432,72846340947973834312122568),(1433,1085497268072095913),(1434,34155733486843123370377230),(1435,109412682498185),(1436,1121515067826962569),(1437,1121528813870252208),(1438,129207314784443),(1439,12986944727638752886807),(1440,104576031414278396255133725),(1441,32342381650910976496230442),(1442,1292586425275514912),(1443,29319698112917294823981070),(1444,1121523315305357481),(1445,10551803340134145040406),(1446,1040449725517127830),(1447,114363102093451),(1448,1562802403186245664),(1449,1026919682631098536),(1450,900821639964467334),(1451,129207784661197),(1452,1589814654229102662),(1453,29319698112943136233275424),(1454,29319698112917294823981078),(1455,13577312604388730871887),(1456,1121528814205984976),(1457,12987052816778052313120),(1458,9187564037178396377293),(1459,1121530461929537689),(1460,118211594018951),(1461,55616491349509745386070151),(1462,12765561280206010277917),(1463,837756402579759239),(1464,130306826453197),(1465,9187577559523492823249),(1466,136903694655641),(1467,118761685926023),(1468,114363102478471),(1469,1508768004824694864),(1470,8486475169637500305608),(1471,1121528812326559913),(1472,9187573047676253159636),(1473,111225344855148633803726895),(1474,8670996659617572446408),(1475,1121530463808970968),(1476,1562802403186180128),(1477,1121523315976634537),(1478,1094493471136538771),(1479,136905506963666),(1480,136905507045596),(1481,614091710584585833374241325254),(1482,129758143275051),(1483,94904624852840169098043423),(1484,1053944571010342955),(1485,12765561280205473407007),(1486,29319845686895725909377038),(1487,240188175867049786649616834577),(1488,1058466323049701515),(1489,8671001163217602461900),(1490,16175112368),(1491,8707921672962785788108),(1492,9187573053174482428104),(1493,596756922519140291203741106320),(1494,129758144512075),(1495,10551893412126692425745),(1496,1040450275608510671),(1497,96718234826095207838384153),(1498,599232500292500697545736077446),(1499,9003105606939157643476),(1500,133597307232307),(1501,1053937981860438159),(1502,1026942225639629000),(1503,29319845722916825407553565),(1504,134156726722611),(1505,127006881423399),(1506,3579078221848289452046),(1507,129206509478058),(1508,1950094376806318112),(1509,1121530463137759433),(1510,103916399558752),(1511,134155184070813),(1512,118761684787223),(1513,91819019985034),(1514,8892389113699881304268),(1515,116009685147786),(1516,16644694215),(1517,34155991763778153507848224),(1518,75264487762133718606119112),(1519,120960977551387),(1520,1022604971449958754996294475818),(1521,9187541523578440220872),(1522,34155991687204313848217632),(1523,132506923532469),(1524,1117025764669882573),(1525,544757697290793403921059741836),(1526,136905507012792),(1527,118761684885575),(1528,8377170021389043374715695199281226),(1529,7160225445169943149278860122120266),(1530,1062978719844114637),(1531,34156139369260888915304480),(1532,12765628834750780817487),(1533,827042477460455760500823244872),(1534,16617053865335653605904364094353457167),(1535,1040445326933483655),(1536,972895731106177177),(1537,125359158263965),(1538,9187573048775831920855),(1539,70427898814747242860322966),(1540,1094495670428213395),(1541,53199119357155448965939336),(1542,11806353092076122865689),(1543,8929206035155875692742),(1544,8929264583050610270409),(1545,1085494518957662409),(1546,1121523315976626377),(1547,1040450275608436886),(1548,8412710713540157784214),(1549,8966203116541158547657),(1550,1085496717242679497),(1551,8892357585753777610928),(1552,9150301215920327696438),(1553,1085495067505336465),(1554,710597229623735062247021617166),(1555,1044962121573015718),(1556,133605830860978),(1557,8892398117600668303566),(1558,1089990971155439762),(1559,297137347494716228791800496162),(1560,12765628834750780792858),(1561,69823878770938177635631308),(1562,1445708812874612768),(1563,7084252339176946802713),(1564,1058460275534078091),(1565,851282595832750218),(1566,8523422704279586791623),(1567,8966104026352293486731),(1568,1058466873409265803),(1569,127008761258150),(1570,74962256293718157952106630),(1571,29319845722916825340444701),(1572,73450951463264434129682638),(1573,1040450275608019079),(1574,29319845686869884500394006),(1575,132506923507913),(1576,133605830910133),(1577,8929215044004330766538),(1578,8560329705971848167591),(1579,120960977158219),(1580,1441253589946695712),(1581,1026942225773822109),(1582,1040450275608092807),(1583,11806208973588706623517),(1584,134156593627341),(1585,1585386372356243488),(1586,1121523315238314134),(1587,1121529911972421813),(1588,9187523510829668040878),(1589,1085496717980852429),(1590,1445717610041507888),(1591,1121521666105204940),(1592,1121523315976560841),(1593,75264524642109967430238414),(1594,1121521666105114777),(1595,129207381868717),(1596,8670996656319037505724),(1597,1121523865061171353),(1598,14905509701243808317480),(1599,8523368657784717525126),(1600,9187564043226314375342),(1601,101716503879814),(1602,616564265785070719723181252782),(1603,136903963140277),(1604,129757137445021),(1605,129207381631133),(1606,1121528814138753193),(1607,1094503917571096746),(1608,1026942225304133832),(1609,579421832554398342737652990090),(1610,120960037912749),(1611,62127843434550),(1612,968389380283891879),(1613,1089970077414260850),(1614,75264598451599862023159995),(1615,73450582456301171074187318),(1616,98967590600800),(1617,75264598474123358255087816),(1618,75264598474123358187970760),(1619,8412683685340961161351),(1620,111230030706451772110012464),(1621,1044962122311327951),(1622,1121523863249158325),(1623,1058466323519676623),(1624,874058210368691508877979942944),(1625,8929215044004330725581),(1626,8670996651920655474888),(1627,927820695659610193),(1628,1058459725174284427),(1629,1103507267192979656),(1630,1040449725315375251),(1631,134156190752941),(1632,981843547941068854),(1633,932341339932188702),(1634,8412701696994047139994),(1635,1085496717578248403),(1636,8929206035155875651785),(1637,114363102224523),(1638,95668787273871),(1639,995415378108162204),(1640,123616834470152191827386402),(1641,9150666051479267909830),(1642,1121523315305160857),(1643,29319808829438023770046493),(1644,1067478470241165512),(1645,1116991675178483832),(1646,29319808829428677921341469),(1647,11806208973589042167833),(1648,98967590600758),(1649,133605831155925),(1650,1080977166776803382),(1651,8671005660219421343883),(1652,11744493598),(1653,702614871807893535),(1654,10670751790),(1655,1094503917571219669),(1656,1085495617865294033),(1657,932356186829086859),(1658,981904030141407378),(1659,8670996654669232472118),(1660,120960977551507),(1661,134155184021661),(1662,12952453150),(1663,4295409694),(1664,53329938096145),(1665,936862535235526815),(1666,70730204160228680669446282),(1667,29319845736440270149992480),(1668,34155733468823776722681870),(1669,86865042743321),(1670,62871485144761566481203340),(1671,869298643206905910),(1672,70427603630808318149271692),(1673,14765400237),(1674,932325396946477110),(1675,927828394320977935),(1676,1121529913046163637),(1677,132505111339181),(1678,5866708692315268587574),(1679,7674777865008324853814),(1680,869296444452053046),(1681,12322861933837510909966),(1682,8523422699330979070151),(1683,69823878784447326914666650),(1684,86871888756769),(1685,968388282986668167),(1686,1026941125658214554),(1687,1085481323207401670),(1688,972895730300936330),(1689,941365585442832528),(1690,7932816107058786025568),(1691,98416425255046),(1692,8412701700842472407194),(1693,1094498968695120058),(1694,1094498968359354514),(1695,8486470663288824971407),(1696,1085496712611577990),(1697,1094498968963571890),(1698,16616688737389691836617105506075492358),(1699,8966135553749580988562),(1700,8043748777478558138458),(1701,1040455772025503878),(1702,8043465016613079097377),(1703,133605092925618),(1704,8412701704141543784598),(1705,8523413693780588871814),(1706,10671095872),(1707,1040450824424702118),(1708,968361341193633816),(1709,1040455773166624934),(1710,8412701699742960402574),(1711,601708682971479263127449272524),(1712,8523413693780991524998),(1713,1098998170074448028),(1715,1116971876787626000),(1716,125908511481958),(1717,1044962121573064870),(1718,128107534688406),(1719,127008760782983),(1720,120410080534685),(1721,117657945956491),(1722,126450280030247),(1723,1121528813870399654),(1724,1040450824827379878),(1725,13577312602188029632529),(1726,62871706577752443885592712),(1727,12765628834200420999194),(1728,14631485530),(1729,13355924648408021327914),(1730,12322934001327489499150),(1731,911186135677808726171221499951),(1732,1121530461661241528),(1733,7600923336362504347663),(1734,1085481872895901865),(1735,15839232093),(1736,71637488870292356540752070),(1737,810742502202261534),(1738,864790096045736000),(1739,1062978719373934731),(1740,1116998273120755879),(1741,1094503917571063974),(1742,1094503917638443174),(1743,995415378779332754),(1744,65289410570967669760229511),(1745,129207784399021),(1746,279807093454708262015361998880),(1747,981886983817895994),(1748,13023838208638473871374),(1749,132506923630768),(1750,12322906976431257542726),(1751,12322906976431257542670),(1752,136905507045564),(1753,435806883542358030672054009992),(1754,1099010266178748588),(1755,7969961829221736317074),(1756,130307765969102),(1757,1062974870412394684),(1758,1058466873409249419),(1759,1085497268139139241),(1760,711653963477475462),(1761,12987016787981905813536),(1762,65289410570967669760229521),(1763,65289410719586457463455889),(1764,9187573053174750937297),(1765,1121528814205984944),(1766,7490215850328657715346),(1767,136905036882101),(1768,10604142622),(1769,75264044968212307621019794),(1770,16241639454),(1771,136905507037415),(1772,2842927),(1773,1058466322915647630),(1774,1117024664621293736),(1775,15828256725347812728861),(1776,7121294485151041167390),(1777,66497856829283426775498896),(1778,8892199937224012447774),(1779,9187347845151808798750),(1780,15771877406),(1781,8634058125027780444298),(1782,128103306305670),(1783,133605428207773),(1784,124806650757288),(1785,1026919682631073959),(1786,8929151952371149840465),(1787,279803768724178326555694850080),(1788,1099011914909573335),(1789,1094495120471548039),(1790,8412710711340798935190),(1791,8634121186418619629703),(1792,981897975645864011),(1793,136903225057464),(1794,8855148803289835233310),(1795,810742502202212376),(1796,1121529914053157080),(1797,981870484633411611),(1798,711654509138894875),(1799,264946977058585753522872246294),(1800,1089996466230231208),(1801,86446239585456102966550542),(1802,9187564043226314031272),(1803,1035908187906162743),(1804,4746623651377128834845438789419055),(1805,12987052816778924785689),(1806,1035926881885814886),(1807,4665464298170338575067386424328214),(1808,1085495067438088337),(1809,8966144560948835467414),(1810,1094502817254269129),(1811,1094495120404390089),(1812,1094502817254269082),(1813,264946977058585738679398146062),(1814,11806425149670160719904),(1815,11806208974138932191257),(1816,23878056036510077672480790),(1817,2398328957001978265617),(1818,15975290212992829071374),(1819,16242098231),(1820,16711983320),(1821,8855301948225745174700),(1822,4868293345967603203088656224075916),(1823,972895731106341011),(1824,27808651491857247890653210),(1825,8744693534779314937998),(1826,6936696433977169379421),(1827,10551749296938616569873),(1828,7895918079570966880271),(1829,15975317252734481530905),(1830,1094495670428459155),(1831,1058466873409659027),(1832,2069018727022511956627962493747206),(1833,74962330121229603585056975),(1834,1058466322915647623),(1835,1059696320886729280101571313679),(1836,1121530463808970936),(1837,16644276252),(1838,1085496716705767594),(1839,963817603619627039),(1840,73450656238788712510881960),(1841,1121529912375124149),(1842,1121528813870317752),(1843,8117346603139205382289),(1844,981886983952621703),(1845,837719562094108699),(1846,616566683858079887263585075373),(1847,16443662550),(1848,66498483964537087903039633),(1849,8117382631936224346265),(1850,71334740789450598297993372),(1851,23878388113937700028153887),(1852,1085494517749383337),(1853,842259452384034912),(1854,62870046285209169762017416),(1855,106394327000142494650777632),(1856,1031429878388105249),(1857,1121529912375025817),(1858,8154420235271450837128),(1859,1085496718114914480),(1860,564566249851307184059699069068),(1861,136354878177310),(1862,9150566947541339070491),(1863,7600761173241754034209),(1864,8412566580757546819752),(1865,1121529913448792245),(1866,864778000343506977),(1867,8043645193034236928064),(1868,1121528813870252237),(1869,104576031436796394391986205),(1870,1026919682966642856),(1871,1049464069583937707),(1872,15435980854),(1873,1884275),(1874,32342344752912628957028366),(1875,32342344752912630030786589),(1876,124807523311784),(1877,1116991675178483767),(1878,16644784218),(1879,9187528014429362331837),(1880,7600896314764337471503),(1881,1116998823144915064),(1882,1099010266178789557),(1883,7121294487350735511648),(1884,10551974491763392094230),(1885,136349105971216),(1886,136351924568119),(1887,16644522042),(1888,702614320642777113),(1889,8670956114573656211590),(1890,8855301930079440609313),(1891,864774697848676383),(1892,711652310518341665),(1893,16644964464),(1894,15436283928),(1895,7084400999203316408384),(1896,981883686357368922),(1897,711654513232846881),(1898,11142342353119535570958),(1899,7600761203479598972961),(1900,8855139800492855271457),(1901,465519862336850895076083253388),(1902,75264598415575460902961320),(1903,75264598406561664846864536),(1904,8892389113697733558444),(1905,66800715464475091397607563),(1906,596757829619378413292138127536),(1907,1094495670428688586),(1908,1117012018358452376),(1909,8929151952371149709393),(1910,279803768576604378913216659487),(1911,1067474072664383642),(1912,8634067138824709456011),(1913,136355548913776),(1914,74055635715979087561023695),(1915,1040450275608486038),(1916,1058470170803527819),(1917,9150553451042148909206),(1918,69823878775441777262977166),(1919,1040450275608436759),(1920,7600743167640612773912),(1921,8855504605810728960144),(1922,564558995374124356240726499467),(1923,8043618171433854951451),(1924,34564106502593652944883161886815764614),(1925,8670987639219748421766),(1926,15436914809),(1927,131956832125040),(1928,8966104026349407748235),(1929,136355146186855),(1930,435805674616520401644369838214),(1931,9150512881256066572303),(1932,10551803339584254976022),(1933,1414224295265525786),(1934,8377239354492949303023205873852442),(1935,12987016787981636984849),(1936,864778000075071521),(1937,7084234350619175419937),(1938,7084387477404552478753),(1939,100949475383920686996774982),(1940,68916852360328629752225946),(1941,126456723087424),(1942,36574175408367542557073440),(1943,55616380669045303061651592),(1944,131956831363184),(1945,68915413320603656676008073),(1946,936862535571259531),(1947,56825306493165181198278796),(1948,7600923336364719194145),(1949,120410617389210),(1950,8486367051903113371681),(1951,856725237389638869256136818714),(1952,58034269170230913495998497),(1953,62871558931738411075223692),(1954,8892389113697934983342),(1955,8892357580805170086086),(1956,1302574),(1957,7084401006901038776476),(1958,133605830647955),(1959,47153494035810483368894497),(1960,1026940026213728456),(1961,71032804604059206840533146),(1962,8080642289268698595479),(1963,13355924648406880313391),(1964,16175112400),(1965,990912328303599755),(1966,8671010164919097753807),(1967,70730683838633239379574991),(1968,7674777882052298899627),(1969,7637672709877644050571),(1970,75264635376617605148704920),(1971,136904567160984),(1972,111230030769521959713120310),(1973,972895731106586825),(1974,12765561280206010277919),(1975,136354878570574),(1976,27808651527885493341773846),(1977,15436611648),(1978,16644915306)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568399,get4 s2568399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24626b2cf39126d 0x244279cc96d042a 0x89c4054f77842a 0x21d27bcc937121a) (w 0x3ce443f4f779eee 0x3b341128f729e73 0x35366a689109ef7 0x3df648c82251079)) (q (w 0x26be7178127135d 0x16625d1c5e71745 0xaa42bf862d1772 0x1fdc3d087570906) (w 0x2346d485d09773 0x8844074da989d6 0x30c2110c7f9106a 0x3ddc4ac47f98f46))) (q (q (w 0x13ac3a88bae9eef 0x1f9e25f87e68ea3 0x3dfe0ca88c51ed9 0x1a7c0c3f5000d) (w 0xc0c19b83271c32 0x12fc2628aea9c33 0x12e41e987e69f07 0x3e1e35888de9f0b)) (q (w 0x247a619ca7f1865 0x14941a74f2b9e56 0x138c27287969f13 0x1ac446d4f8b8a62) (w 0x1ac44744f8d927a 0x3dc5044f8f930e 0x2bee71c8afa9f23 0x3e4e36585f10d0d)))) (q (q (q (w 0x175437f82710d11 0x120c61887cd0f52 0xdf45cb4271832a 0x83c09389cc8f9b) (w 0x1a241ce8f88939b 0x1a7cac6cf0d0e 0x1ac44754f97812e 0x1ac44014f999312)) (q (w 0x3e767c985629f37 0x2e2610a8b891735 0x21fa7cfc2bd0c6d 0x13a44b04bf997f2) (w 0x1f6443b4fa1926a 0x3e1c4af4fa392b2 0x8545a88b9a9f0f 0xaa455a83b296a3))) (q (q (w 0x24fc1e58217072e 0x25143aa8851105e 0x110c0134397921a 0x24d47b88870956b) (w 0x3dd47078a4e9737 0x3c4c4c34fa59d5a 0x27ce22289f2930f 0x143c3ae87a712ad)) (q (w 0xf2c1548c010766 0x1d54428893f072e 0xe5e49b8935121a 0x3ab472d87391ee9) (w 0x317c72d47398f42 0x1ce43b387a794a6 0x294c10f8e5a98bf 0xc0c62f8f1394ae))))) (q (q (q (q (w 0x386a62fc5af0fce 0x218c40e885709c2 0x101418183cb0ce6 0x294c78987350812) (w 0x1fc42b18c010be2 0x1ebc62f85c90a76 0x26342d787390ece 0xe5e1fe8007072e)) (q (w 0x10c420483031749 0x17543d48c130ee2 0xaa42418b430b32 0x3ab452987351eea) (w 0x97c2f4803498bf 0x2d0c4884e1b8bce 0x317c7ba82210552 0x2ad443385d50a06))) (q (q (w 0x386c60184431826 0x16bc619850f146e 0x17142e383fd000e 0x3df44b64397872e) (w 0xe5e1cb898c9687 0x396c7ba85e514ad 0xf2c7204c5f9d96 0x38041548f7d8316)) (q (w 0x28da7d3c96d10ae 0xc3c7a44c5f98be 0x25644b084e906e6 0x28dc62f891110aa) (w 0x3ea61cb85af1e26 0x295c2418bf31b85 0x16bc5f9cecb1eea 0x3eb635388429f57)))) (q (q (q (w 0x10cc2b5813b1842 0x1ebc3c785cb1346 0x8942cc8bf10f4a 0x3dd452b84e90906) (w 0x16bc7d58ecb14a6 0x171c2e28c330a1e 0x3ea41cb8ead146e 0x29bc2e44397931a)) (q (w 0x101429d83031ace 0x4843b385670f4e 0x3e9439c87510796 0x16bc5278e5b14a6) (w 0x3a5451b8a571c1a 0x2fc61cb8ead14ae 0x244c42b820710ed 0x3ab462f8d679d2a))) (q (q (w 0x300a5f8c39717e2 0x1a3255acab51eb2 0x317e2b38d3d01ee 0x2e2274ac749000d) (w 0x3dd455a848309c2 0x16bc527898d14a6 0xe5c5f88a3714ae 0x3bfc6014fa59d5a)) (q (w 0x3bfe2d7893b1736 0x3bfa5fccf6d17f1 0x1714619850f17e6 0x262277fc5af0b8e) (w 0x2694351896b1346 0x1e942b5878f0866 0x120c7078c310242 0x3dbc7458987032a)))))) (q (q (q (q (q (w 0x294a4c3c5af1dfe 0x295c707ca4f042a 0x3cac10a85e09dff 0x3bfc4c345e19d16) (w 0x3ab47d28bf1072e 0x261e1948768872f 0x300c6098acf15a5 0x1e942708ac71eb2)) (q (w 0x3dd42418c311712 0x2b3e0ca85af14a6 0x5ca5f8cf31132d 0x10c2798c10f026e) (w 0x10841fe8d539aa6 0x176462e85eb098a 0x4847b84f6f9892 0x30cc221850f0ad6))) (q (q (w 0x3dbc4c6474b8e96 0x1d2c2184fa5872e 0x17642f584c50842 0x17223a5c5af1892) (w 0x31242ec84c50842 0x333e2128cce9f53 0xe5c7d5cfa91319 0x179c2f6873e9f5f)) (q (w 0x3ab239fcc0304ca 0x3c344c2474b8e96 0x3e943a5898c9e1b 0x2e3439f474b872e) (w 0xb6a39fcc031d02 0xa546cc87db0086 0x1a243e08f211386 0x110c2ff864b0dae)))) (q (q (q (w 0x80462485d91ede 0x8547454d998852 0x1cfc6cc8fa51e56 0x1d2c52b8faf075a) (w 0x359c2024397872e 0x1c78e876707fa 0x215c7d3818b0796 0x1cfe34889591226)) (q (w 0x15ac1b4813b0751 0x29646a785f11ac6 0x2c6436589d31412 0x1a223a5cb8d0d22) (w 0x2e343a585db1412 0x22023a5c9d30d22 0x3dc4422887f0bca 0x21d47058c4c908b))) (q (q (w 0x2e6c06c8a2b108a 0x15ac090816302c2 0xea45048a590be2 0x131c1b483f105b2) (w 0x14ec2e48d63097e 0x18247ce850f0a4a 0x274c1c1873f1632 0x1d2c2d786910d96)) (q (w 0x282239fc3ad072e 0x2df4422c6890a4a 0x1a444e9873f0bb6 0x359c1d68397199e) (w 0x1cfe1cb83ad0e96 0x183c2ed88450ae9 0x274c1d6873f1806 0xe5c34886cb1c72))))) (q (q (q (q (w 0xda454783f08e7f 0xeb46678d631156 0x14ec4e98e390d22 0x25bc65b8be48e97) (w 0x20047c648459226 0x244a43ac8451f32 0x21d4504c2211e46 0x6740ed80711342)) (q (w 0xea412483ed06d6 0x50400381f5077a 0x375c1c183fd10ce 0x3dc46f448758a4a) (w 0x23825cdcf870242 0x37c26ccc96b0d62 0x3c841cf83bd0e1e 0x35b443a8b9b1b32))) (q (q (w 0x171c601861308da 0x375c2ba850f0e96 0x38e44e985af0e7e 0x1a4436586011632) (w 0x1bec6c34397872e 0x9c4527473f93d6 0x16bc7568f75146e 0xe5c1fb83f5000e)) (q (w 0x1d2e61985da84e3 0xe5a43acc131319 0x3a946504b9b87ee 0x345c4a78ed10f72) (w 0xcdc70c832d1bca 0x36ec5758b330fce 0x1b5c34b85ed0862 0x1c13886990db6)))) (q (q (q (w 0x333c5cd839707ea 0x396c1048a4e8daf 0x3ab452b8a3717e6 0x1b5e5cd86d70b5e) (w 0x36123a5c74b18bd 0x3b2c24183f51f2e 0x1e3c52b8f75149e 0x28dc7568bf90f4a)) (q (w 0x143c33f83f710ea 0xeb41cb85af0e96 0x1b5c60185c70d2e 0x352a138c2710bda) (w 0x110c621856b0062 0x3eac13846d78bb2 0x97c2f682808e97 0x1b5c4c6428184ca))) (q (q (w 0x17141f582810862 0x9c41fa874b0b8e 0x3a9c5274271872e 0x295c7ba8e5b146e) (w 0x1ee66dd8aea8e97 0x158a43ace0d0761 0x183c2f884310a76 0x32fc6d885db098a)) (q (w 0x3e541ce8df11d52 0x274c71c86cb1632 0xeb41cb82710d22 0xe5e66e885084e3) (w 0x173c3dd87710f4d 0x7541818d6714ae 0x269c2b785af07fa 0x244a3d3c3ad146a))))))) (q (q (q (q (q (q (w 0x3a3c48648519f4e 0x173c39c87ae9737 0x214439ccf13146e 0x1e9c003856f0b5e) (w 0x3ea47c147a784e2 0x1e9c7564851999e 0xeb451a85c910a2 0x293a3d3c2710a82)) (q (w 0xff44c68a37159e 0xc0c3df85fc90a3 0x75423b846b1826 0x120c70d89a71806) (w 0x26347ba8a370552 0x295c4288477800e 0x1faa3dfc7a704e2 0x1fdc12848519746))) (q (q (w 0x21443df8eac946b 0x1e9e13887a70b8e 0x21744c7830f19b9 0x1ce452b47bf9232) (w 0x3eac138856f0b5e 0x90411e862c8e73 0x6640cb87370dde 0x30c420b801d0f02)) (q (w 0x1e843fb89a317f6 0x2cd42e587af14be 0x3b2c2f7848309d2 0x65e4c68f75146e) (w 0x16bc2a7859308aa 0x6662a0856f0cee 0x29fc786855b19a5 0x9c40cc89c50bce)))) (q (q (q (w 0x295c39c85c70f4e 0x1cde1a3898c8333 0x3c323d3c5410b26 0x1e9c4e285eb1892) (w 0x1ce42e382710332 0x1cd420441999d5a 0x1c1fb874a8bd7 0x11da39cc19907ea)) (q (w 0x66439c827107ea 0x11dc33b819688ef 0xfac5268c0308aa 0x15bc2d7854f0e72) (w 0x65e52b819904e2 0x1cdc60144779f56 0x65c23b83eb0502 0x65e756819904e2))) (q (q (w 0xff41fa8d6713ad 0x62c72082a9000e 0x16244b688571c02 0xfc416c81d48333) (w 0x2d842ed8a5906c6 0x12fc3488d63075a 0x65c2a085c9098a 0x1d541d9428184e2)) (q (w 0x1eec3d786ff1772 0x13a476244778552 0x1cde2e785cb1736 0x166a39cc4770f7d) (w 0x1bfc70688751782 0x1d563d787a10f76 0x1cdc39c800707fa 0x6642c4856f0502))))) (q (q (q (q (w 0x1a442a08d63078a 0xa062d78271032e 0x24fc76b84770b9d 0x1e9e0c58f1c8e73) (w 0x11de3d7847710ba 0x173c2e584e91db1 0x104c7c084770e72 0x15bc2d781990502)) (q (w 0x15046b183c50b12 0x66613881970d22 0xc0c2e484bf03a9 0x15bc42a8219160a) (w 0x358c1e289590b5e 0x162441986910a82 0xa064888271032e 0x1dc4606838911bd))) (q (q (w 0x24442e784778f76 0x358c1e2856f0b5e 0x215410c86910a82 0x6644ac85891066) (w 0x3e1a2e5c271032e 0x3b441d18bed0c22 0x172c2098eb507d2 0x9c42a08d630332)) (q (w 0x1ea20ccc1970d22 0xfac2cc89151c96 0x143c1c18483078a 0x2a1c4bc8839149a) (w 0x25a44ae893b14fe 0x16242d781991806 0x66613881970b0a 0xecc3458ddf0eb9)))) (q (q (q (w 0x2a3c65082a306c6 0x1a4450786150c6e 0x119a2e5c18b078a 0x1df427384350c0a) (w 0x101c2028cd1029e 0x42408585cb12de 0x3c743b38717038a 0x25ac489818b042e)) (q (w 0x228c49b883510ae 0x1a442b78967124e 0x2db2085c3c50b12 0x2c14427818b118a) (w 0x26403381ff0402 0x4141798339057a 0x1a2c287858f1efe 0xc0c6f882a306c6))) (q (q (w 0x18543198637151e 0x15bc1d68a0f011e 0x2c120a7c3c50d22 0x213c42f830f044a) (w 0xff400387a7103a 0x53c39b87af0eaa 0x1624348856f0216 0x2f047b6410b878a)) (q (w 0x1c843ac8a6310ea 0xfdc43b82031f46 0xfd442b8937000e 0x212a0a7c691106a) (w 0x1e9c101c85b0d62 0xfdc76985ce886b 0x42c0a784350f5e 0xf142c486910ade)))))) (q (q (q (q (q (w 0xa0423b87368217 0x20cc1e2856f1222 0x12e408589590b12 0x172425384bf098a) (w 0x3ea434885411ac6 0x9c40cb85af0332 0x10e40c281c4829f 0x1e2439584890212)) (q (w 0xb344cf87d30faa 0x2a343008b5f1002 0x1ed45f6871d14be 0x9fc1d187bb0f5e) (w 0x258476884e91b86 0x53c2098cbf07ca 0x20cc42a895f0432 0x256c44f893512b2))) (q (q (w 0x12e41e2810b124a 0x358c25384bf098a 0x15042d78fa90b92 0x9c40cb85890d22) (w 0x300a085c1990c46 0x66408585c71746 0x42e13881970b0a 0x2e7a0a7c4831b51)) (q (w 0x38fc6db418589d6 0x24640a78806832f 0x1fe40f7414f921a 0x1394398843a8333) (w 0x134426a8305024a 0x1ca452f85eb1652 0x173c3dd87af0ee2 0x222c04b88270afa)))) (q (q (q (w 0x3e2c2e7427191c6 0x1e3c3d7859909a2 0x1c8439289ab14c6 0x244c52388448503) (w 0x10d61398a9e860b 0x9de22682770bfd 0x20bc1128c351765 0x24dc486894111b6)) (q (w 0x119e14885fc8873 0x53e2e88a31029d 0xd6416783770035 0x37dc6d28e2d0bc6) (w 0x6e11d830f1002 0x61223bc13d0b25 0x12e415b41858426 0x15045be42b7898a))) (q (q (w 0x9bc47544898a76 0xe246fb44e79312 0x2c6457945cb844a 0x178e29d854718ce) (w 0x370c2b78b871209 0x3a6c3d087af0b9e 0x2402302c3fd10d6 0x3ac475247178d62)) (q (w 0x392a395c8f510d6 0x20a43dd83c50712 0x15042c485cf1ac6 0x213410f85af0ade) (w 0x1814003473991f6 0x2e1c1c189051bee 0x213410f873913a6 0x23ec46a88f90b5e))))) (q (q (q (q (w 0x2f2a302c69111e2 0x18142e38c0318de 0x23fc75f86910e2e 0x42c48188d511ea) (w 0x1c1fb872a8c0b 0x1cae48188f907ea 0x213239cc10b1d7d 0x1c5a395c10b0e56)) (q (w 0x171c6018c6f1796 0x181439c86910e56 0x42c47d88d511fe 0x1b5e1a386d68c0b) (w 0x1c5a395c15d03b5 0x235430287391bae 0x38ac48c410b8216 0xc6453d4605909e))) (q (q (w 0x1daa39cc08b0e2f 0xfe4469475d8e22 0x42c1fd874b0d4e 0xfec085474b9d5a) (w 0x1efe1fc88b88f13 0xfec4348ea5012e 0x23a446f88e11096 0x3eac085874b11b6)) (q (w 0x281c4f988428e97 0x1da419a828104f2 0x36a40cc881b031e 0x264c4428483012e) (w 0x295c353898312ca 0x153c1fd860b0bfa 0x1c51b84430cee 0x37da140c5af07f2)))) (q (q (q (w 0x265c442830f1cee 0xa041fd8a550d4e 0x300c2e385af146e 0x1c3a583e1149a) (w 0x9c2140c10b07f2 0x338455a83530b0e 0xcd428188690ca2 0x153c1fd87530ed2)) (q (w 0x17bc1f08a4d1806 0x1c6d4880311de 0x9c62d788e107f2 0x21a42748f2d1dd9) (w 0x120c13883fb11d6 0x236c47788e111d2 0xfe4003828111be 0x9c64c6874b0216))) (q (q (w 0x9c41fc86d71319 0x42c1f08a4d1806 0x85444242718e96 0x854434428192e6) (w 0xa04353850391c2 0x294c085827107f6 0x21fa138c10b07e6 0x190c3dc46d790f2)) (q (w 0xa5c38d474b949a 0x203c10288768e37 0x256442b896d12de 0x1d4e1fc810a840b) (w 0x24422f1c5410bc5 0x1fec5158b05029e 0x19d45f6414f9342 0x176c52c87db0c2a)))))))) (q (q (q (q (q (q (q (w 0x53c102467596c2 0x38ec14e843901b2 0x184458c8bed0ade 0x53e11b80070d22) (w 0x25f444c85cb1c0d 0xf6c6ca8bcd19c2 0xedc52c420587be 0x19d4102814f0bb6)) (q (w 0xf7c25f84c70f12 0x17241e286dd07b6 0x16bc7b385e31ac6 0x1c13886910216) (w 0x3a446b1414f8ea6 0x42c2ed848914b2 0x81666782710d22 0xf7c2f1cdf11db9))) (q (q (w 0x8147ce853b1ac6 0x38e44e98b19073e 0x1a44085814f0b12 0x884182414f84e2) (w 0x200448d42059226 0x268410287fb160a 0x2972102c56f0872 0x244c4b5826f0442)) (q (w 0x19aa182c9a111c2 0x344410246758c2a 0x38d443642058c02 0x2c143dd8911109e) (w 0x268468b83050e6e 0x8145f6829d01b2 0x359c11b86750e36 0x2c642b785890f12)))) (q (q (q (w 0xf7c25f84c71be2 0x17241e286dd07b6 0x1c66784891ac6 0x1a4408585af07f2) (w 0x9c40a783bd1f52 0x76a0a7c10b07e6 0x5740b08247034a 0x3d941a68d6d13e6)) (q (w 0x36d42ed82e314b2 0x1b2c30786130e5a 0x1a441f08a4d18de 0x1cfc0f5888082c3) (w 0x345c70f88451456 0x344409087c11342 0x5ec0e481d31ada 0x38ec00383c307f6))) (q (q (w 0x37c41fc8349073e 0x5841de864b0c62 0xe0c58b863d0b5e 0x183c6dc86010e5a) (w 0x171c63786cb0c26 0xf845268c030d22 0x171c2e28c9d07e6 0x42e0858271029e)) (q (w 0x26620a7c60117ed 0x23ba0b0c6a70d5a 0x7260b088ed0d42 0x21a20e9c74f1945) (w 0x18aa05fc129017e 0xf4c33841298906 0x2be434541eb8c8e 0x816349853b0d9e))))) (q (q (q (q (w 0x23d44818e2b1099 0x3924406427191f2 0xc1604581f085c7 0x31fa1e9c48b0e19) (w 0x13e404e848998de 0x281a263cae10e1a 0x2bd436f462b9396 0x99c3178c6f1dea)) (q (w 0xc426e85ff096e 0x2604207864d0056 0x5843638e37088e 0x99c6988d5a8c63) (w 0x2604245849718de 0x5840048631088e 0x1c5a318c6c71c6e 0x29c6ea8819024e))) (q (q (w 0x26541338d4b1a06 0x123404382250712 0x3bf44f088411372 0x16042c48c6f12e2) (w 0x38dc22381611302 0x2f72323c6310d8e 0x26045d888ab1302 0x58477a8b87081e)) (q (w 0x10ac3188c7f0936 0x38dc2238647181e 0xff4441464d8d8e 0x31fc24c864c8e2f) (w 0x18c471b86c70c8e 0x99c1fa8d4a8c8f 0x31fc637848d0c9b 0x193238dc4471302)))) (q (q (q (w 0x191c48e871b0936 0x38dc22381610c62 0x50c5a646318d8e 0x191e2c085890a5a) (w 0x3bd42158b870a19 0x2a404e8647181e 0x1c342238009001e 0x103c363863115c2)) (q (w 0x31fa207ce3702c2 0x2f0c177450d805e 0x2c4468831117b6 0x28fc3948a071106) (w 0x206411189f10f76 0x3d1c42084f9132a 0x16042c48c6f12e2 0x111c0b089810ade))) (q (q (w 0x2b84043870d09c2 0x88e71b86c70c62 0xc4410982691501 0x3d4c4ca89711656) (w 0x375428c82671e8e 0x103c40c88d11ac2 0x131c67980a900c2 0x15ac017850d0242)) (q (w 0x2b8404382231762 0x260422386310e1a 0x88e3638e3702c2 0xc3c4f5870114f5) (w 0x131e10a8970881f 0x25c1878e77081d 0x1f943948b288c63 0x191e3a3866106fe)))))) (q (q (q (q (q (w 0x25c40c8df50622 0x25c2326c2231286 0x25c323470189d2 0xdc41f48e108c8f) (w 0x1c043238303082a 0x250c4c0864d046a 0x18043678b490446 0xe94732899518f6)) (q (w 0x5843638e370b12 0x7cc15284b08c8f 0xd4c51f872905da 0xdfc135826d0fca) (w 0xcac3a386611c22 0x24bc4bf89810606 0x88c4a180971162 0x25c4104886084d7))) (q (q (w 0x10541b88e110466 0x26041f9890704d6 0x1c0463d86010d9e 0xfdc6ea86470402) (w 0xe9473289951692 0x250c0b085890d8e 0x25c2135ce370446 0x191c13588190426)) (q (w 0x9ae7c083f71baa 0x2d2c1be83791541 0x218453c818100a6 0xfe4483426d920e) (w 0xdf61fc826c86a7 0x12c638b826b123a 0x772323cbd109a5 0xdf413c464d80e2)))) (q (q (q (w 0x247460889f30b86 0x17f42c48cd504d6 0x219c6ea81610c1e 0x38dc4c086c70886) (w 0x300c258437d884a 0x2652258c98106fa 0x335c5b080e11b86 0x10c448384bf098a)) (q (w 0x3004287853b07f6 0x250c36388b112fe 0x25c4135891d0446 0x16bc71b81610b12) (w 0x300c43089e512c6 0x71a070c98106fa 0x26545e289910c86 0x60c31880970332))) (q (q (w 0x12c446880e11baa 0x2794601896310c2 0x1b1c4c085af06fa 0x9ac48e82231286) (w 0x1b92070c16112e2 0x3844218865513ee 0x26045c3869d0d36 0x9b20ccc6c702c2)) (q (w 0xdc470883ef07be 0x71e4c086e50dbe 0x3354070826b123a 0x38dc0b085890d8e) (w 0xdc632a8e6c84db 0x3844070819904da 0x16243638cd516ea 0x9b64c081611c6e))))) (q (q (q (q (w 0x3054133864b038d 0x384135891d04da 0x1b1c66a8b751c22 0x26040b08e370b12) (w 0x148c3c185aa838f 0x16d44d1896308fe 0x241c3b3837314be 0xf7c1878e2d10c2)) (q (w 0x1b9446883c507de 0x26541b884e907fa 0x15ac21984430332 0x220c62e813b1802) (w 0x3845ba8e11038e 0x1b1c4c08cd512e2 0x38dc2c482231286 0x386135891d02c2))) (q (q (w 0x322c1f78c9517b9 0x2dd46018e110332 0x218466a856b0886 0x162409d8971043e) (w 0x26040b08e370d8e 0x666135891d01c2 0x3840cc84c71ba9 0x2e1a070c26b123a)) (q (w 0x31bc21881998d36 0x71e6e586730982 0x206430483030ed2 0x25c719899514f6) (w 0x38dc0b089810c62 0x49c11189430d8e 0x384420820d0712 0x261c19481c684d7)))) (q (q (q (w 0x38dc0b089810c12 0x1b1c6ea826b000e 0x7040f18860838f 0x38bc0aa83c50206) (w 0x5ec3dd87710e2a 0x269c5ae85d30986 0x5844c0856f18de 0x8341c481271c6e)) (q (w 0x54a081c0e11082 0x334437a8039020e 0x15dc2bd877d0e06 0x281c4e48091012a) (w 0x1dbc4d58711143e 0xe2409387670ed6 0x70618b84e9041a 0x78e2bb857b0ef9))) (q (q (w 0x2541ae80df1549 0x1c5450381550122 0x2d742e987bb0e52 0xf1c1a9426d824e) (w 0x78c1b8ccd106a7 0xc5c0e08e2f04da 0x22c4497897f0626 0x384420820d0712)) (q (w 0x25c4274826b000e 0xdf625382231286 0x5f437a818f0b71 0x27242bb857b03c6) (w 0x26ac50f81ed1b86 0x24404a87670ede 0x129c1be8a7b0812 0x49c458892f12fe))))))) (q (q (q (q (q (q (w 0x384420820d0712 0x88c4a1897109d2 0x1dec13f8c7c82fb 0x15dc2bd837d8752) (w 0x370c4e4836d0966 0x287c36986cb0cbe 0x1db43b78601151a 0x834200840917ca)) (q (w 0xdc471744b189d2 0x1c45881c103c6 0x5f463784b104d6 0xe244b88e371302) (w 0x88c4a180e11082 0x24bc35881610d4e 0x12b45af41c192fe 0x1ed452f8a8d17f6))) (q (q (w 0x2fea1b8c4e90f5e 0x370c25584b316f6 0x1e143e3860706e2 0xd4c717437189d2) (w 0xdc4668826b000e 0x22c4359820d062e 0x38dc4c08c6f0962 0x21041c48971132a)) (q (w 0x1a9c111894301c2 0x25fc49786b102c2 0xe406f815286a7 0x7b404880950dea) (w 0x1dac4d58711140e 0xdc438183530ece 0x1acc458857b0382 0x12c418b820d024e)))) (q (q (q (w 0x38dc4c0817d18de 0x384420838912e2 0x58435382231286 0x26544bf892f0d62) (w 0x1eec3b88e2e8073 0xc5c01c85d304da 0x5f463784b10626 0x2f40e3899509d2)) (q (w 0x22c4497897f1302 0x1a9c71b81610d62 0x8341c482231286 0x37544b880e11082) (w 0x54e1b683a88073 0x10cc5c38e65086a 0x1e3c33984d30206 0x265439283030c12))) (q (q (w 0x22c39c830514f6 0x1c01c88191dd6 0xe24106897104d6 0x250c36381610802) (w 0x21046ea81270446 0x104c0b0403981c2 0x5f604b8f808207 0x18944cf41c1923a)) (q (w 0xc2c183860716be 0x847c08e311376 0x1f143eb87810876 0x15dc2bd877b0846) (w 0x13446e185d30956 0x2a343c787af09a6 0x281c10787251356 0x25fc38081c112e2))))) (q (q (q (q (w 0x1acc35386b1125e 0x210409382231286 0x2474081899501c2 0x1b4a010cdd50072) (w 0x15dc2bd8aa706fa 0x174c31e84b30ade 0x2a3450f86011706 0x1db43b78be50b5e)) (q (w 0xe245d9830f0b96 0xff446883f7123a 0x1a9c358892f12fe 0x13a401080e11082) (w 0x25c40b082231286 0x120c1548a268073 0x70611289708207 0xe40e083f71239))) (q (q (w 0xe601080e11082 0xc0c27088890811 0x32346d58a0f0ade 0x71e3278dca8383) (w 0x17e45c5828f18de 0x18244c081c104ce 0x38442082250712 0xe44ca83f7123a)) (q (w 0x58471b86c70042 0x287c6318e648383 0x102434e876f0752 0x283c18184e11562) (w 0x385413386431b56 0x24741c482250382 0x21044c083f707fa 0x2654304802101c2)))) (q (q (q (w 0x25c436381610072 0x38604e84dc8073 0x1e5a0b0c64703e1 0x197a0e0c5310aa2) (w 0x1ebc3ee85d10966 0x184c65d426b89de 0x134a136c6d30d9e 0x16cc2e84307812e)) (q (w 0x13cc061430b89c6 0xd4e30088648187 0x7ba1b8cd6d0c39 0x48c37a437d8302) (w 0x7660ec81f0895b 0x13a45a244b18112 0x37c3ba44b39652 0x1d740aa44c78a6e))) (q (q (w 0xa0c6a244ef93d6 0xbb40718055003e 0x28fc0f881ef05de 0x2cea00fc3590e52) (w 0x1af202acb6105ba 0xa2c61740e39e5a 0x102400f84068507 0x37c0f6401f8ee2)) (q (w 0x23b206fc12302aa 0x14047a140398072 0x5e2298c5c51806 0x1e6229bc1dd134e) (w 0x269c06c45518662 0x130431b45b982e6 0x187604e8e7c8b97 0x1f40ee816b01b1)))))) (q (q (q (q (q (w 0x1c40ce81dc8d7b 0x1c0e39481f08e03 0x134a38bc4790091 0x13a438dc5d314c2) (w 0x2e0c1e286e68e6f 0x1ed43b88a8d080e 0x13a418785d30f76 0x11c42358b148dcf)) (q (w 0x1cfe68284de8e73 0x1d4e0d880f9152d 0x1d760a0813f1125 0x1dd60ca81831431) (w 0x1a7436783690dc5 0x1e0e3d1859e8ef7 0x39823c2c4b90941 0x14434589f706c6))) (q (q (w 0x17dc2fe82670522 0x372a3c4ce590c12 0x99c2ee863705e6 0xe3639a838c85e7) (w 0x17f41fe8c831c05 0x1a39ac47308d2 0xff405a479787f2 0x15d436547b983fe)) (q (w 0x1a3e3cb870f8b 0x29a45d742e985d2 0x2dcc36f47d389a2 0x1fe634d8b728faf) (w 0x34b423f817b0ffd 0x194464447fb8b4e 0x2e2c64682668fff 0x27d240cc61514ce)))) (q (q (q (w 0x1742420c1950f06 0x2a543b78a1f1b1e 0x24dc7bc831f1182 0x27dc6e584e11016) (w 0x226432880550ae2 0x1a7440c8199121a 0x202e7328383170e 0x343278c710371)) (q (w 0x2d846f880130022 0x1a744058ab900aa 0x2e1c0cc88190bda 0x326c3548e1c9017) (w 0x1b2c3288b7f0d3a 0x2116533866b0da6 0x387452c86a91935 0x1944428cdf10fb6))) (q (q (w 0x215642286151eb2 0x211430a8f5910a1 0x346c6d886c690a3 0x2472428c85510a2) (w 0x1ac446a48558d52 0x218656d885b9202 0x358a432c4b916f1 0x14410288759806)) (q (w 0x1b3c1b487790d8e 0x1854428869d16ea 0x8167ac88450c26 0x812422ca2d0765) (w 0x3c7442a42059016 0x1dd42e888f10f5e 0x2444427891307be 0x1f044368d95122e))))) (q (q (q (q (w 0x1aa44b84775878a 0x25ac42b88fb0f4e 0x287c2e88bcd12b2 0x1dd420287670ede) (w 0x2f8c34d83c50f82 0x13ec2708e391572 0x202c10284ff09ee 0x198c36c86ca8eeb)) (q (w 0x3284511840490a3 0x13843ba83ef1b2a 0x13fc3e08851078a 0x1a6c3674775840a) (w 0xc0c5d288519572 0x13fc3e08d95080e 0x98c4284855878a 0x17443dd877110aa))) (q (q (w 0x215627f87c109c2 0xe0c42a896910a1 0x2ae23bac2050eea 0x29343fccdbb0ff2) (w 0x198c6d8485189f6 0x1dd4428485594ce 0x1a6c58c4775840a 0x8143ba825f1572)) (q (w 0x21461b486ce8eeb 0x215436348798d3a 0x814405877510f2 0x1f5c2f683748eeb) (w 0x8143ba85af06eb 0x89c1818a248bdb 0x20445d285af078a 0x24543a78969149a)))) (q (q (q (w 0x18546df86d48e9f 0x1b563588e1c8c2b 0x1b6c30a885119c2 0x1e9c54e47758dba) (w 0x14ec60085108faf 0x18544e983a91572 0x1b6c3ba82610dba 0x1b1c27f84e10e9e)) (q (w 0x1d3c27d87f88c2b 0x185630a84e109fe 0xdd23a7c6431b75 0x202c10285ed0c2a) (w 0x18cc25b8ba6840b 0x3e1416a86e486eb 0x3e3230ac651157e 0x1742319c80b040a))) (q (q (w 0x8344d747758b5e 0x113c23485f68ff3 0x202e27f8670889f 0x204643982e303dd) (w 0x397c02683fb10e5 0x243c1f9804c90a3 0xdb41d5485190a2 0x31c74446c98d92)) (q (w 0x220e08781dc90f3 0x9c2444c03308f9 0x1acc47442719b4e 0x1a042fc489992a2) (w 0x227e14b828f0d9a 0x227c73c80c910a9 0x1b3242ac94d113a 0x2ae4340858b0752))))))))) (q (q (q (q (q (q (q (q (w 0x215412d80551c2a 0x14444a683c30692 0x23743588a6d12a6 0x1341fc83f313fa) (w 0x227e1b48cac90ab 0xc344f7837f14b9 0x22744aa880d05c6 0x21441e289f7113e)) (q (w 0x21cc3588a6d12a6 0x20441868c249147 0x2046428880d05c6 0x22c663380fd04b1) (w 0x13fc5a780a10ca6 0x1ac40bd88110952 0xfcc48783fb12a6 0xb02408c3f9000e))) (q (q (w 0x194c1a483c31996 0x12a416584ff065e 0x14444a689531146 0x237471b86b113fa) (w 0x1c1f9890f07f6 0x1b2a165c04d07f2 0x137c67a84a98be2 0x2eec007806b1aba)) (q (w 0x319c34a8d190582 0x1a2a329c3f904c2 0x184434986cb0a72 0xacc6658b5313ce) (w 0xddc17543bf877e 0x23063b88a3f0812 0x18a432e85d50685 0x27f416b8db08687)))) (q (q (q (w 0x1341dc88dd1c6e 0x23161bf8a3285af 0xc3425888d186f2 0xb041df880d05c6) (w 0x2144151865305ae 0x38dc4fe8511129a 0x243c1fd887311ba 0x1341fc800707e6)) (q (w 0x18f46e484da85af 0x1754316862908fe 0x2fb21dfc94d0bf2 0xf0c1a4889d0c22) (w 0x10242038383078a 0x38dc4fe851110a2 0x1341f9890f11ba 0x227431e8dce8963))) (q (q (w 0xefc30086110cba 0x9a404382e30596 0x1d9c4e382eb05da 0x38dc4fe85110962) (w 0x1f4416b889907f6 0xfe400388c10fca 0x237402683f3121e 0xf7c6d842cb90a2)) (q (w 0x14441a182e38c7a 0x1f943e88e3713fa 0x243c1fc80071182 0x214446e804d07e6) (w 0x22cc55c434384b6 0x254c451885500aa 0x14444a682cb0686 0xfec46e8e3713fa))))) (q (q (q (q (w 0xfe400383f3121e 0xb2e16b8899009a 0xd0e181830d1185 0xf0c5c386811901) (w 0x14444a988a310aa 0xfec46e8e3713fa 0xfe400383f3121e 0x10221dfc2d7009a)) (q (w 0x18041c182e318da 0x2c6436586cf113a 0x27f434882e390a2 0x1341a483f3121e) (w 0x38da258c8dd1c6e 0x2eda314c8dd1cde 0x338c63886290ef2 0xf0c2588511129a))) (q (q (w 0xd0c1df82d71c6e 0xfcc48783f9000e 0x27f446e86b1009a 0x31d41d48af68c53) (w 0x1446da865504b6 0x12c431486811b62 0x38dc4a683c30692 0x243c1fc80070686)) (q (w 0x2374358804d07e6 0xefc32c82d713fa 0x42406f82aa85af 0x20c405f809309de) (w 0x1b341c183a7081e 0x214c13f86110ade 0x1a441f0889d05c6 0x248c4a583db07be)))) (q (q (q (w 0x237471b89fd0a22 0x1d9c4d583fb10e6 0xf14716876b0e22 0x1c42883f3121e) (w 0xefc16b804d07f2 0x1c1a188990596 0x1341f9890f07f2 0x24e4fe88dd0d62)) (q (w 0x42646e86f91c6d 0x3f42d18cf505c5 0x1a446da868b04c2 0xf04408865900a2) (w 0xd0c08480930776 0x38dc35889fd0a22 0x1c1f9890f11ba 0x174a049c04d07f2))) (q (q (w 0x162c2b788310c56 0x138428089491166 0xc0c1868b3b101a 0x29ea084c94d10a2) (w 0x424155ce77118a 0x24cc04b863112a6 0x21cc48780070126 0x1341fd83f307f2)) (q (w 0x38dc4fe851110a2 0x98419d409391ba 0xe74749410984ba 0x1b2c0a986d28597) (w 0x274c63a8af682a7 0xb8e63a89d285af 0xa34232853305a1 0x1d1c32f85d10182)))))) (q (q (q (q (q (w 0x13cc13580c3160e 0x1f743a28a1f0e0e 0x30618882ef138e 0x136c26e848b1a49) (w 0x13cc2e840c393ce 0xa3627e8adc84d7 0x1672168c4e90ba5 0x9843ce43438b6a)) (q (w 0x103e2a08590877f 0x137217cc2f909b9 0xf042d44465814a 0x3da446b44b18d06) (w 0x162e25c84d689df 0x3b522cec5bb1e8d 0x279c595880304d2 0x1eec51f85bb0862))) (q (q (w 0x13842d788eb0ba2 0x167447288e1097e 0x239426b84df010e 0x16f467588688b3b) (w 0x340440189e7014a 0x21a2314c8e511c2 0x18a42ce462b83e2 0x22e42d584df09ae)) (q (w 0x167626f80ab00c2 0x16b4595852717a5 0x151c4f346299a72 0x6ac07d80b30d16) (w 0x18a42d18d4b0492 0x194e26b84df1c36 0x2dbc2a383c10d15 0xb45958c5b0862)))) (q (q (q (w 0x18a42d18653015a 0x386c26b84bf09be 0xbc440a8804805b 0x1acc04945a385de) (w 0x1842ce8adf0c53 0x1f4a016c4df005a 0x62c1a1459d8116 0xb241ae8aa48687)) (q (w 0x37c0aa82890032 0x37e0f881570812 0x136c26e846b1779 0x169c6e685a88513) (w 0x81e10387e08593 0xd761ed83df12f9 0x25ba06fc0df0809 0xe2c4784653842a))) (q (q (w 0x654482438b9212 0x3b1c489465d92c2 0x1a0e29086c68d03 0xbaa363c6db0b51) (w 0x1fac31946f9861e 0x1074313892a8e0f 0xf1c668476b8832 0x1bee37d8b828f3b)) (q (w 0x2123e9c43f1a5d 0x125c1c047e180b2 0x1ca409081ec8703 0x1eae25b87aa900b) (w 0x371237dc6fb1c59 0xa6c507480d845e 0x28844e4408f811e 0x214e21289f29023))))) (q (q (q (q (w 0x21561c4812714f5 0x5c40ba847915c9 0x22762708a9290e7 0x2a02451c09709a9) (w 0x8d406c48c18112 0xc644d98bae9187 0x7564d381d4918b 0x21f44b5820f1075)) (q (w 0x21dc10686809077 0x172a469cf21106a 0x89478045cb896e 0x23b629e852c91bb) (w 0x241e5948a691145 0x25ba48ace8112d1 0x99a48eca2b196e 0x24be6ad8ae10936))) (q (q (w 0x1ce00480731e29 0x1c0a2a9c55309a5 0x2a242c84933810e 0x250e72c8e650a86) (w 0x115e22b845b0cb5 0x252e26f84b709b9 0x25bc4ce8a8110ed 0x25462df8cb2929b)) (q (w 0x137a4aac5bf17d1 0x256e05784490916 0x1de6213869b0ef1 0x257621385191a59) (w 0x8162668c6f0409 0x354069803b046d 0x1a5c28f868a92bf 0x259e0708a7492c7)))) (q (q (q (w 0x359a4b8c251131d 0xe8420a49799e76 0x1ab4111497f8662 0x8635680208447) (w 0x25fa319c4130c65 0x8ac3804235846a 0x1de621787788e03 0x20524bfca771de1)) (q (w 0x3c3a94815875a 0x83610688548ea7 0x1ca0eacba503a9 0x10bc4ae407384b6) (w 0x21567ac8aea885f 0x1d424aeca4d1b75 0x104c38347518426 0x259e00489668e0f))) (q (q (w 0x1af24c0c64f0dc9 0x8bc29846bd845e 0x6e00d86f88a63 0x1e22429c42910a5) (w 0x65400047898fbe 0xe841cd800c8003 0x265630885da9323 0x2e1a4ccc9eb1e91)) (q (w 0x26763488ca50b1a 0x267e6b8806503fd 0x26be1ef83db1be1 0x26ce37184c51b61) (w 0x9224ddc9af0dc5 0x388c2b681ab089a 0x334a4e5c5211e22 0x1b8a4ebcc5d089a))))))) (q (q (q (q (q (q (w 0x279c69549ef8216 0xeee1dd86c693e7 0x111c0048efd1a61 0x1b1e6b08d5b1ade) (w 0x28664d48cd909b5 0x3912511c3e51641 0x28962cf859902f6 0x34e224fc4b7093d)) (q (w 0x1a2a513c06100ca 0x3c9447d4a2b9f22 0x28ce3498f929463 0x244c4868e970c09) (w 0x3b0441a46059222 0x52c0e24a479da6 0x71656187da8297 0x166e2cd87a303dd))) (q (q (w 0xdd43388e9f0cd5 0xdd65ea86390c8a 0x1e8e419812711bd 0x6f40db805b03c9) (w 0x17fc0188568836f 0x6546bf4569889a 0x29767cd881294ab 0x29b67098f0703dd)) (q (w 0x1a3253bc75f0379 0x27fa53cc525069a 0x1840de4a9d938e 0x15fc56888f6953f) (w 0x2e4417087da9543 0x359a552ca5900a2 0x247a55ac20103c2 0xe2c46a42818502)))) (q (q (q (w 0x140423485068717 0x2b3e33686730c9e 0x2b6e02882e11721 0x28dc7ba84830c4d) (w 0x16d45a84add9d5a 0x220418c87fc95cb 0x4dc7974aeb90da 0x2bd61178f3095e7)) (q (w 0x250257cc9c51e61 0x1b8a58bc881012e 0x4dc0804b219d66 0x6de0db81de966b) (w 0x14ae2d5852b0b59 0x314c31b864918dd 0x169c2d5853900ce 0x30ec31b4b45893a))) (q (q (w 0x2db632486e516a3 0x2d162df8b450922 0x31ea5b7c30303a9 0x269c5984b7398ea) (w 0xbd47b04b318a82 0x2dee2ed8b8e96f3 0x16345ba83a70bc5 0x86c40744298852)) (q (w 0x86e10e88571226 0x87648d84e91219 0x10a2407c49d187d 0x109466782e30e1e) (w 0x2dfe27489048853 0x19d25c5c303188d 0x92434646758c8a 0x159c2d48d3701ea))))) (q (q (q (q (w 0x3b9c2908b77093a 0xec11681729737 0x3f407d8a14973f 0x2b0c7a8868a9747) (w 0x1fcc0dc4ba78d32 0x1f6c0068df10026 0x38b25d3cba70022 0x4325dbc7bb0ee2)) (q (w 0x3cd4574410d88ba 0x10c222ec43d1572 0x21da4c0cc031302 0x1e2c3304ae99da6) (w 0x5ca21bc603086e 0x4a1b5c17706d6 0x3834426478b852e 0x60e70588f90306))) (q (q (w 0x2b4a3f0c7e101ad 0x1a4458c484d8ca2 0x2c661998e7895a7 0x23125dcc433060d) (w 0x39ac46f42118422 0x2eee56985e2918b 0x197a201c4030cbd 0x19463f4bc1861e)) (q (w 0x2f0e4ef870d09ba 0x136c576843d1969 0x13343198f5d09ba 0x174408685ce9797) (w 0x1d9c3d78407080a 0xf2c39089ab0e32 0x1c6656f810a821b 0x2f36431822b1035)))) (q (q (q (w 0x2f4e5938c6f0f8d 0x32bc34587b10d9d 0x2ae469c86930a3e 0x178a3d8c49709f6) (w 0x274c5698e3906d2 0x17647a6436980a2 0x146c2c1856697d3 0xd1c6988c4297e7)) (q (w 0x27ba5fcc5d90886 0x158c013867f09f6 0x10942218c131abe 0x17143ca49ef9302) (w 0x28d651a87668f2b 0x89431e8409000e 0x17f42ea830305ee 0x11c44c989730cd6))) (q (q (w 0x306c3058c131512 0x1e544c089ef0886 0xf144c283cb10c6 0x1c340854c1b923e) (w 0x193c37285bf0972 0x30be424810a984b 0x1b8c61785211931 0x2a1417b8df10d32)) (q (w 0x304c544884d0bfa 0x10c43f584430c16 0x2a2652680c9184a 0x20aa07fc0ff0d9d) (w 0x207640e8835043e 0x10c210bc21710ad 0x131a42bccaf0e72 0x1abc48b445f88be)))))) (q (q (q (q (q (w 0x14845b444c7921e 0xda656d8368921f 0x2f563218bf517a9 0x35dc6e5828f1c29) (w 0xb5e34882d697eb 0x13c28985151ca1 0x133c6188599003a 0x120c52f87a11b5e)) (q (w 0x11e1508046803b 0x111c289c49b19e5 0xd1c2184c2598fe 0x1d3c5074c3399de) (w 0x27c09c81fe986b 0x4741b781e09877 0x167a61fc00f00e2 0x14e40b94c47832a))) (q (q (w 0x194e32988809893 0x21924d9c6911365 0xac5564865897e 0x101418182e4955b) (w 0x2ae421642e58812 0x201c583891a885b 0x14fc62448079226 0x2f6e1878bda9893)) (q (w 0x318e371888707e1 0x319e24d8ccb0c6d 0x31c607c80f515a9 0x9b429e848f1e8d) (w 0x1b2136ca870ac6 0x2d3c24780751996 0x3abc53e4075813a 0x50409f87ac94fb)))) (q (q (q (w 0x6ac0d78d46950f 0x34f24e5ce231396 0x1a2a63ec52107f6 0x3b2a640c8bd0db6) (w 0x24c2028bb31836 0x263435680390d66 0x295a641c6a7123e 0x1dc46418c95844a)) (q (w 0x247c1c6862d0fa2 0xff41fb8007156e 0x31f42ea83fb1212 0x16b423f849d1326) (w 0x4fc5438843035a 0x24c29089cb0276 0x263435680390d66 0x7fa543c6a7130a))) (q (q (w 0x271263ec19d0132 0x1eb45c6810f1ce2 0x4ec63e89851876 0xcec33f88869933) (w 0x33c068850113ba 0x15b401b807d04ea 0x113401d8853138a 0x7ec0cd87ad18ba)) (q (w 0xff44c2810b1932 0x89c40d8c7d17e6 0x2a1c52b821f10c6 0x3254421813b131a) (w 0x80435383f7123e 0x1ab401c86b30126 0x27760528a12910f 0x295c113881b110e))))) (q (q (q (q (w 0x24c64a88430276 0x247c4c2898d0d66 0x3b2a443c6a707ee 0x3374181830f14de) (w 0x2e3472d856f138a 0x2640fd87ad1932 0xfec4848ead013e 0xfdc48f83fd000e)) (q (w 0x4ec4ee810b14ae 0x2a1c4c686a7130a 0x1ab401c86b30126 0x264c55b81e8992b) (w 0x1d7c3d641e99212 0xf2c0f48be90bb2 0xe472d81bb0b6a 0x2424756898d0d5a))) (q (q (w 0xcea0ddc17b0d4e 0x34428084c11912 0xdc03e8275019e 0x3174226803b138a) (w 0x6ec63e819b0f5a 0x25140858c9503fe 0xff41fd898513ba 0x2fcc35383f7123e)) (q (w 0x4ec52b86ad0072 0x263454386b30126 0x322c77089d683d3 0x66c4c987ad0bb2) (w 0x13ac0dd8103033a 0x284c4a2810b1e2e 0xe4359809303f6 0x3ab44c2898d0d5a)))) (q (q (q (w 0xc341fd8909150e 0x247c1fe80071036 0x1eb20ddc6a707ee 0x1d7e2ec8abd1ade) (w 0x3047658a8913dd 0x1d9c4318a9506ee 0x271c1e283cb078e 0x264c55b89ff13b2)) (q (w 0x1ab401c86b30126 0x24c44c18985131a 0xc343538909116a 0x35bc05a40c1800e) (w 0x3042ec8abd0d8e 0x206c0dd81ff010e 0x26144c68a5703d2 0xfdc48f83fd07f6))) (q (q (w 0xe45f988870d4e 0x1acc049813b0d5a 0x16d42758372816b 0x206c72d8945061a) (w 0x8b41148a1314ae 0x24c09d80b503ee 0x3ab44c2898d0d66 0x1c1fd8909150e)) (q (w 0x1a9c1fb891f07fa 0x264c1518c8e816b 0x348c4ff82ed08fe 0xe440d8f17061a) (w 0x1a9c4a2898d0d5a 0x2fe42c98c5c8183 0x218c5e68c7d0f5a 0x3bec287852512ae)))))))) (q (q (q (q (q (q (w 0xfec48485d91a76 0xdec55040bd817a 0x1f5432041bb85d6 0x6ec166874d061e) (w 0x2adc6c188f70482 0xc2c06080bd1326 0x247c756898d0d62 0x1e8452f8757138e)) (q (w 0x1dbc50f87670fee 0x1c443838d1906 0xfec48483f707fa 0x1a9c4a280b51086) (w 0x1acc0498a870216 0x284c52b86ad0072 0x26144c686b30126 0x158469e40bd8d4e))) (q (q (w 0x11fc57040c19a96 0x2adc6c1862d128a 0x3042ea85d91326 0x24c05e8141027e) (w 0x263435680390d66 0x1d9c3fb8a871d5a 0x1c443838d1906 0xfec48483f707fa)) (q (w 0x2f635380b51086 0xdec7658c1b075d 0x2adc4ff82f1061e 0xe435980931326) (w 0x1c484898d0d5a 0x2e32060c6a7123e 0x1d7c69d8bf90b26 0x21c06085d9157a)))) (q (q (q (w 0x1d9c4e38757017a 0x2d4421838d1906 0xfdc4848007110e 0x1acc04983fb07fa) (w 0x1a9c4c686ad0072 0x2f63538885016b 0x1ab4060c3690071 0x31bc3498d5e8377)) (q (w 0x272c0fc8b2717a6 0x42c0e941e98a42 0x148453f81e883ef 0x16042c284cd03ee) (w 0x24c3568039016a 0x2cc40e941e98d66 0x16042c2893b03ef 0x35a463742418c12))) (q (q (w 0x7a412042cd9372 0x1acc04986b1059a 0x382405a86ad0072 0x7a63568039016a) (w 0x2e940e38c6f14cd 0x37c46bb42418c12 0x386c0fb42cd9be6 0x38242c285810c12)) (q (w 0x1acc04986ad0072 0xc9c7b381f68c83 0x16142c485810c82 0x24c30482411c12) (w 0x1ab40fbc0390d66 0x19946138430864f 0x353c34c8ac918c2 0xc9417b81c519b6))))) (q (q (q (q (w 0x336a0e2cd13130a 0x7141ff83331446 0x18f444d46419a26 0x1a644ff86e10e82) (w 0x1c40d8cdb0112 0xcdc199832d1d66 0x30ba044c30307ea 0x199425a85fd187a)) (q (w 0x1e9c3b344b5898a 0x27942038e5b1d5a 0x1b8439983c507da 0x1f0466d8699096a) (w 0xca4192831f05ee 0x16bc044891f07fe 0xeb435980930c82 0xc0c4c281e9110a))) (q (q (w 0xe42ec89930baa 0x22635383270d5a 0x24a25ac21314ad 0x1ab401c86b30c82) (w 0x7a43538327075a 0x146c2a085688c83 0x279408586c71ac2 0x261435680390c82)) (q (w 0x22460986a7064e 0xbe22b4c6b30126 0x111c6558d5b0cd2 0xbe408581c485f3) (w 0xc9418f8cdb06ce 0x1acc04980890ad2 0x1a9c19386ad0072 0x71615183b48113)))) (q (q (q (w 0xbe635383f50501 0x206c1e28053175d 0x247c3278a6f0dca 0xbe421083f50862) (w 0x2244c286ad0072 0x65435980931826 0x1a9c19388851d5a 0x2ccc759405383d2)) (q (w 0xffc218864f0dca 0x14c60989850842 0xe43598093128a 0x1a9c19383ad0d5a) (w 0xc4653405383d2 0x15a66ad8d61199a 0xbfc320c94b0861 0x356c30685690842))) (q (q (w 0xe402984471956 0x1a9c19389850d5a 0x14e35980931826 0x14846a38f4d0b51) (w 0xe4359809300a6 0x19ba029c3ad0d5a 0x2cbc2f889e116e2 0x32f4586856d0312)) (q (w 0x169c2d485d901ea 0x6242c947338a42 0x295c1058b5c8b27 0x164c55684e109fe) (w 0x15bc7128121027a 0x37ec57185fd0ada 0x5ec39987ad089a 0x24c29085a912fe)))))) (q (q (q (w 0x1a9c4c288850d66 0x164e35680390bb2 0x1a9c4c28cf11571 0x1ab401c85d91dca) (w 0xc9c04480530b26 0x1cce359809303d2 0x19be26b8d910cdd 0x13fc5ae89c50415)) (q (w 0x295c33784e109ee 0x2ec4090856f0e66 0x1acc0498447169a 0x1ab401c85d9130a) (w 0x14c2c98ead032a 0x1a9c19388850112 0x12d42ce466f83d2 0x83c0938b5c8b3b))) (q (q (w 0x1a9c2b785831086 0x22f2399c6b30126 0x1a5c6a786e301ee 0x140452b87330ace) (w 0x24c270859d1036 0x6544c283ad0d66 0x19bc4a28483110a 0x1ab401c85d91326)) (w 0x14c2c98ead0d4e 0x167619381e90112 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4036862325767564787853464871448049601174822926),(2,297137347494770285183347638311),(3,1425454),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(13,3568530311641554682739263685392266027726077984),(14,562165579976300144974562315531499812175906),(15,71946493676246668789299004826024402958),(16,16241639479),(17,515043509127709532471063355532),(19,8892371093803142553798),(22,601708682713224841146840694958),(23,118761685377159),(26,1044962122310992040),(28,1982578),(35,128102769434758),(38,14362820694),(40,136905506914492),(41,8892371099301504835639),(42,1121528813870252205),(43,8855432564711244300430),(46,6494024117452704669832),(55,12953460790),(57,53199119357152700186869899),(58,936862535705043083),(63,7564029863616033464461),(68,1085494515668049975),(71,132506923434153),(73,1753174),(80,1040445877024596103),(90,16644300855),(91,927837191354318991),(92,1094492921246490777),(94,16643448862),(95,117658348617751),(96,136903963377778),(97,69823878784447326914224270),(100,125358889902268),(102,120960306487484),(111,239478555724302879372056982676053456799775627191435274),(112,936862535235281035),(113,36574175444396339576037408),(116,1271288134118283426971757827006145081196797986),(117,1094504467595583690),(118,127242468005662085500534803),(119,8117414157133615882380),(127,9187577560622266253498),(129,264946674421302480245042307086),(130,1121528809910419486),(132,1080969475833340078),(133,1094496220117393614),(134,390660774542806199975480254115423709274138),(148,267427390608980068933149515790),(149,1040449725517127703),(153,118477903405421912725274630),(154,716156463526002742),(165,5760432126540293277546574053056535),(167,70424098443154899761487904),(168,716158662817660982),(169,9187523502581048737944),(176,6775032974612055878588697816588302),(190,106108173934607),(191,1012654900665982928595003260938),(193,8043618172539943247899),(194,3579082724901046706193),(195,1121528814205796553),(196,8966171583096624423118),(198,117570471193471488694116358),(203,7969961829223145652376),(204,1121528813870317781),(219,4462669911486872350414054800654482),(220,7822338331537795268742),(221,136903963377719),(224,34458075608697675058839570),(226,1414224295198343194),(227,1121528813870227632),(228,2031858),(233,9187573055922724569288),(234,132505983983792),(236,14508844018487257410486286),(241,123314123386405014953541657),(244,132506654597175),(245,1085496716772851885),(251,1121528813869482039),(257,15436316700),(258,75264524628593120563003584),(259,11806208973589243486237),(261,86871620321313),(262,2398324453952106733582),(264,34155069282443883503108113),(267,702614322790277145),(269,105563586428961),(270,8855365002463449587776),(272,83572547919905),(273,16242040887),(281,869295894763380881),(282,869298093518168209),(287,47688366808428672603897123629693132814),(288,9187573055923462791344),(289,91819019944070),(290,94018043199622),(291,98416089710726),(292,124804368777350),(296,13355929156955920621615),(297,14905419600110310195234),(298,92918531571846),(299,95117554827398),(300,99515601338502),(307,16242262243),(309,12987016787981905428497),(310,5050926654774266365506549070626955),(312,4746623651378161906545765124399118),(315,1040455773166362759),(316,95668787273862),(317,38219199569457789008807764962986541190),(318,126455515504774),(320,1116998271308333089),(321,297137347494716231541116469282),(322,896308694488260742),(324,8412710712440176369806),(326,1040445326866129038),(341,195614173281016867888986054670),(342,10994736874783114616842),(344,614090803705735664516096958635),(346,1058458625931436205),(347,1058467422225785007),(350,837765199746654346),(351,1053944579064430763),(352,1053937981860438154),(356,66499000698567076326113426),(357,1121529913448865973),(358,75264524642111064458494120),(360,12987016787981637378080),(363,75264598415572714405855416),(365,65288783476248604570755208),(369,9187573048774825017497),(370,792352958149339777467081490464),(372,95660800303119),(377,75264561580639609352175791),(378,71335294263840300300902575),(380,1116988925458964513),(386,10551893412126692392977),(387,12322785372643577421855),(389,12986944727088460570656),(394,13356510121307851415599),(403,136905372786743),(417,12765583798203610259485),(419,1094503917571219657),(423,102266662445202),(424,133053390684339),(425,70424098393610353373347857),(427,9150566911255912357917),(429,35737752051741),(430,1080967826968477808),(431,128150416794022560659816468),(434,66497856869826268782346380),(435,1094498968963571893),(436,136905506914520),(437,7969808679346279465096),(440,8855486620552029077654),(441,29319845686888028321480733),(442,72846451628441025751138484),(446,10551803340134145040398),(448,8670996659618042208395),(451,2434136767347830231678982132613144),(453,1116998273186873401),(454,136352327991353),(456,67132504457827065467285634022837059613),(458,8892357563211104788625),(459,4178562644964309975414727441342512),(460,118479157797546218477649944),(477,1103502319323422907),(478,136905507037410),(479,1121528264315601077),(487,3579078226246335963158),(489,8523382168583667310797),(513,34156139261156903793131568),(518,75263159357832243644145800),(519,995414829023428760),(520,119311374590104),(521,16712081601),(528,133605831139541),(529,14499591248083033849922),(532,616567590478657622491323244697),(534,5030634339535196795101708847538374),(535,120410953392282),(538,1121523314097250473),(539,299615645461887276137289482254),(540,594273485620927007385346228271),(541,12027736550504451858438),(544,936862535436583047),(551,8560329705974331482318),(553,8966090515553747280019),(555,1657386792527667271),(558,72846193315469501341966475),(559,136128400686889749762659555718424179056646),(561,869293696008462390),(562,936862535235395729),(563,1044962120432033961),(571,74961407671425480317395079),(578,57491443542417847953778846112267059206),(579,12765628834200420605963),(580,616563963442885807079188152454),(591,1053962173599563979),(596,9187577554025263595719),(598,1012654900665982928595003195398),(600,9039999091788108751027),(601,279803768576604364068803043350),(602,136341656690705),(611,126458200064064),(627,1080990361922691111),(631,111230030769548350676860982),(634,117570471175457090184601610),(640,1085492868750647441),(641,86865781112865),(644,131955422773392),(645,117112015798416),(646,8523368657784717566090),(648,1884374),(649,1058459725174530187),(651,12470512451469814947858),(661,8929210537655118545042),(664,596756015861439356207826583692),(666,11584825526706189361181),(667,37887237359087562859652910133361606792),(680,7121271967702794346641),(681,12322825909438941618190),(683,29319845736439718850330655),(690,68916704763853643288092819),(692,69823878815974173573497000),(696,1121528812594897041),(698,8597218685024632193230),(703,11585037196439035723823),(709,995409880751382726),(711,119861331779735),(713,5030634338628391713898045029728311),(717,27808651527870649867649038),(718,72846304018450842357555255),(721,747788327911460538984306098190),(732,37887480728195765903539943364824760456),(741,129206643695786),(742,927828388281180175),(747,118211795427475),(749,15705358563),(750,16242229475),(751,133055739748507),(752,1117019164311273505),(753,9187573048773214306472),(754,279806791223248854758038175773),(757,11807033183448947097632),(758,75264524574545525981036622),(770,4746623651378383267477948173901838),(771,13282196222757367775272),(778,1085496717980836013),(781,1117024664621465768),(782,62871780292669494613074056),(783,1117020816129196200),(784,1117024664621220008),(788,1753143),(789,10552249208591949676558),(792,34155069282441135797829663),(793,136905372663886),(794,8707921672960638042284),(796,129207784546474),(799,32947139713123221101887532),(800,8412670174545434951822),(803,100953275899579284265820174),(806,66496823744058005491163275),(809,1080950779504238625),(811,15839207605),(814,8855419042361449373723),(819,111611974123661),(823,72846304018450842223337527),(826,9187564045424129581225),(832,864774695634083871),(833,126458535796947),(847,1117027414004367540),(858,14352107383980324208694),(862,4462667441652123926058495919726737),(864,1020099166546597742856454406176),(867,69823878815974173909311662),(868,1103501218603802792),(874,1035926881885814839),(875,8634058098081557733406),(883,4949452671064026619587861047271456),(884,1099008064873668765),(885,14351864145614343323654),(886,8486466158039661658246),(887,14499438098204019736582),(888,14315123789751604543522),(889,14942159955973048975366),(890,15089733908562725388294),(891,15089887040847405711394),(892,11142342363015744405542),(893,279807093454649707523289243680),(894,3514655),(895,3547451),(896,8117283551094550700171),(897,1950076232918024206),(898,121510732152860),(899,9187564045425471750222),(900,106108710928407),(901,14499591230488700059682),(902,1040449725382910154),(903,1121529913650028701),(904,3449113),(905,3514649),(906,3547417),(907,977373488317800582),(908,8966113033551817031834),(909,29319698112943135964528654),(910,3547421),(911,3023135),(915,1121530462063755417),(916,3547423),(917,465521373494125413362618785932),(918,9187573048773751275677),(919,15053083658781287170102),(920,3187015),(922,9187518995133734576262),(923,34155733468823776454246414),(924,1058466323519627465),(925,1121523315976298665),(927,8634058125027579117706),(929,3481903),(931,34155991687194967395319822),(932,18943669410329915909079727572120764447),(933,9150670557278186832060),(935,8892389114798788903100),(936,3579082724898160984081),(937,8634062628076712550547),(938,7160294778276284340555670570369083),(939,3383611),(940,3416379),(941,116010960453811),(942,7932964730244871307328),(944,33853944681719847509622818),(945,3350845),(946,711649014735487006),(948,1085494517279621265),(949,199027308986435),(952,3547457),(953,8412584596254762442891),(954,1585388571379499040),(955,3318087),(956,136903896244412),(957,136903963377845),(958,15052993570294320398402),(959,1035908187906162790),(961,1292583126337929242),(962,995415378242396298),(963,1080944184179867760),(964,41377170873505720366056684607464161478),(965,8412548562510545256595),(967,3481935),(968,3514703),(970,133604958503069),(971,1531950),(972,869295894964732061),(974,1012669107979486760398422941730),(975,702641815480746012),(976,3383643),(977,981868287690530839),(979,1022612225890252600466699935773),(981,7564079388915934544008),(982,1116972981198831736),(984,616567590700050080421587329231),(987,34156139369260889183739936),(988,510079659085119510680716787846),(990,3579064710499651502097),(991,12549799982),(992,105563720646689),(994,75264635318065312367788238),(995,75264635367604908268863694),(996,267427390867211971266286649376),(997,2973999),(998,777458686794466667999950790679),(1001,1085494517682487497),(1003,40546382724782094168732315915011751965),(1004,86441553765684210439553055),(1005,1026919683100868776),(1007,134156593750236),(1008,4219246330294658346999938901188744),(1009,932325396946477086),(1011,132505983885488),(1012,34156139261156903793066016),(1013,1085496718115152076),(1014,3449209),(1015,74962293182703809685225672),(1016,133605831188693),(1017,133605831123122),(1018,24181431311140196295327758),(1019,3383659),(1020,2398346975798534291481),(1021,37887460552264118936831550390198853646),(1023,132505916514461),(1024,34155991763780352463994912),(1026,1950141653927059482),(1027,106394327428013047157358624),(1029,1085497266461343889),(1030,65289410557456870878118033),(1031,8966176086146227085451),(1032,11843246592869267939359),(1034,72544182901655031775617067),(1036,1121528813870317737),(1038,864776900562919448),(1041,684627416971264024),(1053,1035914785915191329),(1056,27506087995559712257204238),(1058,1292566082363932698),(1059,63169953139549035506647062),(1060,70730683825120790760251596),(1062,1085494517749588141),(1064,14362001441),(1065,118210990121095),(1066,9150670557827942711496),(1067,8670996655769617293516),(1069,15436562490),(1072,91282533493061170858680334),(1074,121509928083591),(1075,8412683683694915084441),(1081,564567458592767445992035500180),(1082,73752887707205369857638588),(1084,4624926718781908451817054773846159),(1089,66496823744058005826723980),(1092,70125667467947568205463687),(1094,80273610948662),(1096,837749804301860922),(1097,864771402066083904),(1100,15705227370),(1102,1040445322906624081),(1103,136904768463029),(1104,981864992377716826),(1105,12322780866295170981919),(1106,80273610948704),(1107,58337054090517623562469515),(1108,8634058125577939419334),(1109,1026942225236975816),(1111,1099010266179010764),(1112,75264598230903135491145862),(1113,9187573055923462799573),(1115,8966158070098450620623),(1117,5903674262249538740366),(1118,103916332540050),(1120,14508844000472858901004305),(1121,62871263855890825760309384),(1122,981886976972283931),(1123,972895731106570441),(1124,8966104026902922125513),(1125,1085487371528036553),(1126,1058459725644046478),(1127,136903694680245),(1128,19647073926784454924361742),(1129,105563720712225),(1134,62265288029311899844223009),(1142,1103514964244193426),(1155,23879015370789649801011222),(1159,1094495120403849351),(1162,125906967576609),(1166,131955220938833),(1175,73148535450834849361936523),(1177,1950137255880548374),(1185,75264524642103368145567896),(1187,66497856833787026402869393),(1189,113813212414094),(1190,39880369404051088863440824376135696398),(1191,810742502202245148),(1192,1089991520709894349),(1194,1117025764669874381),(1195,12765583798204147130397),(1197,8080642292017880490119),(1198,129756399468732),(1199,4219216619733198971018831429992583),(1201,133605361361074),(1203,7674777888649368551563),(1208,896341132625372885811989012527),(1212,8080619765770252140577),(1214,1080962878159519856),(1215,1053963273782313099),(1216,8892357580804700209309),(1219,1085494517279613073),(1221,100953939941839588544659470),(1222,2031846),(1224,8412584594056007590023),(1226,1121524965713928361),(1228,11806632341641634447392),(1229,1094495120471548102),(1230,616567590700032066023077863577),(1231,66194592298163197122363531),(1232,1080969473349263407),(1233,12322934001327489499206),(1234,100954456603859264345817158),(1235,125359158403281),(1236,113813011112078),(1237,3383583),(1238,2629919),(1239,124807254859944),(1240,8080646800016091431062),(1241,136905506791612),(1242,10551947470165694996502),(1243,6420237140058287759494),(1244,9187564043225576104141),(1245,1099003118413635752),(1246,1589806406348177440),(1247,1292568830941724704),(1248,837722313356206107),(1249,1094503917638443206),(1250,1026940026482163865),(1251,3383599),(1252,12986944725439260139551),(1253,73450766964291902169669782),(1254,279803768724178321057532600345),(1255,2892091),(1256,8855148803293056737310),(1257,136905506881720),(1258,247606446115881701997610811420),(1260,19647258394225192691040270),(1261,1058466873409683663),(1262,69823878766430176404488337),(1263,972895730972352647),(1264,1026940026280878283),(1265,8412692695292820635790),(1266,125359158419656),(1267,1026937277300465809),(1268,8412670174545636294795),(1269,11806425149669892284448),(1270,8855419025868775497821),(1272,12987016787981636935697),(1273,8412683688093565460615),(1274,10551947470165694996494),(1275,1121528813870096557),(1276,2031703),(1277,1121524407836917814),(1278,2031830),(1279,11142315338119512449038),(1280,133606502260949),(1281,1094477525801844870),(1282,118211527385238),(1283,10551974489564368805902),(1284,105563317993505),(1285,16375980203),(1286,19647258443765338347929626),(1287,132506923630800),(1288,8117436675131752792204),(1289,8523422700980246069390),(1290,136905506832562),(1291,19647258394216945615552526),(1292,8744783628215493673102),(1293,1121530463808848073),(1294,4464548965583463874585),(1295,3514721),(1296,2892097),(1297,133605428306101),(1298,856711332602670283501880361034),(1299,8412701700842337722507),(1300,2892123),(1301,9003105598140916899991),(1302,2580767),(1303,120410416455834),(1304,864793393237540897),(1305,75264598429080764441837767),(1306,11843296142911737389103),(1307,16644685902),(1308,129207381893308),(1309,14362869824),(1310,14362591262),(1311,3547439),(1312,15369650290),(1313,1026941125658230984),(1314,1089990971021205705),(1315,711654513232322591),(1316,16644751456),(1317,14315123807345938333762),(1318,1876156),(1319,16644292638),(1320,16309330098),(1321,16644571200),(1322,104576031409769848825667615),(1323,2031712),(1324,136905506963634),(1325,1121514518809747640),(1326,15436218384),(1327,3383631),(1328,2892111),(1329,3416411),(1330,968388282987126926),(1331,136905507012824),(1332,2744607),(1333,24181431293125797785845777),(1334,86446239720617418101612558),(1335,132504909906065),(1336,1085494517078286505),(1337,121508719665298),(1338,62871780463815627174445190),(1339,71032730812567764683939986),(1340,1094498968694907027),(1341,19647110820264355939139598),(1342,75264635322574957832544428),(1343,16309330130),(1344,14508844000472858901004302),(1345,1914091971287842864),(1346,132505111175335),(1348,73451135912683075731620028),(1349,8855414550312466382990),(1350,3481969),(1351,129206173802669),(1352,131955691233424),(1353,1040445877024571527),(1354,11806208971939372072977),(1355,8634062630277010899082),(1356,7084382987553988771984),(1357,65289669010057027776749704),(1358,15237492522483032907790),(1359,8043618172539877081231),(1361,136905573728361),(1362,75264598415575463587381416),(1363,136905037152437),(1364,11142315338119445266446),(1365,455612715245090992391564951686),(1366,114363102060679),(1367,986375739971518560),(1368,9187577556774378307793),(1369,1116976274834137143),(1370,66498004475292510776819745),(1372,1085492868750647503),(1373,1058466322848465038),(1374,129207784038539),(1375,132506923581610),(1376,9150688575523980214422),(1377,14765433011),(1378,990912328974688403),(1379,3481963),(1380,15839494325),(1381,1121530463137374361),(1382,3416427),(1383,72846340947968886107070640),(1384,14764843069),(1385,136905506881705),(1386,1058466323049865370),(1387,136903493386397),(1388,1080959577744744497),(1389,136905506914477),(1390,109416937314146673645944930),(1391,1094495120404332698),(1392,1040449725315760270),(1393,118211594215559),(1394,240187873930720265227548745757),(1395,8412710711340798976150),(1396,711654513232322590),(1397,8855301933380122583070),(1398,1121528264047395029),(1399,968389382498336903),(1400,69823878784448976383066262),(1401,64986551913254707258335368),(1402,65289927066290934544212104),(1403,9187577548526832779416),(1404,564565645203929936007949082760),(1405,9187577558973267247304),(1406,15839494205),(1407,15839469781),(1408,990912329109119178),(1409,977398780709625990),(1410,29319845722916825407553568),(1411,12987016787981636993041),(1412,932353984919879819),(1413,1058460275534569670),(1414,1094495120471548054),(1415,129207314784410),(1416,10551785325185745502233),(1417,1094498968963555482),(1418,1058466322915647686),(1419,8855364983772758269967),(1420,1085494517749522601),(1421,118211594494102),(1422,783705503623798799),(1423,8154384215269987958920),(1424,9150684059828248445048),(1425,62871226962395530910769183),(1426,1121528812259319953),(1427,120410617782426),(1428,10551893420373096783894),(1429,127007620407462),(1430,1099011915513651410),(1431,8634067138824709456076),(1432,8892375604000712237256),(1434,64987511238522682488291475),(1435,109412682498185),(1436,1121515067826962569),(1437,1121528813870252208),(1438,129207314784443),(1439,12986944727638752886807),(1440,104576031414278396255133725),(1441,1053947876122378273),(1442,5050919225321084663680621480460462),(1443,29319698112917294823981070),(1444,1121523315305357481),(1445,10551803340134145040406),(1446,1040449725517127830),(1447,114363102093451),(1448,71335294236808805858263178),(1449,1026919682631098536),(1450,900821639964467334),(1451,129207784661197),(1452,1589814654229102662),(1453,29319698112943136233275424),(1454,29319698112917294823981078),(1455,13577312604388730871887),(1456,1121528814205984976),(1457,12987052816778052313120),(1458,9187564037178396377293),(1459,1121530461929537689),(1460,118211594018951),(1461,55616491349509745386070151),(1462,71032509393100882985730186),(1463,132505983983665),(1464,130306826453197),(1465,9187523509178924015769),(1466,136903694655641),(1467,118761685926023),(1468,4787230561152038830617377920876715),(1469,1121529913583386834),(1470,8486475169637500305608),(1471,8855274878243026100282),(1472,9187573047676253159636),(1473,111225344855148633803726895),(1474,8670996659617572446408),(1475,1121530463808970968),(1476,240188176272882659873069162527),(1477,53498546600677189226029085),(1478,1094493471136538771),(1479,136905506963666),(1480,136905507045596),(1481,614091710584585833374241325254),(1482,129758143275051),(1483,94904624852840169098043423),(1484,1053944571010342955),(1485,8966176086696251818199),(1486,29319845686895725909377038),(1487,65287861012938631364616327),(1488,1058466323049701515),(1489,136905506381971),(1490,16175112368),(1491,601707775981957633178883948712),(1492,9187573053174482428104),(1493,596756922519140291203741106320),(1494,129758144512075),(1496,1040450275608510671),(1497,96718234826095207838384153),(1498,599232500292500697545736077446),(1499,13023910258534991126560),(1500,12323321301549594304543),(1501,9187573048775630291116),(1502,1026942225639629000),(1503,29319845722916825407553565),(1504,13577312604387119996975),(1505,8523368657784785199302),(1506,3579078221848289452046),(1507,129206509478058),(1508,1950094376806318112),(1509,616565172368709929706305740942),(1511,134155184070813),(1512,118761684787223),(1514,8892389113700082729166),(1515,116009685147786),(1516,16644694215),(1517,279805884528870633537433624608),(1518,75264487762133718606119112),(1519,120960977551387),(1520,1022604971449958754996294475818),(1521,9187541523578440220872),(1522,34155991687204313848217632),(1523,132506923532469),(1524,1094503917570711699),(1525,544757697290793403921059741836),(1526,136905507012792),(1527,118761684885575),(1528,136355549855856),(1529,1094492921246458006),(1530,9187564045975429071022),(1531,34156139369260888915304480),(1532,8966176092743297212554),(1533,827042477460455760500823244872),(1534,16617053865335653605904364094353457167),(1535,1040445326933483655),(1536,972895731106177177),(1537,125359158263965),(1538,9187573048775831920855),(1539,70427898814747242860322966),(1540,1094495670428213395),(1541,53199119357155448965939336),(1542,11806353092076122865689),(1543,8929206035155875692742),(1544,8929264583050610270409),(1545,1085494518957662409),(1546,1121523315976626377),(1547,1040450275608436886),(1548,8412710713540157784214),(1550,1085496717242679497),(1551,8892357585753777610928),(1552,9150301215920327696438),(1553,1085495067505336465),(1554,71032915271017248731816070),(1556,133605830860978),(1557,8892398117600668303566),(1558,1089990971155439762),(1560,12765628834750780792858),(1561,8966176092744169758924),(1562,8892389116999087227068),(1563,7084252339176946802713),(1564,1058460275534078091),(1565,5903674260600472608903),(1566,8523422704279586791623),(1567,4462655047742850250367179798225035),(1568,1058466873409265803),(1569,127008761258150),(1570,74962256293718157952106630),(1571,12765556771658043711519),(1572,7859263322892843270280),(1573,1040450275608019079),(1574,29319845686869884500394006),(1575,132506923507913),(1576,133605830910133),(1577,8929215044004330766538),(1578,8560329705971848167591),(1579,120960977158219),(1580,1441253589946695712),(1581,1026942225773822109),(1582,1040450275608092807),(1583,8966135552100313743546),(1584,134156593627341),(1585,9003002005453882687644),(1586,1121523315238314134),(1587,1062978718636040331),(1588,9187523510829668040878),(1589,1085496717980852429),(1590,1445717610041507888),(1591,1121521666105204940),(1592,1058466322848080019),(1593,75264524642109967430238414),(1594,1121521666105114777),(1595,129207381868717),(1596,8670996656319037505724),(1597,1121523865061171353),(1598,5903674262249538723979),(1599,8523368657784717525126),(1600,8966113030801896980626),(1602,616564265785070719723181252782),(1603,136903963140277),(1605,129207381631133),(1606,1121528814138753193),(1607,1094503917571096746),(1608,1026942225304133832),(1609,579421832554398342737652990090),(1611,62127843434550),(1615,73450582456301171074187318),(1616,98967590600800),(1618,75264598474123358187970760),(1619,8412683685340961161351),(1620,111230030706451772110012464),(1621,1044962122311327951),(1624,874058210368691508877979942944),(1628,1058459725174284427),(1630,1040449725315375251),(1632,981843547941068854),(1633,932341339932188702),(1634,8412701696994047139994),(1635,1085496717578248403),(1636,8929206035155875651785),(1637,114363102224523),(1638,95668787273871),(1639,121510666248348),(1640,123616834470152191827386402),(1641,9150666051479267909830),(1642,1121523315305160857),(1643,29319808829438023770046493),(1646,29319808829428677921341469),(1647,11806208973589042167833),(1648,98967590600758),(1649,133605831155925),(1650,1080977166776803382),(1651,8671005660219421343883),(1652,11744493598),(1654,10670751790),(1655,1094503917571219669),(1657,932356186829086859),(1658,981904030141407378),(1659,8670996654669232472118),(1660,120960977551507),(1661,134155184021661),(1662,12952453150),(1663,4295409694),(1664,53329938096145),(1666,70730204160228680669446282),(1667,29319845736440270149992480),(1668,34155733468823776722681870),(1669,86865042743321),(1670,62871485144761566481203340),(1671,869298643206905910),(1672,70427603630808318149271692),(1673,14765400237),(1674,932325396946477110),(1675,927828394320977935),(1676,1121529913046163637),(1678,5866708692315268587574),(1679,7674777865008324853814),(1680,869296444452053046),(1683,69823878784447326914666650),(1684,86871888756769),(1685,968388282986668167),(1686,1026941125658214554),(1688,972895730300936330),(1689,941365585442832528),(1690,7932816107058786025568),(1691,98416425255046),(1694,1094498968359354514),(1695,8486470663288824971407),(1696,1085496712611577990),(1697,1094498968963571890),(1699,8966135553749580988562),(1700,8043748777478558138458),(1701,1040455772025503878),(1702,8043645190835213647905),(1703,133605092925618),(1704,8412701704141543784598),(1705,571997215260460432664879808646),(1706,10671095872),(1707,1040450824424702118),(1708,968361341193633816),(1709,1040455773166624934),(1710,8412701699742960402574),(1711,601708682971479263127449272524),(1712,8523413693780991524998),(1713,1098998170074448028),(1714,927847086958428193),(1715,105563720744993),(1716,125908511481958),(1717,1044962121573064870),(1718,128107534688406),(1719,127008760782983),(1720,120410080534685),(1721,117657945956491),(1722,126450280030247),(1723,1121528813870399654),(1724,1040450824827379878),(1725,13577312602188029632529),(1726,62871706577752443885592712),(1727,12765628834200420999194),(1728,14631485530),(1729,13355924648408021327914),(1732,1121530461661241528),(1733,7600923336362504347663),(1734,1085481872895901865),(1737,810742502202261534),(1738,864790096045736000),(1739,1062978719373934731),(1740,1884256),(1741,1094503917571063974),(1742,1094503917638443174),(1743,995415378779332754),(1744,65289410570967669760229511),(1745,129207784399021),(1746,279807093454708262015361998880),(1749,132506923630768),(1750,12322906976431257542726),(1751,12322906976431257542670),(1752,136905507045564),(1753,435806883542358030672054009992),(1755,7969961829221736317074),(1758,1058466873409249419),(1760,711653963477475462),(1761,12987016787981905813536),(1763,65289410719586457463455889),(1765,1121528814205984944),(1767,136905036882101),(1768,10604142622),(1769,75264044968212307621019794),(1771,136905507037415),(1772,2842927),(1773,1058466322915647630),(1774,1117024664621293736),(1776,7121294485151041167390),(1777,66497856829283426775498896),(1779,9187347845151808798750),(1781,8634058125027780444298),(1782,128103306305670),(1783,133605428207773),(1784,124806650757288),(1785,1026919682631073959),(1788,1099011914909573335),(1789,1094495120471548039),(1790,8412710711340798935190),(1791,8634121186418619629703),(1792,981897975645864011),(1793,136903225057464),(1794,8855148803289835233310),(1795,810742502202212376),(1799,1116998271308144673),(1800,1089996466230231208),(1802,9187564043226314031272),(1803,1035908187906162743),(1808,1085495067438088337),(1809,8966144560948835467414),(1810,1094502817254269129),(1811,1094495120404390089),(1812,1094502817254269082),(1814,11806425149670160719904),(1815,11806208974138932191257),(1817,2398328957001978265617),(1821,8855301948225745174700),(1822,4868293345967603203088656224075916),(1825,8744693534779314937998),(1827,10551749296938616569873),(1830,1094495670428459155),(1831,1058466873409659027),(1833,74962330121229603585056975),(1834,1058466322915647623),(1835,1059696320886729280101571313679),(1836,1121530463808970936),(1837,16644276252),(1838,1085496716705767594),(1840,73450656238788712510881960),(1841,1121529912375124149),(1842,1121528813870317752),(1843,8117346603139205382289),(1844,981886983952621703),(1848,66498483964537087903039633),(1849,8117382631936224346265),(1850,71334740789450598297993372),(1852,1085494517749383337),(1853,842259452384034912),(1854,62870046285209169762017416),(1855,106394327000142494650777632),(1856,1031429878388105249),(1857,1121529912375025817),(1858,8154420235271450837128),(1859,1085496718114914480),(1862,9150566947541339070491),(1866,28913021367966735899220923645029515295),(1867,8043645193034236928064),(1868,1121528813870252237),(1870,1026919682966642856),(1872,15435980854),(1873,1884275),(1874,32342344752912628957028366),(1876,124807523311784),(1877,1116991675178483767),(1878,16644784218),(1882,1099010266178789557),(1883,7121294487350735511648),(1884,10551974491763392094230),(1885,136349105971216),(1886,136351924568119),(1887,16644522042),(1889,8670956114573656211590),(1890,8855301930079440609313),(1892,711652310518341665),(1893,16644964464),(1894,15436283928),(1895,7084400999203316408384),(1897,711654513232846881),(1901,465519862336850895076083253388),(1903,75264598406561664846864536),(1905,66800715464475091397607563),(1906,596757829619378413292138127536),(1907,1094495670428688586),(1908,1117012018358452376),(1911,1067474072664383642),(1913,136355548913776),(1915,1040450275608486038),(1916,1058470170803527819),(1917,9150553451042148909206),(1918,69823878775441777262977166),(1919,136352328040481),(1921,8855504605810728960144),(1922,564558995374124356240726499467),(1924,34564106502593652944883161886815764614),(1925,8670987639219748421766),(1927,131956832125040),(1932,10551803339584254976022),(1933,1414224295265525786),(1935,12987016787981636984849),(1939,100949475383920686996774982),(1940,68916852360328629752225946),(1943,55616380669045303061651592),(1945,68915413320603656676008073),(1947,56825306493165181198278796),(1948,1053947876525031457),(1949,120410617389210),(1950,8486367051903113371681),(1951,856725237389638869256136818714),(1952,58034269170230913495998497),(1953,62871558931738411075223692),(1954,8892389113697934983342),(1955,8892357580805170086086),(1956,1302574),(1957,7084401006901038776476),(1958,133605830647955),(1959,47153494035810483368894497),(1962,8080642289268698595479),(1963,13355924648406880313391),(1965,990912328303599755),(1967,70730683838633239379574991),(1969,7637672709877644050571),(1973,972895731106586825),(1974,12765561280206010277919),(1976,27808651527885493341773846),(1977,15436611648),(1978,16644915306),(1979,981890282486972449),(1981,1035933477612822561),(1982,27808651491859996669722653),(1984,1581102),(1986,1085496717645291693),(1987,15436824666),(1988,8966086009753687195827),(1990,15436726350),(1991,15705358442),(1995,95662813470735),(1996,16108011632),(1999,71335294236807155785498762),(2000,8855419053355559501905),(2006,136349642842136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e5a399c0890ce5 0x6544da81f305f2 0x22402985931d5a 0x7a43538327110a) (w 0xbe631e867083e7 0x7cc3908acd15ba 0x1ccc2f8856d0242 0x24c33789450b3a)) (q (w 0xe42ec85d50d66 0x14c2c986a70d5a 0x7ce19381e90112 0xa042808b191641) (w 0x261444284b51036 0x146c19381e90d4e 0x7cc33f86b30126 0x12d602986ad0072))) (q (q (w 0x206c56e850105f1 0x21043d2808b158e 0x2214266848314aa 0x17644c985d5130a) (w 0x14c2c98ead0d4e 0x143c19381e90112 0x1acc04981f30a36 0xbe625a86ad0072)) (q (w 0x137423f80871081 0x25142238ab91e8e 0x143c28d84b505f2 0x14c2c98ead03e6) (w 0x1ab401c86b30126 0xc9c4c281e9110a 0x2ef2029c0890d4e 0x135c5e18f5f068e)))) (q (q (q (w 0x22da0f9c10b088e 0x42c0f98ab9134e 0x14c04481d485f3 0x317c2f88672868f) (w 0x2241d683471336 0x261402982f90a42 0x1acc04986a7064e 0x31321a3c6ad0072)) (q (w 0x295c0908e5b0302 0x13847138ae718b6 0x16bc0f48885068e 0x261402982f90a42) (w 0x1acc04986a7064e 0x316a1a3c6ad0072 0x84c431881b0ed2 0xbe41a38a570412))) (q (q (w 0x22144c2808900a6 0x24c35381e9064e 0x14e35680390d66 0x1e2a044c5891801) (w 0x61c339877f05ba 0x37ec62f85db101e 0x296c2c286cb06da 0x14844ba8c5b0c26)) (q (w 0x7f403081b4830f 0x2df46ed8ad518e2 0x2c3462f85db183a 0xeb460281870a42) (w 0x14c4c686b112ea 0x1ab401c86b30126 0x2df43d885da830f 0x61c4d38e2718be))))) (q (q (q (q (w 0xe435980930a42 0x1ac44ba83ad0d5a 0x1b3a0c3c053131a 0x2ae434981e99456) (w 0x18ca16ec9a715ce 0x26340c3810b099a 0x24c356803900a6 0x2dec01c43278d66)) (q (w 0xd1e029898d0d5a 0xd1c72e8f8516f1 0x31bc5de81d5098a 0xeb416e83270b0a) (w 0x14c4c686b112ea 0x1acc04981870216 0x277a16ec6ad0072 0x2182193c86518de))) (q (q (w 0x21f40038f6d1bb2 0xc0c04380a90156 0x397445587e709b6 0x1dfc22e8ccb0862) (w 0x149428d8ab9064e 0x3e1c08582dd0a1e 0x1acc04985af030e 0x25d41d686ad0072)) (q (w 0x61e029898d0d62 0x146c34981e90acd 0x19c417a82bc83d3 0x3974246864503d6) (w 0x61c0dd41eb89ee 0x74a0ddc053131a 0x74e35680390b02 0xb7641d83f71ef5)))) (q (q (q (w 0x24c0dd858503a5 0x14c4c681870d66 0x61e7b58b7c80a7 0x263435889751809) (w 0x1acc04986ad0072 0x6ec2ba8a668377 0x1acc0498521131a 0x1dfa0ddc6ad0072)) (q (w 0x2b5463884bf169e 0x23242ed843113b6 0x25d45868dfb18be 0xeb40dd8c050a42) (w 0x1acc0498975131a 0x6ee35886ad0072 0x14c0dd858115d9 0x6ee3598093131a))) (q (q (w 0x26340dd810b06d1 0x1acc04986ad0072 0x1ac416e896a83a7 0x1acc049898d0b12) (w 0x1a2444f8f8885bb 0x2fdc2ed8601171e 0x144348863d0c92 0x31bc4b582dd1722)) (q (w 0x24f408581d30ade 0x1ab401c86b30126 0x26340298f99075a 0x74e0dd86b112ea) (w 0x2e3c34485251179 0x2c415e43278d22 0x173c63382890eaa 0x2e442d784bf1806)))))) (q (q (q (q (q (w 0x12343248a8f0c6e 0xeb41e283270bb6 0x1a440e981bb1f0e 0x16142b786ad0072) (w 0x25d4359809318de 0x1421a3c98d0d62 0x16142c0834710ea 0x1ac44ba86b30126)) (q (w 0x1ab401c86910376 0x7f443e4347931a 0x4845e5850f1ee2 0x35b423985db0ac6) (w 0x2bec07f85af08da 0x24c1a3836914ce 0x25d402983ad0d66 0x74c0dd8f870d62))) (q (q (w 0x263435680390d22 0x10a40fe883a868f 0x35b423985db1796 0xda45338afb01fe) (w 0x1acc049834705ba 0x1ac44ba8053075a 0xe434881d30376 0x1ac44b5898d0d5a)) (q (w 0x6ee10f87d681ff 0x25c20e9c13f1699 0x10e43d787b70fee 0xe5c49a42dd8b9e) (w 0x27b474b8bf7061e 0x227c003860105ba 0x14463183fd0c7a 0xeb408586911722)))) (q (q (q (w 0x2f42c4856f00a6 0xfdc359809303ce 0x1ab401c85d90baa 0x14940e942dd81fe) (w 0x3bf405680a90492 0x6b412441d38bce 0x272c5938141027e 0xd921a3c5e70a42)) (q (w 0x28521b2c34f117a 0x1e40ce83650aba 0x42c09f81410492 0x179c637834705ba) (w 0x79c05e858103a6 0x24c356803901fe 0x31f21b2c3ad0d66 0x197c4c743698456))) (q (q (w 0x18f43fb8a8d04a2 0x174c5c887af0f6a 0x1c1b4891d1342 0xfdc2b7805307fa) (w 0x42c16e85d90baa 0x74c2f38c6f068e 0x3fc0f380bd0b02 0x1ab401c86b30126)) (q (w 0x32c42e9439786ca 0xdc04f891d1342 0x184413a86cd053a 0x18f46f883c5000e) (w 0x2b6c0288def07fa 0xfdc2b780531722 0x31bc1a3810b05ba 0x2f42c081d30bce))))) (q (q (q (q (w 0x11342b6867f03ce 0xd9407f83970492 0x1ab401c86b30126 0x2a342028ca8806f) (w 0x174c3dd87b50ee2 0x774115891d1342 0x13241e280f10706 0x14450a8bed0c7a)) (q (w 0xfdc2b780531722 0xd1c16e819b0216 0x16040e985e718de 0x15b42f881e7017a) (w 0x24c1b280370a4a 0x3fc35680390d66 0x14945c740379e92 0x79c05e86ad0072))) (q (q (w 0xb7601b86b30126 0x2c66b480b11df9 0x42c193c32700a1 0x351c058c0b106cb) (w 0x1ab401c86b105ba 0x2f42c080ff075a 0xdc359809303ce 0x29fc09f8af085bb)) (q (w 0xe5e2908d470356 0xd94214cd690d8d 0xdc16e839706cb 0xeb435680390d62) (w 0x79c05e858101fe 0xd9201bc6b30126 0x3fc1cb85810d62 0x2f43568039075a)))) (q (q (q (w 0x2c4359809303ce 0x1ab401c86b1072e 0x2f42c080ff075a 0x2c6359809303ce) (w 0x1f443b88bb31aa9 0xff400382a90c5a 0x17540e983471c02 0x1ab401c896d0162)) (q (w 0x14c4b7858101fe 0x25a46378589106a 0x2f43598093006e 0x1ab401c8dd703ce) (w 0xde0f380bd01fe 0x2c62238d690c81 0x158a16ecbb10a36 0x28cc2b143478952))) (q (q (w 0x15b21b2cc6f0862 0x1a1c34585f101ee 0x10e60938b28872f 0x12a61ef86510dc9) (w 0x16a423f85af1739 0x1dd42d344b58b5a 0x1fd44d5847f0f5e 0x12d625a817b03de)) (q (w 0x132602a8609089d 0x27fa256c4ad03c5 0x109c22e45939342 0x16762238bc288bb) (w 0xe462e8b8d1045 0xc12309c6ad01fe 0x3882320c08b0c8e 0x366c01c46478652))))))) (q (q (q (q (q (q (w 0x16c42d98a4a8cdf 0x1cce61f87008d13 0x6743808545187d 0x1d366b983688a8b) (w 0x1d5641886b3104d 0x31bc3afc9b30071 0x20e405a86130d5a 0x3b24309c6b31062)) (q (w 0x1ab401c4775904e 0x1d340f0878b8216 0x3b24413877500e2 0x1d3626685950402) (w 0x209c3a6819d0c25 0x18f420146139d92 0xc3c0858b910706 0x20fc01c8bed11ba))) (q (q (w 0x14c35688310c22 0x3b243598ecd016a 0x3b241fe8825104e 0x381c1e284cd0b2a) (w 0x28c430983ef07da 0x3b24200881d07f6 0xb72201c221106a 0x3564146848f18de)) (q (w 0x2d44188a1315c2 0x1acc1118ecd0d62 0x88e05288271072 0xa3663781e90861) (w 0x13e44a5807d1a19 0x10c421e84648c27 0xef401c446593ce 0x100c111882e877b)))) (q (q (q (w 0x88e41a82211d92 0x7fc291809f1045 0x100e41c8d591aa2 0x100c2e1842f0e65) (w 0x88c419819f0eaa 0x10041108ec9103a 0x2842110c8350402 0x1c40d384038b86)) (q (w 0x16f46378d5e8e9b 0x943d547558b82 0x243c2268c6f0ada 0x169c60488231b6e) (w 0x8429088390eaa 0x3b3441386a71086 0x966a180388043 0x291c105874d0041))) (q (q (w 0x88441583f7103e 0x22c46d40218402 0x22c4a245a79006 0x84c4b9474d9036) (w 0x23523bac8851036 0x24c35988990552 0x1a3634680388f63 0x10b23dbc6990071)) (q (w 0x11b630f842708da 0x3ad230fcc550bf1 0xd041d846998d32 0x285401c43cd879a) (w 0x1f5e0858b908fab 0x1a023f3cc6f119d 0x884415468187ea 0x224c11380148443))))) (q (q (q (q (w 0x20961bd83b4903b 0xe2290c5210071 0xd2c01c43498692 0x1a5634a80388697) (w 0xe2343c6870071 0x176401c468b8d16 0x1a7e33b869e8bb3 0x99a418ca030071)) (q (w 0x1a1401c42678cee 0x19fe33f80388d0b 0xe2296c6770a59 0x1a5c01c46918d22) (w 0x146e28d80388d2f 0x14ba28fc51f0071 0x149c01c452f8cee 0x149629280388a4f))) (q (q (w 0xe21a8c67706a1 0xd3401c46938d26 0x20e656f8038869b 0xe22eec6770bb9) (w 0x2e4401c483b9626 0x219633b8c0e90c3 0xe243ac8b30071 0x270c01c44218842)) (q (w 0x2e605c8038910f 0xe23f8c7f10071 0x280401c47f38fe6 0x3ae07580389137) (w 0xe244fc6771821 0x301401c48b39336 0x237633b8c52916f 0xe247bc6771489)))) (q (q (q (w 0x19dc664493b994a 0x25c65c98038927b 0xe24bacce30071 0x232401c445388a6) (w 0x261667780389193 0xe24cdcc090071 0xd9c01c49b39a8e 0x270e68c803886cf)) (q (w 0x177a4e5cc9f0071 0x296401c45df8cee 0x276e6fd803893af 0xe24f7cdf90071) (w 0x30a401c4a019b62 0x28465f680389407 0xe250acd3d0071 0x38a401c4a2b9752))) (q (q (w 0x291671380389467 0xe252cce230071 0x389401c4a5b98a2 0x146028803894ff) (w 0xe24e9c9d30071 0x375c01c472d8e5a 0x2a3e6478038950f 0x3842550ce4d0071)) (q (w 0x19dc7294ab78cee 0x2b0633b8ac0958f 0xe256ecb2d0071 0x353c01c4adf9dbe) (w 0x255633b895495e3 0xe257dc6771769 0x19dc0e44b139e9a 0x42e08580388393)))))) (q (q (q (q (q (w 0xe258ccc5f0071 0x3b9c01c41898312 0x1e9e3d380389643 0xe2387c70f0071) (w 0x2e3401c4b2d9abe 0xbce33b82f29667 0xe25bcce610071 0x2e3c01c4b7b9702)) (q (w 0x299e533803896fb 0xe25c0ce630071 0xb8c01c48b19162 0x2e366ce803885c7) (w 0xe2165c2cb0071 0x12c401c402d805a 0x254633b89508963 0xe25c7c6771859))) (q (q (w 0x258c01c499d933a 0x24be33b892e92c7 0x23b2528ca510071 0x19dc29548ed8cee) (w 0x2b6e56d80388a57 0xe25c8cba30071 0x2eec01c45e38bc6 0x2e6e5cd80389727)) (q (w 0xe238cc7190071 0x37bc01c4a239446 0x2a965528038973b 0xe2569cad30071) (w 0x29e401c480f901e 0x19de33b8b4494f3 0xe25a2cba70071 0x2a2401c42f985f2)))) (q (q (q (w 0xc9e19380389513 0xe23cac7950071 0x2fe401c41bb8376 0xb5e16b80389747) (w 0xe20f9c1f30071 0xe5c01c4ba797d2 0x2ea66198038872f 0xe20e9c1d30071)) (q (w 0xd9401c4baf9902 0xb7616e803886cb 0xe20f4c1e90071 0x2fcc01c4b0d961a) (w 0x9061208038976b 0xe2487c90f0071 0x1d5401c428d851a 0x1a6634c80388eab))) (q (q (w 0xe23ebc7d70071 0x2c24440399d06 0xd5c4b94489801e 0x2a5e2908a9686af) (w 0x29524e7c9cf0ba1 0x273c1d94bbb8a1e 0x273e0c583cb0b6a 0x220443b89d10cbd)) (q (w 0x3bc0de81e093a3 0x1ba632a86e8837b 0x2d6a111c2250445 0x1ab446a4bbd89d2) (w 0x88c35688d6979b 0x2fa635688ea97a7 0x23a44758f2711b5 0xfac4a38d2097db))))) (q (q (q (q (w 0x23a40e28636928f 0x62c4ab8c310cfa 0x13142d785bf11be 0x1bfc3d088db0972) (w 0x3a8c3dd87af0e1a 0x12e447082190b9e 0x7242c48c6f104e 0x269c2b785af11aa)) (q (w 0x360a0e2c84b11ca 0x19e41fe880105d2 0x74683886908b6 0x2fb44c584831682) (w 0x297c46c888b11d2 0x173c3d787f70f42 0x236c274856f0d52 0xfcc46b401d91d6))) (q (q (w 0xa8c13f801b05d3 0xad431b8007156e 0x23ac46d801d056e 0x3a8c3548b610e1a) (w 0x28fc2df8dcf11be 0x8642e787bb0ee2 0x209c26284b911c2 0x15bc2d7858918de)) (q (w 0x72442588e5134e 0x156c2fb8ea28037 0x1b943718b710d8a 0x23946378b3d04ce) (w 0x236c3868ea284ff 0x12ec36c88eb0dce 0x17f215ac64f0982 0x3a8c15bc44d04ea)))) (q (q (q (w 0x338415a86df0d8a 0xfcc46b827f07be 0x15bc5628f5b111a 0x31bc64388e1000e) (w 0x71c475427f91ca 0x2c147168303056b 0x1dc41e283d711ae 0x72373c5cf0f76)) (q (w 0x193c26084bb0e1a 0x3a8c37386e50c92 0x15bc13f88df0b6a 0x31bc1fc80070036) (w 0x209c470821911ca 0x6e0e4884b0b12 0x99c3278bf51d45 0xb4446d401d8392))) (q (q (w 0x237c0bd8a1f145e 0x38b466e8a0d0ede 0x87c00e88eb061e 0x235442583cb0ade) (w 0x2384003801b1732 0x287c0c58e56803b 0x23ac1688d0911be 0x283c46d847f0922)) (q (w 0x1b145e386370b96 0x1b9436f83f105aa 0x1924200856f1592 0x212c1e5821f0392) (w 0xc3c15a427f91aa 0x16bc5df8ea30606 0x7447081c904fe 0x212c1e5856f000e)))))))) (q (q (q (q (q (q (q (w 0x71200ec01b11aa 0x2b9443441c58036 0x11fc24883fd11be 0x2b2437283f118ee) (w 0x6c46a856f038a 0x212c47086490802 0x1b944fb8e74838b 0x1ef4401427f8c9e)) (q (w 0x32ac17f88db019e 0xb6416f86c50bf2 0x2b2437286df19c2 0xff4434873b0ade) (w 0x236c0a785f685bf 0x12ec5b8870d0ab6 0x23ac16f863d0982 0x8dc024818104fe))) (q (q (w 0xff413b873b10d2 0x16bc2da88df1d46 0x109420088d50ade 0x212c10f81c504ce) (w 0x53e00d81c90b12 0x33a40c0814b1d71 0x1dc4394871d080a 0x209c0a785cf0f76)) (q (w 0x15bc10f81c90b12 0x6c46a884b0796 0x72200ec01d11c2 0x7600e88e518de) (w 0x9420a5c4251dd1 0x53e3fb8be115a2 0xf140bd8eef0dc9 0x53c33d83af076a)))) (q (q (q (w 0xb443dd87af0dfe 0x1c2148b9911b6 0x15bc47289e507ea 0x23a43548ea311aa) (w 0x7446b801b04ce 0x31bc42588e10432 0x7242c2858111ca 0x356c17f8428829f)) (q (w 0x237c2f288db1dfa 0x99c20988eb029e 0x86400d88d511d2 0x1604472884b11c2) (w 0x3a8c00e88d70392 0x2e541a1414f8d52 0x1ebc37f87a1076a 0x16d433e85cf0f76))) (q (q (w 0x237a0c5c18b19ae 0x19241fa818b0cee 0x235c00d88d50ade 0x212c4708219003a) (w 0x53c47281c918de 0x209c2c481c88037 0x2c0446e401b8036 0x53e3558092803b)) (q (w 0x1bc20a401b8036 0x5ae0b580d08317 0x209c46b83a50315 0xad20e2c20f042a) (w 0xdca10cc3030626 0x141210fc84b0b5e 0x12dc5978b9b0fd6 0x8de5908a450a42))))) (q (q (q (q (w 0x251c218815d1409 0x118c37284150982 0xfac4728a230172 0x251c2a5869e84a3) (w 0x7140c586e30736 0x209c40183eb04a2 0x83c10988d71096 0x21a447085030412)) (q (w 0x89467f42518402 0x9fe41388e1041e 0x235c67e820911c1 0x340447042b586b6) (w 0x31f4429888c85bf 0x10c09d858715ea 0x2034087888c8687 0x1b6c395435b98fa))) (q (q (w 0x1a9447786cb1c06 0x26403880d108e6 0x10c0a8835b026a 0x239460183430126) (w 0x4e40e7880c86b7 0x2394601835b1876 0x3440388134839f 0x16344fe435b83fe)) (q (w 0x23946018343039e 0xd0e35188e6839f 0x302c4618ccd1656 0xe6c690846300f6) (w 0xfd411a818b11de 0x140c46b83eb038a 0x200c02181cf10d2 0x212c60188e105be)))) (q (q (q (w 0x804472827f056a 0x230c12889fc839f 0x3484231816900f6 0x7140c5839b128e) (w 0x21a428188d707d6 0x71647081cf0402 0x27c0a888831119 0x27f2063c0c70132)) (q (w 0x4ec0af829b0da6 0x399c0ff833b1c76 0x140406383f707fa 0x5da128c8e50232) (w 0xff40648d131c76 0x9440ce81cd026a 0xfdc47281190a02 0x338414b817084a3))) (q (q (w 0x1c041f683ef026a 0x31c067825103ca 0x7440648b9e84a3 0x4d40ff81510396) (w 0x2394063825100e2 0x1b8c14b86c8818f 0x74409a8b9f02e2 0xd6c03881510396)) (q (w 0x31c1fb80d701a2 0x13a418784368397 0x24c2fe88eb11ce 0x2714581867311de) (w 0xe9c148829f00fa 0x33840ee8173052e 0x399c739810f1e5e 0x236c09a8151111a)))))) (q (q (q (q (q (w 0x29404c809f1172 0x31c0e580870146 0xfdc46b88e511c2 0x399c7398ce08147) (w 0x28c01d804102a2 0x28e0e78201038a 0x28e05182b51095 0xfdc46b822511c1)) (q (w 0x209c68580a3104e 0xb7c40140a38146 0xe3406f40a38146 0x23408140c791ae) (w 0x27f40e4810a826b 0x26ac52f864082a3 0x180430484ee838b 0x73e1f580508397))) (q (q (w 0x27f2128c29702a5 0xd3a13fc98d0b3a 0xad656186e3076e 0x12a216fc0531d7d) (w 0x98c4c682df05f2 0xcee35980930d5a 0x280417c83df1201 0x1944131833b15b6)) (q (w 0x24c02986b10d5a 0xb6460f433b8d66 0x19441318adb1402 0x2794522884c86b7) (w 0xd6c4c682df0952 0x1ab435980930676 0xc7c70a433b84c6 0xa0221bc25b1b96)))) (q (q (q (w 0x2be4428840d0d4a 0x234c3e08c030086 0x118e10085c7122a 0x12a6197807b01b1) (w 0x12a400983351b19 0x300c280804308c6 0x8043e0891511a6 0x2ec06b44638b8a)) (q (w 0x308c30b847b08da 0x3a1c4c085010ed2 0x2c19b83f5174a 0x11b61f58413001e) (w 0x21cc1cd83a10025 0x76c07a8a4d08f7 0x11b41058083021e 0x118c1f580a30676))) (q (q (w 0x8042e285c30b8e 0x82442c4083801e 0x230a231c96910f6 0xcdc28084310086) (w 0x13be19b8a6e88db 0x4dc281c6b310a1 0x291c236811108f6 0x34a4277808508c6)) (q (w 0x28c19d800f0402 0x1a2a282c0831ace 0x34dc09b88510d56 0x44429d854708f6) (w 0x141443b8ed308da 0xcec23184ef010a 0x20c6b38d290146 0x20e100800b001e))))) (q (q (q (q (w 0x4464c8803b02f1 0x11ee1cd83a10021 0x10540bc83e51e65 0x1524088876508f6) (w 0x10c3f041118a82 0x444280843108da 0x118c04188771da6 0x80469484ef066e)) (q (w 0x4466b380a30676 0x19b400882a102f1 0x1b7453983e503aa 0x1e7a1f2c47b082a) (w 0x36ca282c8a50412 0xec2368e850056 0x291c1f280850a0a 0x13bc051833b0222))) (q (q (w 0x359c6948463066e 0xb7a042c0830402 0x84c00a41118826 0xfcc0884337914a) (w 0x161c26341118146 0x1c47a0802b101a 0x1da459180d703ae 0x10c04280830402)) (q (w 0xf9610a87c111a6 0xcd46ca840d1c1d 0x12a42e3821507ca 0x2143e088d30086) (w 0x4f445243e58402 0x10360eb807102e6 0x76c09e8e7b153d 0x32841f6811706d6)))) (q (q (q (w 0x10345918531066a 0x234c02184a90b86 0x1f0428083e50402 0x17142e380830862) (w 0x2222206c111010a 0xb6c32b81470cca 0x20c19a8ca106d6 0x80404280430952)) (q (w 0x5cc01588a485b7 0x2c8c06b81d700e2 0x10c100840d05b6 0x1f0428083e511a6) (w 0x17142e380830862 0x2922041c111010a 0xf94041858d0b0e 0x1f0446984310a02))) (q (q (w 0x2142e385c50222 0x12a40828e0e8107 0x1f0446985010086 0x20c21888770402) (w 0x44404285c50b8e 0x3a041f58a4c8107 0x20e042808312d2 0x354a042c6ad0145)) (q (w 0x11ac6ab41118012 0xf960f38a4685b7 0x34468684790ac5 0x118e09f8d34881b) (w 0x244a10bc225042d 0x85e1108217186e 0xd0e4728b2d0685 0x16fc1a18ba91319))))))) (q (q (q (q (q (q (w 0xd0e47788e50b76 0x9458980f714b1 0x31bc4c6446d9366 0x12a62908b2711ca) (w 0x23ac401839501a5 0x131e47284e909d6 0x28c2638b590ba1 0x236c032805f11c2)) (q (w 0x2324446843308de 0x291425489db1166 0x2c9c21885af08fe 0x148441d85a91072) (w 0x11b4012834d06ce 0x27ba254c8e50bb6 0x239423680250962 0x22345d084a88963))) (q (q (w 0x2c9c63789db165a 0x11b4012834d0a42 0x20146fe44c791ca 0x23842e785bf0f76) (w 0x272c43489db0ade 0x148405181b3035e 0x6be2d788e508da 0xcc2fd83430951)) (q (w 0x239452c8a3315c6 0x131e29087f1098e 0xfe45d081110951 0x148459384c7111a) (w 0x23942368025069a 0x5ec0d744a98fe2 0x2a4a0d7c4b10952 0x5ec2ec8b2f108e)))) (q (q (q (w 0x13a467b44a98b52 0x176c24888e116b6 0x2bbc219844d11b6 0x148447280a30ada) (w 0x15bc590847f035e 0xb4467b44b193b6 0x239424b849111b6 0x23844ed856f1642)) (q (w 0x21a40f689ab0f5e 0x12c409080a30282 0x131e29085a902f6 0x236c5b082d111d5) (w 0x12a45498b710296 0x2d7427084c70bb6 0x7b44d588e10f5e 0x48409e814110d2))) (q (q (w 0x243c4ed856f0962 0x16a40bd81af0146 0x2ef447044a98a42 0x11442f8866b11d6) (w 0x10c45b8848b11b6 0x11ac2b7854313c2 0x15b4586868b0866 0x12a444680f501f6)) (q (w 0x2c842d4847f00d2 0x6bc29088e50146 0x114647289e501f7 0x6cc1248ae31bfd) (w 0x235c1c888b888d7 0x50c1f9877707fa 0x2a5c23f800917f6 0x1d4c2f7846b1072))))) (q (q (q (q (w 0x222c47183430bb6 0x1dc427481af0a9e 0xb443d78a5f0f76 0x28c2b788db11c2) (w 0x23bc2c38a7f08aa 0x11442128dfd0b0a 0x1c14472852101f6 0xaa4676439181f6)) (q (w 0x23a478c862d10d2 0x17542e183431096 0x1fdc3dd8729035e 0x236c47082d10f5e) (w 0x209c2c280a30ade 0x10946fe81210b0e 0x239429080fb08a2 0xd0e475839111aa))) (q (q (w 0x5ec62681f910d1 0x4841a1847f0e32 0x13a422884251bfa 0x16bc29080a311d6) (w 0x236c47280fb11c2 0x7545c588d68687 0x16bc0cf83f71096 0xe4607d88e10ade)) (q (w 0x21a40f681211831 0x1ca4290817b0722 0x239447085cf0f76 0x3ec2d7856f0146) (w 0x2d2c382439191aa 0x17aa22ac0a308a3 0xfdc0ea88d70606 0x31bc4e2845510d2)))) (q (q (q (w 0xe4452c8b270242 0x1ca43b8852111aa 0x239447085cf0f76 0x3ec2d7856f0146) (w 0x308c06341d58686 0x6140f8804f1006 0x2714090882703da 0x12e45198a5918de)) (q (w 0x222c471847f0b4a 0x1ca43b889a711b2 0x23842e787bb0e2a 0x16bc2b780a311ca) (w 0xfec43488db01f6 0x1efa063c34303aa 0x1c640bd81ef0b9a 0x7541fd8869018e))) (q (q (w 0x23842e787bb0e52 0x3ec2d7856f0146 0x48409f862a818f 0x169424c8a590492) (w 0x173c3dd8729035e 0x15bc05188e511c2 0x21c06380fb0b5e 0x6ac43441d5921e)) (q (w 0x5ec5a781ef0492 0x21c48781d51072 0x1ca44d381af0512 0x239447085cf0f76) (w 0x3ec2d7856f0146 0x313443440c7818e 0x223468f81ad09c2 0x238456a8c7102f6)))))) (q (q (q (q (q (w 0x14840518bb10bb6 0x276c07d85af035e 0x7560638b0d0242 0x1ebc5078e7f11c1) (w 0x21a44258b4b1356 0x2e840d6880f11aa 0x16bc05180f5111a 0x2c3409089db01f6)) (q (w 0x17640c3857511b6 0x148406381d5035e 0x24437a81e2830f 0x13542e784e3012a) (w 0x26ac3c787af099e 0x114446a43438e4a 0xd0c59488b907f2 0x28c46c888b11c6))) (q (q (w 0x48421980fb0b5e 0x11fc0ea88b311b6 0x21a409b882701b6 0x12740d78249027e) (w 0x276c58681871072 0x176a0c3c8e1018e 0x6bc4728187187a 0x31e06388b301f6)) (q (w 0x28ac3488c4f1435 0x31bc04940fb8c86 0x61e47286ab0392 0x27520d7cb6512a9) (w 0x2f6c167828b06b2 0x13a45c189eb1c5a 0x1ed454687bb0ee2 0xa2e17481d585a2)))) (q (q (q (w 0x2394214867704cd 0x1aa40a781870856 0x322c7cf42e99d46 0x171c24886491b7a) (w 0x17340bd8b468687 0x28c6b88cc510d2 0x2edc46b439191ca 0x23ac1e283eb05a2)) (q (w 0x12dc25d8b610dca 0x2fd2228c5c70146 0xe4427488eb0c9e 0x236c1a1826708a2) (w 0x6c2b78ea305d2 0x22e40c3842511c2 0x29844c542e98392 0x236c275808d0ba6))) (q (q (w 0x99c75185ef0852 0x23aa1a1c8b90146 0x174c58384e10cea 0xc34203876f143e) (w 0x33841e283eb11ae 0x19246458ac90dca 0x10ac1a185c70146 0x2d8475143439172)) (q (w 0x238427488eb0c9e 0x3a8a1c8c4e1030e 0x99c22ac6a90852 0x61c215848d08d7) (w 0x12743868ea0893b 0x724270839111b6 0x2c2c1334391829e 0x10ac4f38455088e))))) (q (q (q (q (w 0x11447cf449d9d46 0x171c45c86491916 0x15fc1e28a2488a3 0x120c6c1867b0cf2) (w 0x151422888e91732 0x236c3ec8dd10456 0x1bfc3d087f7093a 0x1eec3d78ea30e52)) (q (w 0x200c03e83910ba6 0x237c0e485890686 0x28c2b788d505d2 0x171c45c88e111ca) (w 0xba60a781870036 0x28c44588e30515 0x11ac46d428b875a 0x10ac4c088eb0516))) (q (q (w 0x238445c88e5084a 0x19240a7856f037e 0x171c17483e10dca 0x71a145c1870036) (w 0xfe414542e98652 0x23ac17488028687 0xe4646d84e909d6 0x19f422b8ad10761)) (q (w 0x1eec37f859f177a 0x1ed454687af0f42 0xf1478d445185a2 0x23a432486e50c6e) (w 0x1a24228847f0906 0x235446c88e30b5e 0x28c16887bb0dfe 0xed416382ac88a3)))) (q (q (q (w 0x3db4618867d0762 0x1bac379873d08a2 0x1ebc09186ff0f42 0x13a41688b5d0f76) (w 0x25404882e911d6 0x21c77e88db0b4e 0x239405188d91116 0x209c75181950856)) (q (w 0xd0c46a814f0b12 0x23840c382e710d2 0x3bf2156c28b0ade 0x13cc46d8803014e) (w 0x138474c88eb09d2 0x65475182ad168e 0x238447280a30ade 0x21a414581870856))) (q (q (w 0xab60a7834311aa 0xba627083d30721 0x61c00d85c1035d 0x7c4092818c835f) (w 0x1f40698087168e 0xc6410c88030de2 0x303420383930606 0x1ca446c888b11c6)) (q (w 0x174c3dd877119be 0x195455b418d8146 0x6341e286e5077e 0x99c13b873b0e2e) (w 0x1624413886911ca 0x6bc475801b0b82 0x23842b7818705d2 0xfd446b834311aa))))))))) (q (q (q (q (q (q (q (q (w 0x3a8c15688df029e 0x744265418d8516 0x2c3c24886491472 0x61c00d85c1031a) (w 0x33820c6c2ad11be 0x25742ad83ef086a 0x12dc4728ac91486 0x1094751818d0982)) (q (w 0x61c00d85c10516 0x7240a782ad11be 0xd4200dc28b07fa 0x3d3c449418786c6) (w 0x22941138892831b 0xf40b84015802a 0x2e1c1b682cc807b 0x6be192831f1cca))) (q (q (w 0x1b520e8c81902a5 0x17a42f383f9006a 0x2394131826504be 0x29443ad8a40806b) (w 0x1ab4472421984ca 0x23fa10cc3ad0432 0x370a01ac219006a 0x3d0445242198b5e)) (q (w 0x98e3e0809d04bf 0x3d1a132c9e701c1 0xa2e01a845d13d2 0xab604e89e709b1) (w 0x24444898bc5109d 0xc7e0ca878285d3 0x17bc4978b2b05b9 0xc7e18f89b48687)))) (q (q (q (w 0x99c595851f0861 0x17fc55d8aad1296 0x7721a8c0350056 0xab21c8c05f00d2) (w 0x8bc32642ad806a 0xc41a885108727 0xeb607c81470066 0xc4228c66f0a21)) (q (w 0x24294842b094a 0x14bc015803309be 0xeb607c8147075a 0x11f455f85e30c35) (w 0x95c12c84310086 0x50c12282550492 0x27cc2ce80e11616 0x15842ae80f913ce))) (q (q (w 0x38601a83ad0a36 0x2a043928a8309cd 0x1ac4409445783e2 0x21c22b80a30426) (w 0x9bc30187468427 0x21a443e8881110a 0x352a109c0870426 0x2634137cc250bb2)) (q (w 0xeb42ae8561027a 0x11ae2398a6688bb 0x126c31b84c10862 0x146c0598a75136e) (w 0x95c2f140b3806a 0x117405980ab04aa 0x3842b0855d01f2 0x117601a83ad027a))))) (q (q (q (q (w 0x3aa423d8f051ac5 0x84c43b449d806a 0x12743e089a108ae 0x1c05984e10c7a) (w 0x135c31b867f1e06 0x2af414580ab00c6 0x97413082590936 0x3e4090808708ba)) (q (w 0x4f413780e10a36 0x2ce1d6855d0ac2 0x126c070ce171119 0x4f413780b309be) (w 0xeb42b0855d01f2 0x19bc533898c8167 0x252c21884730062 0x277c28d85610056))) (q (q (w 0x157407c80b30286 0x772059c035075a 0xcdc3b242138462 0x2a442ce8ea284df) (w 0x14ec07c88ed0fbe 0x15742b080b310ca 0x96455b4337875a 0x3e409e825504ae)) (q (w 0x115e01a83ad0166 0x2bb46ad862f0dbd 0xac27f84df0392 0x23b422b81431a56) (w 0x2cc432853b01f2 0xcdc1d6855d0ac2 0x83c41440b397ae 0x32e4059445790d6)))) (q (q (q (w 0x2ce1d68561066e 0x2a340f88e0513a1 0x17443dd87b50e52 0x9a42e18d29129a) (w 0x18dc59585af0c7a 0x289c2ee80070b56 0xe04289806100c6 0x138455d8087092e)) (q (w 0x18ea19bc035162a 0x279c19b82450492 0x125c58a802b1e8e 0x2cc29085191576) (w 0xeb42b080f90242 0x356c75140b3806a 0x99c22ecbd7066f 0x12761d680b30a42))) (q (q (w 0x158424e8cf308a9 0xeb429082670a32 0x126422e44558166 0xeb4290826708aa) (w 0xac39f44558166 0x21a4358887c8057 0x143459580b088bb 0x15745e185ef17ae)) (q (w 0x299c05e449d8ac2 0x146c2f780b108e6 0xa4436880bc8953 0xf0a258c2790be6) (w 0x218405e44c7878a 0x2cac21884c1097e 0x330c6b0867f0962 0x146c24e80090952)))))) (q (q (q (q (q (w 0x15745e1886901f2 0xd41d6845d0ac2 0x24f45ee8ac68953 0x12c601a842b04ce) (w 0x12c4267c6630dbd 0x23b4133853b0bee 0x11745e184a910ca 0xeb42b0855d01f2)) (q (w 0x235222ec4550166 0x17da254c8df063e 0x22a47518267099e 0x12a2258c8650856) (w 0x358413e44a98d5a 0x133e01883f904fb 0x133c25483f51acd 0x11fc034839304fa))) (q (q (w 0x12c4548809d09be 0x34c401881431152 0x23b422e850f0242 0x10ac059826701f2) (w 0x1584432853b0a7e 0x9f622a83ad0aba 0x2c22254c05909bd 0x9f419b44b180c2)) (q (w 0x9f605983ad04ce 0xa4440186d11d75 0x9a42f982791182 0x18c1f083c2866f) (w 0xfcc4d083370686 0x1c6b086850cfe 0x146c1458bc307f2 0x240a181a50726)))) (q (q (q (w 0x158422e827d01f2 0xcde09083ad0aba 0xcdc1c9c0c11319 0xcde13e83ad0aba) (w 0x9e2132c03504c9 0x11d40bc829107f2 0x17bc00482dd0686 0x1a1426344759786)) (q (w 0xba46b08ad9142e 0x11d404380ab00c6 0x146c14580090472 0x12c41f98bc309c2) (w 0x48419b82650726 0x146c22e84550aba 0x50c1d6856104fa 0x17f211cc0f90012))) (q (q (w 0xfe401c82791bba 0x47c12e83931786 0x47e28d828b0012 0x78403b86670951) (w 0x1872132c1a507c2 0x56c08f826513ce 0x15842ae823902b2 0x50c1d6827d0a36)) (q (w 0x47e01a80f90012 0x1c41178f431155 0xd44f3809d055a 0x1ac34283c282b3) (w 0x299c4c68ae10222 0x10c423983e107f2 0x69428d84dd097e 0x2cac648406b806a))))) (q (q (q (q (w 0x35d2117c0351786 0x8bc52e8f9904d6 0x26843d78a8104d2 0x7c400383f31356) (w 0x56403580870156 0x1ae2d7851b0516 0x172424784bf09ad 0x1574090811f00d6)) (q (w 0x9f428d845d08aa 0x240a183ad0ac2 0x3dc47c3406b81f2 0x47e2d7850f10b6) (w 0x299c75f8f711d59 0x2f0c25f843108e6 0x146c28785af023e 0x304756411f806a))) (q (q (w 0x117413e806b023e 0xeb42ae856108aa 0xdec40141598242 0x198440a8311076a) (w 0x263c1bd8b96845f 0x35ac300822f11d6 0x2b8404385a304d2 0x33cc0038393032a)) (q (w 0x11fc3ac8a8d0e86 0x26d418f87210e4a 0x8e60608ebe845f 0xc7c117847f0559) (w 0xa2c28781590472 0x9f4035811f0a36 0x1584059845508ba 0x56609083ad0aba)))) (q (q (q (w 0x56427080c104fd 0x117413e806b023e 0xeb42ae856108aa 0x3d0c218406b8242) (w 0x274156848f00be 0x2761f987c080bf 0x17e01a89e700bd 0x358208fc0ff10b5)) (q (w 0x1b3c33f811f07ea 0x2743538775074a 0x804051805f0f82 0x3e4004814300d6) (w 0x9f428d85610aba 0x16bc060406b875a 0xd455c8aac813b 0x3e401580e082b3))) (q (q (w 0x127405984550ac2 0xeb413e851b00d6 0x1ae35988e08057 0x13340ac85390c65) (w 0x8be2d08d9e8167 0x1664356809d0169 0x143c4cc87670f42 0xa2c356851a8473)) (q (w 0x12644ac823912de 0x24c2ae856108c6 0x244c41a838900d6 0x8e623f802b11c2) (w 0xaa132c3fd1ac1 0x1574319427d816a 0x9f6314827d099a 0x287c2e986331841))))))) (q (q (q (q (q (q (w 0x1dbc54a8f4884ff 0x138427f880304fe 0x158444680a909ba 0x3e426681410aba) (w 0x1aac28f427f8056 0xcc0ac894b094a 0x24c0a28d73015a 0xac07c827d04fe)) (q (w 0x2cc0a241598472 0xe2441140b381f2 0x1584367826d111a 0xe3405981410aba) (w 0xac07c81590706 0x15743198a528167 0x235c31480b3099a 0x331c29440b38166))) (q (q (w 0x2cc24b80f9045e 0x5640a08d4082b3 0xac07c80b30936 0x3e463f80e08167) (w 0x3862ae802b0282 0x294c0acc0e311dd 0x362405e8ecb04db 0x138400382790522)) (q (w 0x99c33f82dd07fa 0x17bc2ce834304ca 0x2632132c0a903ce 0x10c426e8ea308d6) (w 0x123c1328ea30a36 0x158407080a90936 0x8e401581410aba 0x3412059c0350166)))) (q (q (q (w 0x2b4018851106a2 0x3e40a280330056 0x14a2070c0b31ae6 0x114211cc42b0916) (w 0xcc07084970a5e 0x3e405981450062 0x2de2019c02b07ee 0x14bc12b825504b2)) (q (w 0x4e407c84970936 0xd401580330276 0x38636789fc8167 0x16d41c183cb0375) (w 0x384470884b11aa 0xe443598a3b1b02 0x14f41fb83fb03ea 0x14bc29484a50a7e))) (q (q (w 0x8e411780930b1e 0x3e401580330276 0x1acc44640b38166 0x4e404980b30932) (w 0xac07c80330276 0x7e40fe8d5c8067 0x1442059c0350056 0xcc05940e18d06)) (q (w 0x14bc06089f88167 0x3e42b080931b3e 0x137a059c0b30b1e 0xac01980b303fa) (w 0x1dfc28d86c68067 0x1ab435986b110a2 0xac07c83fd0492 0x2ce01a80330146))))) (q (q (q (q (w 0xac05981410c51 0xe42059c0330146 0x13f423288ab0a7e 0x252c1fb8a09042e) (w 0x35cc2b084df09ba 0x2cc05480330402 0x18a2059c0350056 0x28c01580b30276)) (q (w 0x160c4f1402b8066 0x231a019c0350abe 0x2ebc0ed40b38056 0xac5d88ea281f3) (w 0x31e209cc009028e 0x176c1f58c030172 0x2ec409c83f31632 0x51c0a1802b0166))) (q (q (w 0x2eba059c0350012 0x14dc1ea870d1d46 0x123c11881db0426 0xca09cc03500f2) (w 0x5944e2813900c2 0xac059815f02ce 0xd40048143028e 0x300c1f581b68167)) (q (w 0x8c40d281a7006a 0xfac0ed41398b0e 0xd44e280790462 0x50c0a3815f0272) (w 0xa643cc41398012 0x240a181630462 0x57e01a8772828b 0xcf20b2c52d0215)))) (q (q (q (w 0x76c03b807107ea 0x58c0a28f0502be 0xd400481430462 0x5e4453847a828b) (w 0x240a18231028a 0x3a8a0a2c0350272 0x3a8a0b1c10b113e 0x44601a82670222)) (q (w 0x12e4218840302c5 0x8cc05b81e100da 0x105418d807705a6 0x3cea05bc0350462) (w 0x3b0c08841638a42 0x16aa088c0090926 0x3d5423e416783ae 0x59c0f08c5b0a12))) (q (q (w 0x4640ad81630222 0x44190829b046a 0x8c40ae8415022e 0x31ec0e44111806a) (w 0x1e477181e082c7 0x11f4221898c82cf 0x31ec03c85090862 0x4440b1810b03c2)) (q (w 0x2dc00882350536 0x2cc1188147082a 0x45c0ad815d0272 0x240a181450232) (w 0x3dd203cc3eb006a 0x3ab475f8a8f0206 0x58c63d898d146e 0xc0c0038d17123a)))))) (q (q (q (q (q (w 0x105414d8321082a 0x2de11883a1046a 0x6dc08b8d130021 0x10540c586ad0216) (w 0x6da088c0350462 0x8c40ae83a502a2 0x1e41f581a5034e 0x44400481430166)) (q (w 0x69403383eb016e 0x4e403c8069034e 0x2cc0048143028e 0x4430482ca80f3) (w 0xcb4356811f05be 0x8c420a83f30316 0x42a05bc03502be 0x1dc16f81e5018e))) (q (q (w 0xe9423d81c907e6 0x8c40af80b702ba 0xccc3cc4077806a 0x1e411880770742) (w 0x240a381430166 0xe9435387ac80ef 0x1e603b813d111a 0x36da059c13d04ad)) (q (w 0x59205bc03518de 0x10c2088c42b0b82 0xd44e24139806a 0x51e01a8ae6828b) (w 0x15920adc03513c9 0xd44f1415f806a 0x4e01a801282c7 0x32008c0350021)))) (q (q (q (w 0xd45f1400d806a 0x6ee01a8c6e82f3 0x22da117c03517b9 0xd44d34239806a) (w 0x9f601a893a84cb 0x2ac213fc03518b5 0xd463a428b806a 0xb2e01a8970855b)) (q (w 0x219a16ec0351aa1 0xd460142e9806a 0xc6e01a8ca68623 0x3572190c0351425) (w 0xd43ed432d806a 0xcde01a8a428667 0x349a1a1c0351a59 0xd455c4351806a))) (q (q (w 0xe4e01a8dd28723 0x37f2064c0350191 0xd451543ad806a 0xf5601a8a58876b) (w 0x2d4a201c0350e59 0xd455b4431806a 0x115601a8efc88a3 0x1fba22ec0351989)) (q (w 0xd4794446b806a 0xe5601a839488eb 0x1402247c0351659 0xd42dc449d806a) (w 0x12a601a87fa894b 0x1d3a258c03516f1 0xd429b44c7806a 0x135601a8788899f))))) (q (q (q (q (w 0xa22171c03505c5 0xd474e4289806a 0x137e01a89e689b3 0x21e2061c0350185) (w 0xd41c044e7806a 0x13be01a87068703 0x27ca27ec0351709 0xd46f94501806a)) (q (w 0x143601a8a268a0b 0x2672289c0350d8d 0xd41024529806a 0x14be01a8a18840b) (w 0x2dca298c0351321 0xd42f14537806a 0x151e01a8b928a7b 0x26022a4c0351549))) (q (q (w 0xd4598454b806a 0x158601a8ace8abf 0x2d122b2c0351795 0xd41ba4575806a) (w 0xbe601a82f886eb 0x7ca16bc03505ad 0xd45d441f3806a 0x15a601a85688b1f)) (q (w 0xd922ccc0351869 0xd41664365806a 0x10b601a842c859b 0x215a2cec03513b9) (w 0xd414645a1806a 0x168e01a8754851b 0x1f9a232c03508c9 0xd424445a5806a)))) (q (q (q (w 0x8de01a82368913 0x11ea2d3c03515f1 0xd4236447b806a 0x3ee01a80fa88db) (w 0x252201ac035035d 0x1b2c0dd806b80d6 0x14450084c50d22 0x183c146806a835f)) (q (w 0x14450084c5035e 0x55422f815680d7 0x2bac20341af895e 0x15bc04e445f90da) (w 0x27ac1bc88d8813b 0xaa447983f31216 0x1bf43b381f10c5a 0x1d043a289c7159a))) (q (q (w 0x2362257c41d0832 0xddc46c437f86fe 0xfcc485837f14f6 0x12bc4ff88f305de) (w 0x20b42c48ef685df 0x49c49089291262 0x228c35886a70242 0x1f3c394879103e2)) (q (w 0x1acc49184190fa2 0xfcc485437f882e 0x24c2177c2ef061e 0x1ab435383c51402) (w 0x228c3c98771080a 0x1d8440583851242 0xc0c18683091012 0x225420f8419082e)))))))) (q (q (q (q (q (q (w 0xb32184c92d0c7a 0x20b42c48dcf1032 0x1ac410689311252 0xfcc48583090d4e) (w 0xa9c35989230676 0x18b4177892d0c7a 0xdfc3b5841d0832 0xac77b42ef8c46)) (q (w 0x14c47943099762 0xe1220fc3f3070b 0x854493438587f2 0x21bc04b82ef095f) (w 0x242c02988f307f6 0x107c4908385000e 0x107e0dd830885df 0x24c449185b99372))) (q (q (w 0xbbe17786a70d66 0x171613f81a303bd 0x178e2ec8c6b0b1d 0x179e20d8419188d) (w 0x248c304861f0481 0x1a9c35985d91262 0xe14177892b0d5a 0x51c0908c4c8483)) (q (w 0x9043588928828f 0x242c257886e8483 0x24821c2c3fb05df 0x21bc0dd86310612) (w 0x24b41c283fb0ebe 0x1ac4494890b0482 0x1acc49186a71262 0x156c2338a10870b)))) (q (q (q (w 0x14f42a387d50c22 0x119e1ef83db076e 0x24a44988923070a 0x1ab435886a70d66) (w 0x12be13a866e870b 0x249a1c2c385117d 0x17a620c84171346 0x226c2df8239091d)) (q (w 0x189c31e86df0fae 0x1a442f4878d159a 0x17a6490841d0832 0x24aa1c2c3f30709) (w 0x17a449645eb9eae 0x2a1c49545e98482 0x1ab435389310bd2 0x17a62668385023e))) (q (q (w 0x17a62f486b31245 0xc242c081d30851 0x1ab435980bd1246 0xe140f3811f0d62) (w 0x17aa2f9c5e91242 0x83c04385d906fe 0x249c416894b0852 0x111c2c481bb0b02)) (q (w 0x1acc49889230612 0x47c35886ad0d4e 0x23cc45f841d0832 0x21bc2f48921070a) (w 0x25d4289437f8be6 0x23221c2c5d90612 0x148424b83370e72 0x2bc2248162883b))))) (q (q (q (q (w 0xc844d189208853 0x1e9404381210f1e 0xbbc2f38841063e 0xfd41fe88f310de) (w 0x106c20c841707f2 0x24a41bf8241125a 0x106e35989230d62 0x256c224cdc1164d)) (q (w 0xc245a681bb0b12 0x22cc2f88a668bcf 0x179c4908bbd0ade 0xfd41fe846d05de) (w 0x24b420c841707f2 0x1ac4494837f0482 0x249429086a71262 0x1ab435989230836))) (q (q (w 0x16ec1174241924e 0x16bc270814685df 0x90612088d8828f 0x1a440608c610375) (w 0x105e1e5853486ff 0x1066048819303dd 0x48e120812302fd 0x19c20bfc10b06fd)) (q (w 0x26b4202441b893a 0x26fc0f7453583da 0xb7629182dc8bcf 0x6d62d58cf90369) (w 0x9122f4c56f0b9d 0x265450845eb8a4a 0x25d45bd45f395be 0x89c4de826a8bef)))) (q (q (q (w 0x2c345ab858e8bf7 0x163c60b45ff8bb2 0x312c2f546038272 0xee47a245eb8ace) (w 0xef416586430dca 0x15b431c852102ca 0x2e8c4c2858f08aa 0x312c2268d6f04ee)) (q (w 0xb2e2ec80090016 0xac431a82730861 0x1b0a139c5f5141e 0x1fb41d789a50716) (w 0x1ebc3d986ff14be 0x174c52b438b8f76 0x28e448e83c50716 0x34e31c82a301a6))) (q (q (w 0xac621286150561 0x5c410082fd01a5 0x1834150829b053e 0xac431a843107ea) (w 0x1a3c1398b8d0c02 0xcfc1a580f10866 0x29e4346856d15ba 0x9140a5856f0a4a)) (q (w 0x125425c87d70bd6 0x11fc25b848d097a 0x109431c864901d6 0x176421085ff0c06) (w 0xfec44040d38596 0x9161fd890481d7 0x23aa139c22b1175 0x25ba14fc9530d66)))))) (q (q (q (w 0x162441f42a19d8a 0x1b645518b5e8563 0x2f545f3433f8c7a 0x1e4c2a985d28717) (w 0x10c62b985d2875f 0x1321bac38b06e9 0x1aa435889cb018e 0x12fc03a438b8d5e)) (q (w 0x30e224ac10b0b92 0x113433744b789be 0x2b82018c2cb0062 0x12ec43042cb9a0a) (w 0x12ee2238cd28973 0xada2a9c69b0271 0x6cc3c342b78c22 0x3bcc5d341b18362))) (q (q (w 0x124419b458f97e2 0x163c2b38b1b0376 0x2e9a2c7c0fd01ea 0x163c4a98f0f0d56) (w 0x26242ed838a8b1f 0x23aa1c5c00f0016 0x17ae0d58881024e 0x16bc2db8bfd0951)) (q (w 0x139427187af0b9e 0x17ac0f68b5d1356 0x15bc1c58cbd1282 0x15b42b38b1b0866) (w 0x5ec4bd88ad01b6 0x217c10480fd01ea 0x9040d588810346 0x1c5c96f0b1e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4036862325767564787853464871448049601174822926),(2,297137347494770285183347638311),(3,1425454),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,7084207329024163233825),(13,14563565622),(14,8117553800061971415155),(15,71946493676246668789299004826024402958),(16,986406526094942232),(17,515043509127709532471063355532),(18,1017933926738837618),(19,8892371093803142553798),(21,14161666199),(22,571995099381985655736910594162),(23,118761685377159),(24,1058472920454586482),(25,8006855315719552426126),(26,9187564043225642967215),(27,977368534273679392),(28,1121515066619011186),(30,55616823422429918951276679),(35,128102769434758),(38,14362820694),(40,136903963148402),(41,16173719607),(42,1121528813870252205),(43,8855432564711244300430),(46,6494024117452704669832),(47,64080706283422559432220811),(53,9187518983587855482976),(55,12953460790),(57,53199119357152700186869899),(58,936862535705043083),(59,7121154867514808877195),(60,532372554389516886399893299346),(63,7564029863616033464461),(65,132505983500321),(66,942113),(68,1121514518809403545),(71,132506923434153),(73,1753174),(78,136896848830553),(80,1040445877024596103),(81,442401),(88,69823399137573463825432678),(89,7932879158553416450186),(90,16644300855),(91,75263565316830443770937490),(92,968391028410359922),(94,16643448862),(95,117658348617751),(96,136903963377778),(97,8523382166934332252302),(99,120410952581174),(100,14564335804),(102,120960306487484),(105,1058472920454709362),(111,239478555724302879372056982676053456799775627191435274),(112,15436832979),(113,36574175444396339576037408),(116,1271288134118283426971757827006145081196797986),(117,131953945608222),(118,127242468005662085500534803),(119,8117414157133615882380),(124,36724183150137125279674021253550801010),(125,1121528814138777714),(127,15435522103),(129,264946674421302480245042307086),(130,1121528809910419486),(132,1080969475833340078),(133,995415378846400626),(134,390660774542806199975480254115423709274138),(136,66801084584032741841150098),(143,15436562487),(145,15089589791725851959306),(148,267427390608980068933149515790),(149,1040449725517127703),(153,118477903405421912725274630),(154,264946674421302480245042307089),(156,14228750536),(162,119311441690777),(163,547234484875516184432147161114),(165,136354006147224),(167,1753203),(168,136354274689230),(169,9187523502581048737944),(172,614052415218981403631745884192),(173,14832853192),(175,7933045819780329840787),(176,6775032974612055878588697816588302),(177,977397681265098894),(178,66801195282514881545879698),(179,507612241893141447603477659787),(181,537328847096122236276697055372),(188,1121526064285843656),(190,106108173934607),(191,9187564036078750515314),(193,8043618172539943247899),(194,3579082724901046706193),(195,103916332540019),(196,8634067138824910782578),(197,869298094524858422),(198,58034195383254618657792033),(203,7969961829223145652376),(204,1121528813870317781),(215,209530010150096005081521412084636491548285924710367238),(216,8855423546513719083120),(218,66499000662538279307149450),(219,4462669911486872350414054800654482),(220,7822338331537795268742),(221,136903762043084),(222,4462669911486872350414054800588938),(224,34458075608697675058839570),(226,1022603762376443580140264611857),(227,1121528813870227632),(228,2031731),(229,911199133143534076117038268470),(231,1121517266447605874),(232,75264524646616315769389208),(233,571996912696964135681015406706),(234,153824247165823129813666153551805991354396),(236,14508844018487257410486286),(241,123314123386405014953541657),(244,9187451444438664429682),(245,8892389103253648261258),(249,8523391177432659263602),(251,1121528813869482039),(257,15436316700),(258,9187564034428946186432),(259,11806208973589243486237),(261,86871620321313),(262,2398324453952106733582),(264,34155069282443883503108113),(265,66498041229166870657138828),(267,105563586494497),(268,12987503185538090393632),(269,105563586428961),(270,8855365002463449587776),(271,547216649050131726051156869168),(272,105563317084184),(273,684600475781701665),(279,9187559541275551695048),(281,869295894763380881),(282,869298093518168209),(283,8117553798962124275826),(284,1121516718302879858),(287,47688366808428672603897123629693132814),(288,67),(289,91819019944070),(290,131952066560058),(291,98416089710726),(292,124804368777350),(296,75264192533143952402292888),(297,14905419600110310195234),(298,92918531571846),(299,95117554827398),(300,99515601338502),(303,7084261373319203307553),(305,62568995426430379329896481),(306,14832836817),(307,15705333875),(309,12987016787981905428497),(310,614076292094291172356654489632),(311,5829828732011913723937),(312,4746623651378161906545765124399118),(313,5866771763054372855950),(315,1040455773166362759),(316,95668787273862),(317,38219199569457789008807764962986541190),(318,9187564036628237844594),(319,121510733349021),(320,1116998271308333089),(321,297137347494716231541116469282),(322,896308694488260742),(324,995414828620832910),(325,1121530463473434833),(326,9187446934790850691186),(335,16107880560),(336,1080969473886650401),(341,195614173281016867888986054670),(342,136903761952921),(344,9187559531929366560792),(346,134155184005266),(347,1121523315238051975),(350,837765199746654346),(351,1053944579064430763),(352,1053937981860438154),(356,66499000698567076326113426),(357,579425761895389517357620773002),(358,9187564043223227007144),(360,12987016787981637378080),(363,9187473961886441472114),(365,127008157278374),(366,986406526230118547),(367,136355616604215),(369,1121508469750571122),(370,792352958149339777467081490464),(372,968386083359547545),(375,75264487762128770334032072),(377,75264524664628514315952243),(378,71335294263840300300902575),(380,8892371096552592826482),(386,10551893412126692392977),(387,12322785372643577421855),(388,127008090284239),(389,12986944727088460570656),(392,14832697501),(394,13356510121307851415599),(397,968387729405624455),(399,27506087995559712257204246),(400,1040449725315334286),(403,9187496483183851421810),(406,986402131404865678),(409,98968060395688),(411,120410617757896),(413,16174653495),(415,911199133290918865422435229775),(417,120410617741466),(419,75264635322574959376261330),(420,102816485367922),(421,99517816004722),(422,102816350888050),(423,102266662445202),(424,8523382166934332694682),(425,70424098393610353373347857),(427,1117012562409136157),(429,1121528813064659058),(430,1080967826968477808),(431,128150416794022560659816468),(434,75264155635162102235725938),(435,1017933926738862194),(436,716158662482206859),(437,7969808679346279465096),(440,8855486620552029077654),(441,29319845686888028321480733),(442,1085496717980942542),(446,10551803340134145040398),(447,1121528813132111986),(448,1058470171944542347),(450,8671010164368804790386),(451,2434136767347830231678982132613144),(453,72543629819141177167708185),(454,136352327991353),(456,132505379938511),(457,9187460452737296728210),(458,1085466478256726161),(459,73753072219680453824766066),(460,118479157797546218477649944),(470,995413729243398294),(471,1069686582993754852333218693134),(474,1121526064285810802),(477,1103502319323422907),(478,136904970092658),(479,1121528264315601077),(486,11585073224685896048666),(487,3579078226246335963158),(489,8523382168583667310797),(490,986406526230118514),(498,85772107784223),(513,1121499673657581682),(518,4361238062473167932601977978077324),(519,995414829023428760),(520,119311374590104),(521,16712081601),(523,11584848044704326213661),(524,10551947481160811274251),(525,1085497266796888209),(526,1058466323385409650),(527,1121523315238363340),(528,124259244089458),(529,14499591248083033849922),(532,8006855318471955570823),(534,614091105900292572029103235270),(535,120410953392282),(536,12986944724889504055321),(538,1121523314097250473),(539,9187564045975429071021),(540,86441110935733452277014553),(541,12027736550504451858438),(544,936862535436583047),(548,66196437179736700558172294),(551,8560329705974331482318),(552,98967590600819),(553,7969961827575354515570),(554,8523373161384681005198),(555,6862900447730471485473),(558,986399382491603098),(559,792354167776081625900378226718),(561,968361341193633888),(562,7933054828629254725777),(563,9187518998431464382578),(565,9150670554528199868616),(566,1017933926738903154),(570,8080642294766793973914),(571,74961407671425480317395079),(573,869296444452053131),(578,57491443542417847953778846112267059206),(579,12765628834200420605963),(580,9187518998432672481427),(583,69823546729544850863652978),(586,547235391754361879383183024242),(590,132505379938449),(591,1053962173599563979),(594,4482848325663525781442146834940040),(596,4462672394016559073049172209033230),(598,136129065463146919049809389030130734678022),(599,8671010155020405497970),(600,8043744285425212391538),(601,279803768576604364068803043350),(602,542281209391555010140188172302),(603,1058462474557333643),(604,1121517267253289074),(605,74962256293718162717466831),(611,1085496716839944380),(612,75264524642109967228846253),(615,4239479217460481894408915371786376),(618,5050924178894741219592257083687110),(620,98967926169768),(623,116562259992721),(627,537329149327595157081480634511),(631,1121528814138654798),(634,117570471175457090184601610),(638,1058470171474780360),(640,968390482009923719),(641,14361747489),(642,98967590600871),(644,131955422773392),(645,117112015798416),(646,986403230782185611),(648,1884374),(649,8523413693781327339694),(651,12470512451469814947858),(653,118211795902578),(655,120410819158130),(656,120410953375858),(658,118211661160562),(659,120410684416114),(660,75264524642106118736388210),(661,8080637785666051260531),(662,981901281160478835),(663,1067469673812541582),(664,869296444452053127),(666,19647258430245742634549270),(667,1121523864255864985),(670,1121495274805854322),(674,544759207414955676838015410315),(675,1121515066552057970),(676,9187496483181502464114),(677,1085484071852146845),(680,7121271967702794346641),(681,136905641001160),(683,29319845736439718850330655),(687,1085495068377948360),(688,8892375595203612434608),(690,75264303213621040587071630),(692,8523413693780991525032),(696,1121528812594897041),(698,66498926884576881244700786),(703,11585037196439035723823),(709,995409880751382726),(713,747788326361744865268194467854),(716,1085496718383448252),(717,27808651527870649867649038),(718,8523364149783822516369),(720,1058466323519627468),(721,75264155662188648540119154),(722,1121514518406955189),(723,64987289796530653948436616),(732,1121528813870309583),(738,66196068168295132548989075),(741,129206643695786),(742,927828388281180175),(747,118211795427475),(748,129208120270962),(749,15705358563),(750,15436898419),(751,121510196109427),(752,1117019164311273505),(753,8892389116448593272946),(754,279806791223248854758038175773),(755,19647110820264355939172366),(756,1585386372356341792),(758,75264524574545525981036622),(761,75264266311108648865300594),(763,9187496482084474241138),(765,34155733486830477442940945),(770,4746623651378383267477948173901838),(771,13282196222757367775272),(777,62569475050789542951002254),(782,62871780292669494613074056),(783,1044962122311016622),(784,1117024664621220008),(788,1753143),(792,34155069282441135797829663),(793,136905372663886),(796,129207784546474),(799,32947139713123221101887532),(803,1085495067438080145),(809,1080950779504238625),(814,8855419042361449373723),(819,111611974123661),(831,134705409843314),(832,788213501968785439),(835,134155586912370),(836,117269494288334069109948482),(837,134154512908402),(838,124258908258418),(840,16712114290),(841,136905641074802),(842,136905640812658),(843,16443416690),(844,1080992566382862450),(858,14352107383980324208694),(862,4462667441652123926058495919726737),(864,1020099166546597742856454406176),(875,8634058098081557733406),(884,1098991022443438237),(885,14351864145614343323654),(886,8486466158039661658246),(887,14499438098204019736582),(889,14942159955973048975366),(890,15089733908562725388294),(891,15089887040847405711394),(892,11142342363015744405542),(893,279807093454649707523289243680),(894,3514655),(895,3547451),(896,8117283551094550700171),(897,1950076232918024206),(900,106108710928407),(901,14499591230488700059682),(902,1040449725382910154),(903,1121525511442636914),(904,3449113),(905,3514649),(906,3547417),(907,977373488317800582),(909,29319698112943135964528654),(911,3023135),(915,1121530462063755417),(916,3547423),(919,15053083658781287170102),(920,3187015),(921,4462655047742924050855373231497355),(922,9187518995133734576262),(923,34155733468823776454246414),(925,1121523315976298665),(929,3481903),(932,18943669410329915909079727572120764447),(933,9150670557278186832060),(934,9150512881256066441231),(936,3579082724898160984081),(939,3383611),(940,3416379),(941,116010960453811),(942,7932964730244871307328),(943,136902956515442),(945,3350845),(948,1085494517279621265),(952,3547457),(954,1116979578671136801),(956,136903896244412),(957,136903963377845),(958,15052993570294320398402),(962,995415378242396298),(963,1080944184179867760),(965,995415378846400567),(967,3481935),(970,117110606110834),(971,1531950),(972,869295894964732061),(974,1012669107979486760398422941730),(976,3383643),(977,981868287690530839),(979,1022612221130992629449635618845),(981,7564079388915934544008),(982,1116972981198831736),(984,1053959973031501867),(987,16443154546),(988,510079659085119510680716787846),(990,3579064710499651502097),(992,105563720646689),(994,75264635318065312367788238),(995,75264635367604908268863694),(996,267427390867211971266286649376),(997,2973999),(998,777458686794466667999950790679),(1001,1085494517682487497),(1002,136903291977842),(1003,9187541518080613662834),(1004,86441553765684210439553055),(1009,932325396946477086),(1012,34156139261156903793066016),(1016,124259646742642),(1017,124259109585010),(1018,24181431311140196295327758),(1020,2398346975798534291481),(1023,132505916514461),(1027,106394327428013047157358624),(1030,65289410557456870878118033),(1031,8670956121169920614514),(1032,11843246592869267939359),(1036,1121528813870317737),(1038,58033826439365945212018721),(1042,11584821020907001929754),(1048,842271545871089778),(1052,986406529451376754),(1056,27506087995559712257204238),(1058,1292566082363932698),(1060,70730683825120790760251596),(1065,118210990121095),(1066,9150670557827942711496),(1069,15436562490),(1072,136905037152370),(1074,8043753311868605218931),(1082,9187564043225643262066),(1089,66496823744058005826723980),(1091,1058473471284658290),(1094,80273610948662),(1096,837749804301860922),(1097,864771402066083904),(1100,15705227370),(1102,1040445322906624081),(1103,8523377665534265466995),(1104,981864992377716826),(1105,12322780866295170981919),(1106,80273610948704),(1108,8634058125577939419334),(1111,1099010266179010764),(1112,75262532168530987465097330),(1113,986407080079966322),(1118,103916332540050),(1122,981886976972283931),(1125,1085487371528036553),(1126,1058459725644046478),(1127,136903694680245),(1128,19647073926784454924361742),(1129,105563720712225),(1142,1103501769634365555),(1147,981902930294153331),(1155,23879015370789649801011222),(1159,986406525491798130),(1166,131955220938833),(1177,1950137255880548374),(1185,75264524642103368145567896),(1189,113813212414094),(1191,810742502202245148),(1192,986405980031524979),(1195,12765583798204147130397),(1199,4219216619733198971018831429992583),(1201,120410818887794),(1203,7674777888649368551563),(1212,8080619765770252140577),(1214,1080962878159519856),(1215,1053963273782313099),(1219,1085494517279613073),(1222,2031846),(1229,990912325082046578),(1231,66194592298163197122363531),(1233,12322934001327489499206),(1236,113813011112078),(1237,3383583),(1239,124807254859944),(1240,8080646800016091431062),(1242,10551947470165694996502),(1244,9187564043225576104141),(1245,1099003118413635752),(1248,837722313356206107),(1249,1121520564580032626),(1251,3383599),(1252,12986944725439260139551),(1254,279803768724178321057532600345),(1255,240187873635531824351873859613),(1257,136903694680178),(1259,136904365719666),(1260,19647258394225192691040270),(1261,986407080079450226),(1269,11806425149669892284448),(1270,8855419025868775497821),(1271,1099002568590942322),(1272,12987016787981636935697),(1274,10551947470165694996494),(1275,1121528813870096557),(1276,2031703),(1277,1121524407836917814),(1278,2031830),(1280,136905036890226),(1281,124256962101362),(1282,118211527385238),(1283,10551974489564368805902),(1284,105563317993505),(1285,16375980203),(1286,19647258443765338347929626),(1287,132506923630800),(1288,136904768422002),(1290,1017928976990093426),(1291,19647258394216945615552526),(1294,4464548965583463874585),(1295,3514721),(1296,2892097),(1300,2892123),(1302,2580767),(1304,864793393237540897),(1306,11843296142911737389103),(1307,16644685902),(1309,14362869824),(1310,14362591262),(1311,3547439),(1314,986406529921523826),(1316,16644751456),(1317,14315123807345938333762),(1319,16644292638),(1321,16644571200),(1322,104576031409769848825667615),(1323,2031712),(1325,124257364779122),(1327,3383631),(1329,3416411),(1330,968388282987126926),(1331,136904768684146),(1332,2744607),(1333,24181431293125797785845777),(1334,86446239720617418101612558),(1335,132504909906065),(1336,1085494517078286505),(1339,71032730812567764683939986),(1340,1017931725836279922),(1341,19647110820264355939139598),(1342,75264635322574957832544428),(1344,14508844000472858901004302),(1346,132505111175335),(1347,136904970133618),(1348,72846304004942792456896626),(1349,8855414550312466382990),(1350,3481969),(1351,1058472919582457970),(1355,70730241089747271422132338),(1356,7084382987553988771984),(1357,65289669010057027776749704),(1358,15237492522483032907790),(1359,8043618172539877081231),(1360,990912327095312498),(1363,136905037152437),(1364,11142315338119445266446),(1365,455612715245090992391564951686),(1366,114363102060679),(1367,986375739971518560),(1369,1116976274834137143),(1370,66498004475292510776819745),(1374,129207784038539),(1376,9150688560678224183411),(1377,14765433011),(1379,74962256293718162583183475),(1380,15839494325),(1381,1121530463137374361),(1382,3416427),(1385,136903694557298),(1387,136903493386397),(1389,136903963025522),(1392,1040449725315760270),(1396,711654513232322590),(1398,1121528264047395029),(1399,968389382498336903),(1400,118211795632242),(1401,64986551913254707258335368),(1403,9187577548526832779416),(1405,569518312461471699435135221875),(1406,15839494205),(1407,15839469781),(1409,977398780709625990),(1410,29319845722916825407553568),(1413,1058460275534569670),(1414,986407080079573106),(1416,10551785325185745502233),(1419,8855364983772758269967),(1420,8338901217047823728754),(1421,118211594494102),(1422,783705503623798799),(1423,8154384215269987958920),(1424,990912328974811250),(1426,1121528812259319953),(1427,120410617782426),(1428,10551893420373096783894),(1429,127007620407462),(1431,8634067138824709456076),(1433,972895727683526770),(1434,64987511238522682488291475),(1435,109412682498185),(1436,1121515067826962569),(1437,1121528813870252208),(1439,12986944727638752886807),(1441,1053947876122378273),(1443,29319698112917294823981070),(1444,1121523315305357481),(1446,1040449725517127830),(1448,71335294236808805858263178),(1450,900821639964467334),(1451,129207784661197),(1453,29319698112943136233275424),(1454,29319698112917294823981078),(1455,13577312604388730871887),(1456,1121528814205984976),(1457,12987052816778052313120),(1459,1121530461929537689),(1460,118211594018951),(1461,55616491349509745386070151),(1462,71032509393100882985730186),(1463,132505983983665),(1466,136903694655641),(1467,118761685926023),(1470,136904365981810),(1471,8855274878243026100282),(1472,1121515067424546930),(1475,1121530463808970968),(1476,240188176272882659873069162527),(1479,981904029939548275),(1480,136899600736370),(1483,94904624852840169098043423),(1484,1053944571010342955),(1486,120958427046002),(1488,1058466323049701515),(1493,596756922519140291203741106320),(1494,129758144512075),(1497,96718234826095207838384153),(1498,968391028141899890),(1500,12323321301549594304543),(1501,104579868404599722252656671),(1502,34155733468823776722993184),(1504,13577312604387119996975),(1506,3579078221848289452046),(1507,129206509478058),(1508,1950094376806318112),(1510,12483190842),(1511,134155184070813),(1512,118761684787223),(1513,7084234334676257038369),(1516,16644694215),(1519,120960977551387),(1520,1022604971449958754996294475818),(1522,34155991687204313848217632),(1524,16107069552),(1525,544757697290793403921059741836),(1526,827016490425814922734827257910),(1527,118761684885575),(1530,9187564045975429071022),(1531,34156139369260888915304480),(1535,1040445326933483655),(1539,70427898814747242860322966),(1541,53199119357155448965939336),(1545,1085494518957662409),(1546,1121523315976626377),(1550,1085496717242679497),(1553,1085495067505336465),(1557,8892398117600668303566),(1564,1058460275534078091),(1568,1058466873409265803),(1569,127008761258150),(1570,74962256293718157952106630),(1572,7859263322892843270280),(1573,1040450275608019079),(1574,29319845686869884500394006),(1579,120960977158219),(1580,1441253589946695712),(1582,1040450275608092807),(1584,134156593627341),(1586,1121523315238314134),(1587,1062978718636040331),(1588,9187523510829668040878),(1590,1445717610041507888),(1593,75264524642109967430238414),(1595,129207381868717),(1597,1121523865061171353),(1602,616564265785070719723181252782),(1605,129207381631133),(1606,1121528814138753193),(1609,579421832554398342737652990090),(1611,62127843434550),(1616,98967590600800),(1621,1044962122311327951),(1630,1040449725315375251),(1632,981843547941068854),(1639,121510666248348),(1640,123616834470152191827386402),(1641,9150666051479267909830),(1642,1121523315305160857),(1646,29319808829428677921341469),(1648,98967590600758),(1650,1080977166776803382),(1651,8671005660219421343883),(1657,932356186829086859),(1658,981904030141407378),(1660,120960977551507),(1661,134155184021661),(1662,12952453150),(1671,869298643206905910),(1672,70427603630808318149271692),(1674,932325396946477110),(1675,927828394320977935),(1678,5866708692315268587574),(1684,86871888756769),(1685,968388282986668167),(1688,972895730300936330),(1689,941365585442832528),(1695,8486470663288824971407),(1700,8043748777478558138458),(1701,1040455772025503878),(1702,8043645190835213647905),(1709,1040455773166624934),(1712,8523413693780991524998),(1713,1098998170074448028),(1714,927847086958428193),(1715,105563720744993),(1717,1044962121573064870),(1718,128107534688406),(1719,127008760782983),(1720,120410080534685),(1723,1121528813870399654),(1724,1040450824827379878),(1725,13577312602188029632529),(1726,62871706577752443885592712),(1727,12765628834200420999194),(1728,14631485530),(1729,13355924648408021327914),(1733,7600923336362504347663),(1737,810742502202261534),(1739,1062978719373934731),(1740,1884256),(1743,995415378779332754),(1744,65289410570967669760229511),(1745,129207784399021),(1746,279807093454708262015361998880),(1749,132506923630768),(1750,12322906976431257542726),(1751,12322906976431257542670),(1761,12987016787981905813536),(1763,65289410719586457463455889),(1765,1121528814205984944),(1767,136905036882101),(1776,7121294485151041167390),(1777,66497856829283426775498896),(1779,9187347845151808798750),(1781,8634058125027780444298),(1782,128103306305670),(1784,124806650757288),(1792,981897975645864011),(1793,136903225057464),(1795,810742502202212376),(1802,9187564043226314031272),(1814,11806425149670160719904),(1815,11806208974138932191257),(1817,2398328957001978265617),(1821,8855301948225745174700),(1822,4868293345967603203088656224075916),(1825,8744693534779314937998),(1827,10551749296938616569873),(1831,1058466873409659027),(1834,1058466322915647623),(1836,1121530463808970936),(1837,16644276252),(1838,1085496716705767594),(1842,1121528813870317752),(1844,981886983952621703),(1848,66498483964537087903039633),(1852,1085494517749383337),(1854,62870046285209169762017416),(1862,9150566947541339070491),(1866,28913021367966735899220923645029515295),(1867,8043645193034236928064),(1868,1121528813870252237),(1873,1884275),(1874,32342344752912628957028366),(1877,1116991675178483767),(1878,16644784218),(1883,7121294487350735511648),(1884,10551974491763392094230),(1886,136351924568119),(1887,16644522042),(1893,16644964464),(1894,15436283928),(1895,7084400999203316408384),(1897,711654513232846881),(1901,465519862336850895076083253388),(1906,596757829619378413292138127536),(1916,1058470170803527819),(1917,9150553451042148909206),(1919,136352328040481),(1924,34564106502593652944883161886815764614),(1925,8670987639219748421766),(1935,12987016787981636984849),(1947,56825306493165181198278796),(1948,1053947876525031457),(1949,120410617389210),(1950,8486367051903113371681),(1951,856725237389638869256136818714),(1956,1302574),(1957,7084401006901038776476),(1965,990912328303599755),(1969,7637672709877644050571),(1977,15436611648),(1978,16644915306),(1979,981890282486972449),(1982,27808651491859996669722653),(1984,1581102),(1987,15436824666),(1990,15436726350),(1991,15705358442),(1996,16108011632),(2000,8855419053355559501905),(2006,136349642842136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568399 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254c1c582b11619 0x23ac07a86b31d96 0x128a07ac8eb0d5a 0x20e459385d90912) (w 0x3b2c4a9852708da 0x3c47586b30d5a 0x1222158cf9901ea 0x1acc4a98a97164e)) (q (w 0x1a342ec88eb1d96 0x2c5f488310a4e 0x3d67cc80f5001e 0x1acc01b8b3312a5) (w 0x3d607a82b08717 0xeb2158c0f70fa9 0x28b420b43ad826e 0x1acc4a944899d72))) (q (q (w 0x8b405281fe89c7 0x1ab42c48b32845b 0xa7c272c1e7017a 0xa841c5458f91d6) (w 0x23ac1fb858f0d5a 0xfac11a4245848a 0xe2e02183108543 0x159a2c7c1370acd)) (q (w 0xa7c292856f0562 0x1fe448d45b79d96 0x16bc02883c507d6 0x26ac42f87af0b9e) (w 0x83c09381ed079e 0x20fc2c4858e879f 0x149476585b7079e 0x3d44b088eb053e)))) (q (q (q (w 0x163e4b782451102 0x1bca2dbc5251669 0x90437a45eb8482 0x180e1208a4a8bff) (w 0x108a30ac2410ef9 0x90437544238482 0x186e12086ee8c2f 0x13d2074c24101d1)) (q (w 0x90431f44f58482 0x7e120801e8c57 0x37a0f1c24103c5 0x9041c340df8482) (w 0x436120810c870f 0x12b2317c2410d11 0x9040d744ad8482 0x1b343088f98835f))) (q (q (w 0x1eec3b884050706 0xf5c4f6891b0b9e 0x1a441e283e106ba 0x2bb41b2829e8483) (w 0x358c66785410a76 0x14434886e1098a 0xc247cc435d8482 0xa7c2c2810b06cb)) (q (w 0x1441ae83110b2a 0x274a120c5950482 0x6c41ea429f874a 0x281c02781ec86bb) (w 0x1dc4394871501be 0x20fc2e78ab30f76 0x4f42d780b711d6 0xf542d48b270242))))) (q (q (q (q (w 0x3d429088ad12f6 0x8540f389db0ade 0x5540e185ce809f 0x1c8c4d587110f5e) (w 0xe2409387f91622 0xd9c4be40b7842a 0x176c003831d0646 0x12f42488b1712be)) (q (w 0x8dc19b88170952 0x10cc22687bd0b7e 0x514577856d1282 0x2dc41f8853027a) (w 0x13c0bd81a910be 0xfcc48d81e7042a 0x276c2b7890f12de 0x13e075852111d6))) (q (q (w 0x158c21989070f2d 0x22043298143028a 0x11fc24c894107f6 0x1e1c2d68b270242) (w 0x246c02781b106ba 0x13e07a852107e6 0x25bc48d821501d5 0x3d608580c081d7)) (q (w 0x556765804f06ca 0x3b2a0d8c429000d 0x3ac0aa856f0482 0x13c4b083f312de) (w 0x3ae0558786809f 0x1da0aac1e70305 0xf945744077801e 0x5960b28d9e8307)))) (q (q (q (w 0xcb20e1c4130409 0x1aac02642058932 0x2b2413d86e4846f 0xcdc0ad85190a5e) (w 0xfd40d383f91352 0x2424c8ae100ce 0x2ac24c832d0156 0x9f400e85ec8483)) (q (w 0x25441da401d899a 0x56c00e822f0982 0x2ac26d89a9066e 0xfd40d682410932) (w 0x76120809313f2 0x14fc6248b5502e9 0x1aac547427b8a72 0x2ac3768093003a))) (q (q (w 0x90400480670932 0x7624c80ab065a 0x23ac470826b1005 0x135c502850c8483) (w 0x11d410284990056 0x81624c85ad0a32 0x9ae24c80e10b59 0x7413583510059)) (q (w 0x14ec102800f0a56 0x7624c85ad0b56 0x177429785bb1641 0x12641c0863719ce) (w 0xb600e806100ce 0x19e751846d0a21 0x6cc01682058bb6 0x147c19b402d803a)))))) (q (q (q (q (q (w 0x6cc29783b48367 0x18457089a913fa 0x6ce016801d0932 0x12640168ae1029d) (w 0x7600e81b300c2 0x92400e8e4f1e15 0x16a2016ccf9003a 0x23417640618a42)) (q (w 0x319c0f541b3861a 0x2c2a0f5c4f70c8a 0x64c0d7426b84ca 0x281c2e785d30032) (w 0x1bf450f815703da 0x66093820f0e26 0x55e5338ad306e1 0xb672a84970059))) (q (q (w 0x21aa0c9c5d91429 0x7920d7c8f1042a 0x12d2176c07b07de 0xae46cb432d89d2) (w 0x18842c48c4a866f 0xa0a1aec853027a 0x1024168835908c2 0xd663b387af080e)) (q (w 0x39e21b2c4f50c5d 0x16040cc4367866a 0x1d8c12683d086e3 0x4942d981e3095a) (w 0x12043988602849b 0x297c26984d10876 0xc4c12685d10f5e 0x4940a68409080a)))) (q (q (q (w 0x1ca420c89f503e2 0x2f142bd85770ee2 0x18ac5af412589d2 0x93618b83130c0e) (w 0x198432f82cf06b1 0xc3b3824d080e 0x1f0c0f7843b1356 0x180c21185970e62)) (q (w 0x13446d7830b0ba2 0x1e4c3dd87e509a6 0x13a42bd8577024a 0x36b4315865e8007) (w 0xf42092c7930fca 0x10241c7814d136a 0x4943b88729080e 0x198438f81ec824b))) (q (q (w 0x48c2ff8607031e 0x10ec092824b049e 0x108c39887630f86 0x16d42d9862f03c6) (w 0x244274857b0aee 0x1212092c003012a 0x1c8a0a6c5d11452 0x7b2076c10701da)) (q (w 0x23c2083c4190246 0x4ca091c911032a 0x26d404a81338c36 0x23a20c7c41913ea) (w 0x161c188424b9916 0x4f401d836a849b 0xb3e4068310849f 0xc4e421820f1109))))) (q (q (q (q (w 0xc4a1b5c6a70145 0xc4e1fb80a30d4e 0x8c38b84530fc5 0x8e69580d901aa) (w 0x137c0f4c58103d1 0x1ec19586ad0046 0xfcc05183a31bce 0x4e2011c2010416)) (q (w 0x1b4c6c986930c32 0xe060dd8b810d9e 0xd2e1a586950d15 0x34441498d6b01fd) (w 0xd2c6c9833101b2 0x1f430987e30a4a 0x8cc356838109f2 0x3b4c1f984570046))) (q (q (w 0x83c05182010416 0x100a011c3f70626 0x28c3568de11bce 0xfdc189820f1da6) (w 0x82c7698de70aa2 0x83c100831307ee 0x203c4ed8f08841f 0x9fc2ed81bb148a)) (q (w 0x42c23685a30b82 0x1ab4149c1e917d6 0x9841f3807b0656 0x3b4c1f983f5041e) (w 0xc4c01183f70416 0x1052011c0a30402 0x100a107c3310746 0x214189c39d07c6)))) (q (q (q (w 0xfac10743819da6 0x82c10083811c0e 0x3b32107c0231da6 0xa4c5f584df03e6) (w 0xf9c03d832b03d2 0x83c130868107e6 0x842008201010a 0x8c40f8ed30416)) (q (w 0x847d680a28043 0x3ada010c3f70046 0x299a011c4150466 0x137c06c8d110e2e) (w 0x1ab414981e90a02 0xe742058ca100f6 0x8041f98a570046 0x28c01083f707ea))) (q (q (w 0x1e641d18a568047 0x8e01180210402 0x3284356831314ad 0x28c01183310656) (w 0x82c1fb81830042 0x1dc12a402187ee 0xa840104023827a 0x1f450281b88307)) (q (w 0x33c06b847b0a62 0x4640b4815d1816 0x4a0dcc415036e 0x2ea105c10f05da) (w 0x1f40388139087a 0xbc54f856b03c2 0x6e408c816d02ba 0x10541cd820b036e))))))) (q (q (q (q (q (q (w 0xba05dc3eb07ea 0x1ec12b81e502da 0x6e6356846c82bb 0xe6c0c180a31be2) (w 0x8410083eb082a 0x302c13f815c8417 0x57612b803b10a6 0x9fc0b48a0501b1)) (q (w 0x1dc0d381e103b6 0x84105807b02ba 0x57610083eb082a 0x43c2e285871b8d) (w 0x841f5815d026e 0x5bc2b3415d8402 0x6f479b84a501fa 0x4dc087801300f6))) (q (q (w 0xb3c0db41bd801e 0x5bc1328d7c8417 0x5be0db820b028a 0x75c0b284df01b1) (w 0x5b40b485670176 0xe6c0de816f0232 0xe6c0de8079082a 0x60c1008021082a)) (q (w 0x1e61f983eb02ba 0x3ba05dc13d16d5 0x5d406581450b8e 0x32e08b813715e6) (w 0x1c40ba824d03c9 0x2ec065825900ee 0x28a05dc39b022e 0x14f475540cb8372)))) (q (q (q (w 0x28c01080bb010a 0x1e419581830402 0x824650407987d6 0x295a05dc94f1b26) (w 0x10541048021074a 0x8d405d82010656 0x396a06cc02100f2 0x8041958415074a)) (q (w 0x1e401082350176 0x56c16440d981b2 0x22cc5868443026e 0x2f405140ef8a42) (w 0x8041958415074a 0x1e401082350176 0x5761f480d981b2 0x2f40b4c58915a5))) (q (q (w 0x5746c980a302db 0x57605186ad0042 0x21405d816914ad 0x3641f4802100f2) (w 0x2ec0b48e5a82df 0x840b7820907d2 0x2140ae80d900f2 0x1edc3938e5a8177)) (q (w 0x2ec1cd8209010a 0x295a03cc0790042 0xe6c04287b70e4e 0x1e605d80790042) (w 0x2f406cc58916e9 0x8405d80a300f2 0xc84019830880f3 0xcf40418de28067))))) (q (q (q (q (w 0x105408b826104ba 0xe6c03c8d2907c6 0x20e1fa82010042 0x4f4298803d0019) (w 0x4dc03b826e807b 0x2ee03c8d290042 0x10520aec3f31cd1 0x5a61d081710532)) (q (w 0x2042d3828502bd 0x9bc07e81690026 0x79402d815d0176 0x34a4010820103be) (w 0x34a41f5808300f2 0x68c137401380f2 0x11720aecd29034e 0x1140ae82130cce))) (q (q (w 0x2ec2058aab02e2 0x8410083e7007a 0x4c04180791a52 0xa44d88138808b) (w 0x2040a28173007e 0x7940ae813d007a 0x804009804503be 0x20c03c8d290042)) (q (w 0x161c09e8da08027 0x161c237856a807b 0x1e469480210622 0x5ca01fc0bb0026) (w 0x80405d803f049a 0x4c03c8d290042 0xfc01e8310807f 0x34a401082010026)))) (q (q (q (w 0x44137401380f2 0x110c09c403d801a 0xe940118c06807f 0x11a011c58918f6) (w 0xa60bb856b0052 0xf401480770165 0x16241d28c7b0046 0x4c08780830402)) (q (w 0x4e03c8d290042 0x1e405186a70ee9 0x15b2009c3f70026 0x47a010c56b171e) (w 0x25aa011c0a3089a 0xa648b8813044e 0x8c2b585890169 0x8e0a083fb0146))) (q (q (w 0x33a01ec11f0145 0x85a022c0d70986 0x4c10081ff033e 0x1de04f8a08808f) (w 0x840118013008e 0x11e0058141089a 0x28fc37f882505d5 0x3804187859f0f52)) (q (w 0xaa4112895912de 0x2063af81ba80f3 0x1bfc1d980bd078a 0x4c03c8f3f0f52) (w 0x28c45a180530552 0xc6c05180070442 0x4c0bd83fd03f6 0x3174287802303ce)))))) (q (q (q (q (q (w 0x15b429083fb01a6 0x11e0238141089a 0x804023807703fd 0x8e01181410026) (w 0x8e01183fb0079 0x4e400684451535 0x34201ec07d00f6 0x1f04100803b005e)) (q (w 0x4c46980230026 0x4c46940478046 0x46401e40778046 0xec127817702e6) (w 0x11c03b813d0f82 0x359c01180130402 0x25aa01ec0230026 0x6bc47d40479e7a))) (q (q (w 0x1e62c48efe80ef 0x234c011803d0026 0x1f0201ec0230026 0x234a03dc0230026) (w 0x8c009807b0076 0x3416c80cc8077 0x1141278177052e 0x46401788530272)) (q (w 0x234c01d813d02e6 0x4c3e0803d1ace 0x4e408880230402 0x137c005885316ee) (w 0x80409e81730232 0x1f046b388d30076 0x1e401e80130046 0x36011801311a6)))) (q (q (q (w 0x359c29181a312f1 0x21403040238026 0x8c12f85c3034e 0x8e0098d67001a) (w 0xbe09f81ab05b9 0xbc00682490195 0x4ec4cf403b8046 0x11e4068403d8402)) (q (w 0x9fc2ed8a45091e 0x11b440785bd0b82 0x1c405186ad00c2 0xec01e8a090132) (w 0xee01182010026 0x7fc04c818d1149 0xec10b821b0276 0x804017800d0026))) (q (q (w 0x634557403b8046 0xbc01d81ad033e 0x8e00680130046 0x85c00684e51149) (w 0x13940c6403b8026 0x85c00680a30076 0x193c71e403b8026 0x10c09c84cb1c86)) (q (w 0x218405a403d81a2 0xf450281390982 0x8c3568bb5092a 0x16c03480a307fa) (w 0x86c01d809903fe 0x80400982170276 0x1ab40f480b48077 0xb4c039403d8146))))) (q (q (q (q (w 0x1c409d806d057e 0x1160ce83690132 0x4ec6a482230eb9 0x167408f405b8026) (w 0x1d423240698146 0x8c034805b09be 0x35414c804880e7 0x674399404981a2)) (q (w 0x1ee042810a80eb 0x80409d805b00ea 0x3bec5e987d480b7 0x1e2c0ee80f301e2) (w 0x88c024889303f6 0x3400982011a9a 0x1cc02d83690146 0x1f42128023007a))) (q (q (w 0x66c44140838076 0x1ab429e80b48167 0x2d405140bb8146 0x91c006824913ae) (w 0xda4100807d0166 0x171c05186ad001a 0xf4039805b0106 0x2ea041c03b0046)) (q (w 0x3412c825704aa 0x3c43ea40bb86d2 0x2ccc29281dd0296 0x2ec0cd80cb8166) (w 0x1f404184bf010a 0xf4039805b0402 0x1492041c03b0046 0x28c09c8b1b0d5a)))) (q (q (q (w 0x33658d81388177 0xeaa06ac0230a5a 0x51423781770a92 0xba409c825904aa) (w 0x224c124822301aa 0x4c10080bb1142 0x16c1b48023001a 0xec011803d00e6)) (q (w 0x8c039807b0106 0xf405d405b807a 0x16c0068369114a 0x42c06540738076) (w 0x66c039807d0d5a 0x341b48069114a 0xec02d80a30046 0x184c23240698402))) (q (q (w 0x118c0fe80750f16 0xf402d80690276 0xec01182010146 0x16e0ce8f62807b) (w 0x1494133826b0289 0x2d346b08309088e 0x282400686b10052 0x229405180698026)) (q (w 0x4ec02d83fd001a 0x1ce10080131412 0x1cc05180691039 0x3410083fd00b6) (w 0x1a60098a090276 0x34100819b0f71 0x282409d800d002a 0x110c18840738026)))))))) (q (q (q (q (q (q (q (w 0x1cc0078afb0042 0x4ec00680690216 0x5b2010c0131412 0x79c17080110d5a) (w 0x7740f0836f0146 0x282409d81ff00b2 0x67401180210026 0xec100803d00e6)) (q (w 0x79c1bf80bc80d3 0x1a426585090146 0x6740ff805900ca 0x4c504813b0402) (w 0x8c01d802100e6 0x224560407b807a 0x1424630807b11da 0x19400780690996))) (q (q (w 0x1640ee81e106de 0x4c504813b03fe 0x1cc0ce80230042 0x1a601d8201007a) (w 0x110c014c6b10051 0x464034813905d2 0x7fc051805903ba 0x4ec1008073033a)) (q (w 0xf401080131412 0x4e202cc0230076 0xba42b3843d04f6 0x51409d800d0402) (w 0x130c386802880d3 0x1a400a80b3097a 0x8402c805b0146 0xec01e8a090276)))) (q (q (q (w 0x8c00680130402 0x865348306802b 0xa61f783ed0021 0xa0401dc5890181) (w 0x4c46986a70d5a 0x11a40518311007b 0x16600a80131ace 0x4c00a807911a5)) (q (w 0x1ab428d856280b7 0x8c0b2803c80d3 0x5402d85630146 0x16c051806900b2) (w 0x4dc2b5406980b2 0x234c02c805b00d2 0x28a02cc013002a 0x1ac4051403d807a))) (q (q (w 0x13e40a28309008e 0x5400988d30f82 0x29c003405980b2 0x1a6292856680b7) (w 0x1ce00980150bc1 0x1ee06880410051 0x234c100838b0c39 0x1a2041c7c11ace)) (q (w 0x42c041825f026e 0x4c4698589001a 0x3f47384069810a 0x43c2eb85670272) (w 0x1aa40234083826e 0x1a406080150026 0x16446985890046 0x11e0398013002a))))) (q (q (q (q (w 0x20a034c5871019 0x804034831100f2 0x43c09b80150026 0x359c00a80130f82) (w 0xc42034c0150026 0x8c6b3810b113e 0x5402383090026 0x5aa01ec015007a)) (q (w 0x80455a81e5153e 0x16418887c11ace 0x97c03880230b0e 0x1f046b3800d00d2) (w 0x1ce0098015007a 0x3ce431e83030251 0x42c54784cb0d7a 0x2a7c6b280070d42))) (q (q (w 0x98c03280630136 0x1dc0238059010e 0x161c09c80231eee 0x1c42c482810b06) (w 0x359c006806904be 0x4c00a803d0f82 0x97c038807300f6 0x8040348d670f82)) (q (w 0x16400a800d0026 0x56009801511a6 0x10c52280651cf9 0x2c9c1d6827f04be) (w 0x6a429080611072 0x359c469800d0402 0x8e00a80130f82 0x12dc038810b03c1)))) (q (q (q (w 0xf600a8201034a 0x20c40d0810f0b6d 0x234c00a800d04be 0xf2021c0131ace) (w 0x10c3e0802307c2 0x2e400a80131ace 0xf60098d6711a6 0x11e08583e11569)) (q (w 0x3c006806d04c6 0x10c03881a50046 0x4c6b380150f82 0x45c1ec81da801b) (w 0x46426f804680b3 0x1740688297099e 0xacc03180110082 0x1f0403880590046))) (q (q (w 0x234c6b38043034a 0x11e10080150026 0xa5c26f8119099d 0x10406880cf093e) (w 0x17c21e81388083 0x76c0b3810b0232 0x10400883dd03c2 0x164023800d00ca)) (q (w 0x10c0d28071007a 0x234c00a82010046 0x21400987c11ace 0x1522006c01507f6) (w 0x11b4085825904aa 0x92444680b50d5a 0x4c6b080fe8027 0xfec44688910492)))))) (q (q (q (q (q (w 0x1924430401387fa 0x263475181bb002b 0x67c18d80f48047 0x27c115814103fe) (w 0x8c2ed8326807b 0x3a8c4c6810b007a 0x7fc0cf831b07f6 0x8e04f822b0282)) (q (w 0xb441e28a8911d5 0x1e8437f87af0766 0x23a4241859f0f52 0xc428785391732) (w 0x15b446f88e111b6 0x11342b780370036 0xfec006802318ba 0x5ec18d83fd000e))) (q (q (w 0x8ac0a081ff033e 0x2412011c013013e 0x42c2b781d506fe 0x3afc42d86ad18ba) (w 0x235447e888f001a 0x8c47888fb11ea 0x50418d81ff033e 0x8ac0df8013013e)) (q (w 0xff400383f707f6 0x12843c28e708027 0x1f426281dc8047 0x106c3398d6d0272) (w 0xd8c0ed403d893a 0x33401e807d072a 0x15c419a82cc807b 0x45477d849d1676)))) (q (q (q (w 0x19ca020c10f0226 0x7740c380c5072e 0xf42a0854303be 0x8ac020810109ce) (w 0x159c0cd827307f6 0xdc46d403d827e 0xdc470404191ea 0x10cc020873711f6)) (q (w 0x342b3856d0ade 0x23a41888b6c8083 0x319418781030272 0x237c4708d1d11b6) (w 0x72401188d711aa 0x147407986ad1d46 0xfdc1fd80410a4a 0x8ac01783fd000e))) (q (q (w 0x9cc05280870336 0x4e2011c013027e 0x31945b0802f8c9e 0x147475181c9093a) (w 0xf469f40418a4a 0x29401182450082 0x4e009813f04e6 0x2bc2011c40d0091)) (q (w 0x2ce412e81c9069e 0x1c0201ec563166e 0x54c08d81c901f2 0xcd4334832f0022) (w 0x674007803d019e 0xda409d8023093a 0x8ac004809900e2 0x8ac13285448023))))) (q (q (q (q (w 0x2ce43d58044807b 0x3e647658193051a 0x158c234800f17d2 0xda409d8023007a) (w 0x8ac004809900e2 0x1b4c0e48af08083 0xc4471d829b00ea 0xd3c76d82d90052)) (q (w 0x674007822b0212 0xa61b4813b00e2 0x2ce452b80b504d9 0x11a40208029019e) (w 0x138401e85630022 0xfec115800d0046 0x241fe800707ee 0xda409d80710132))) (q (q (w 0x13a407140118026 0x3b2c52988ef146e 0x54a011ca57016a 0xf66f686d3053a) (w 0xa423982511c05 0x8c01e80cf01a2 0xfdc1fd822b001a 0x26400483fd000e)) (q (w 0xac2ae813b00e2 0x8e00983690022 0x34419a866902a5 0x1d2014c03d019e) (w 0x724063851b02a2 0xac0118029016a 0xfdc11580110aba 0x4ec03880990012)))) (q (q (q (w 0x1d2008c01306d2 0x4e11587010a7e 0x24050844b1925 0x8e00688988013) (w 0x240a014c3f710fd 0x162414f404187e6 0x23a435688991eea 0x11609b82488087)) (q (w 0x16bc27084b90e19 0x26ac3d785cf0ba6 0x74c43f812703e2 0x252c289808704ce) (w 0x111c20f856f0b02 0x20f447480230612 0x22647c783f50086 0x273404e84b2808f))) (q (q (w 0x24fc1fa80070046 0x20f44748127008e 0x14c02040238086 0x8c014404191d2) (w 0x23a43568041131e 0x56a014cf750047 0x1060608a670c1e 0x37a021c435000d)) (q (w 0x6443b887290e2a 0x11e2188b5d0f76 0xdd2024c3c9080d 0x8c4b640598bb2) (w 0x1764e089588047 0xbc202fc6090c8d 0x155a031c23d0476 0x235442580698b6a))))))) (q (q (q (q (q (q (w 0x1343598d8111c2 0x2594034886280e7 0x1343528a491212 0xab432483b480d3) (w 0x1ebc1d740758b1a 0x22c03bc9ab0e52 0x1acc40184eb060a 0x15542ac871a80f3)) (q (w 0x29bc5da813880f7 0x200c0908329130e 0x4343a888271d72 0x23bc2da83cb143a) (w 0x396c75f88e31116 0x79c6b38a5714a6 0x7240aa88df05be 0xb7c0f38d6700d2))) (q (q (w 0x25b42da810c80d3 0x1814000897710ba 0x2b343ac815504e2 0x1c943a180630e42) (w 0x1640f38d6714da 0x25c46f80070bde 0x133416f8069000e 0x2eec2b340018392)) (q (w 0x65a031c01b11d2 0x146c05c8af10ade 0x13842b0843316b6 0xc9473c860d14e2) (w 0x120c5ce87ff19c2 0x3dd452b89fd02a2 0x40f384cd00b2 0xffa000c2df0392)))) (q (q (q (w 0x79c77f800103ce 0x34c02640019d5a 0x210a034c1210262 0x25cc5ae8145024e) (w 0x451b407d8ade 0x15d41708afe8003 0x20e27b83910192 0x22a2044c2431ab5)) (q (w 0xbec772408b8b16 0x178c538808309ba 0xc2422382f91196 0x40f383ff13fa) (w 0x8fc4fa40018392 0x2d345b480448107 0x21c28988410a1e 0x1374215814b08fe))) (q (q (w 0x79c424870d12ce 0xa0a022c4470612 0xf1c5468d7b08b6 0x84439285e70792) (w 0x27d418c84ed14d6 0x22d40ca874d1036 0x13cc0438b468133 0x15bc4b9881b1516)) (q (w 0x27e0438032813b 0x1982059c0011d95 0x1b205ac4e906b2 0x11fc03882b9157a) (w 0x149418f87ad14ee 0x17640188b190a1e 0x2fbc6d6406d83ce 0x396c036899314aa))))) (q (q (q (q (w 0x16d42b78a630f1e 0x31345ae87210e4a 0x6544fe8a57136a 0x1164168406d9d7e) (w 0x1e843c787af1b5a 0x1e6c28b8a550f4a 0x24427a85ff0c5e 0x120c5c487f50b62)) (q (w 0x1a4097812d1326 0x264318800700da 0x17bc4c188b511de 0x28dc52b84e913f2) (w 0x1852036cebf032a 0x15e436085350f3a 0x26ac2d885b30d7e 0x6544da8c4d16ba))) (q (q (w 0x2d8c07381c080e3 0x298c3d78a5505a2 0xd7a04cc7211356 0x33444d183c70f1e) (w 0x185421980e501ba 0x15e42b58be5031e 0x1aec35c86bf0afa 0x1c409086a70ade)) (q (w 0x13a45c485b30b62 0x1e845dd856c8177 0xb445de87af0866 0x2e242d980990176) (w 0x48406988e90906 0x1a9c471888b00e2 0x27e475f84e900da 0x3ab452b8a3713fa)))) (q (q (q (w 0xc22036c0b30392 0x3c0a140718976 0x2419080330596 0x13cc5a34009814e) (w 0x2a2c35380871006 0x15bc5ec8ecb013a 0x1f4477409994ae 0x11427084f901c6)) (q (w 0x295c04c8009000e 0xc245ec8ecb03ce 0x1764756819513fa 0x3afc5ec830919a6) (w 0x1b40e4800113fa 0x1b605780ea8003 0x2922000c00114a5 0x1f60008215001a))) (q (q (w 0x403e836b123d 0x1f63ee80b48003 0x27f2024c7670092 0x72400085d908da) (w 0x29e359804c8133 0x2be0a284e107a5 0x18b404387cb1551 0x17f423f84dd04d2)) (q (w 0x10fc30587d309f6 0x2ee16f88ee8167 0x2d743dd83791791 0x210c077856f05a2) (w 0x218c0c083cb0ff2 0x13a4477890903ce 0x11dc2b640c593fa 0x1eb4212844d16ee)))))) (q (q (q (q (q (w 0x6244cd8b2f12fe 0x27f406285c30a42 0x2ec4cb894512e6 0x79c14081c90002) (w 0x2bc42140bb8132 0x15bc0c080b716ba 0x27f4290812b0612 0x243c44e40af91de)) (q (w 0x266c0bd87ad16ba 0x15bc00e85c31e76 0x14845a681210612 0x2ec057886313fa) (w 0x79c140890912e6 0x2cba057c0010392 0x2a2401340b782b6 0x31a013c443148a))) (q (q (w 0x27f205dc9fd0d4e 0x32e16f80c5818e 0x1b8c42586970a95 0x2ab2066c3c50796) (w 0x32f45ae824909c2 0x484184856f02f6 0x72405d80ae819f 0x29bc05b40018002)) (q (w 0x2be1ff8329130e 0x3df2000c00114a5 0xc642fd40b78b6a 0x35624588ae81a3) (w 0x35e26f8a650271 0xe44216843d08d5 0x236a06ec5db0842 0x37e46f88e91afe)))) (q (q (q (w 0x39634b844108d5 0x39e3218c1d10a9 0x1a3434380e5048d 0x6000898c81cb) (w 0x3ae4cb832d12e5 0xa8c0038d1713b1 0x131c2e582f3078a 0x23dc28383031a66)) (q (w 0x190c1ba8a0f1b56 0x18240f386ab009a 0x1a6c24e40ef8002 0x3c63218a0f0516) (w 0x3be000860901de 0x3ce0dd81990271 0xa3c55384370a09 0x71c74c864f097e))) (q (q (w 0x46bb8c1501e6 0x399401a8a9881e7 0x113c2648c731676 0xbdc19c40f58c12) (w 0x3e602a8b3b150a 0x3bc13380f301e9 0xca470a40f38002 0x113a07acb3b06ce)) (q (w 0x182407a849d06e2 0x3bc13380f301ff 0x157c2ba40ef8002 0x3a6407c829705b6) (w 0x284453380551676 0x11c401740f38c12 0x299c079850b0516 0x1b32017c6090d22))))) (q (q (q (q (w 0xba07cc695073e 0xffa080c00101de 0x40f38b3b0652 0x2c58141038202) (w 0x14e43ea84d5056a 0x1a4c43a85810a82 0x3bc0808103093a 0x1ab447040ef8002)) (q (w 0x236c0e287dc8203 0x435681cb1006 0x29aa081c6ab009a 0x1ab440188db118a) (w 0x1a6c11b88650866 0x3bc48e81030d96 0x1ab400d41038002 0x173a081c1030213))) (q (q (w 0x1ab4672410d8c5e 0x2312087c0ef0202 0xd1407641118d5a 0x185c0838cd10a2a) (w 0x16cc3178615095a 0x24404a814d024a 0xe2bd80030aee 0x212c24183110495)) (q (w 0x2fb2076cbc50fea 0xe1c42584591916 0x16c42d985b50f1e 0x26d462687250b5e) (w 0x22341578300820f 0x4cc2b580db0bea 0x24404a81070242 0x114418e80ed010e)))) (q (q (q (w 0xc41380d906ba 0x17bc35b86ad1116 0x238a06cc6110a9e 0x2eb42cf41138d5a) (w 0x15ac031850f0be2 0x48431e87a10ace 0x2d745fb86ad0f5e 0x44c30080d91392)) (q (w 0x18c35688de80c7 0x18e44f8bcd0222 0x4cc2b380db11d9 0x2d7206cc54f0242) (w 0x24404a80d9020e 0x54c228814901da 0x1b2c34e854f0d6e 0x246356888b11be))) (q (q (w 0x1dc458f8afd0809 0x27245a387bb010e 0x209c13380030c92 0xe9c39d8323053a) (w 0x1ab446f888b0122 0xe0c2a785ef0d6e 0x1b2c34d81390da6 0x2f340888113113e)) (q (w 0x40c0878be900c6 0x236a001c0ef0002 0x4041ff80030d5a 0xe11b810903ce) (w 0x20fa031cb7f11e9 0x3042b78589079e 0x20ba048c4e30216 0x1442c483c50ff2))))))))) (q (q (q (q (q (q (q (q (w 0x13a4053810b0182 0x3e8403181950122 0x42c01d406399ca 0x1fe441a80a70077) (w 0x174470806b078a 0xe2400c87ce80bb 0x20a42b785d50c4e 0xec06083270c7a)) (q (w 0x223c47e810b0fae 0x23e447a848311aa 0x1ae46a8903014e 0xd5447186f70e5d) (w 0xa1c1bc823d058a 0x101c20283b30762 0x2d743dd87710dfe 0x1442b783c51392))) (q (q (w 0x1adc2a7810b0182 0x156452f8bec8123 0x27245ae86b30f5e 0x155c2d780c10ade) (w 0x1ac0ca8091009a 0xf144088e2e80d7 0x30402888330ade 0x237c6c0810b0076)) (q (w 0x2a1c02e806300d6 0x407780030bde 0x1eec39481608007 0x30202ec7af14be) (w 0x42c00ac0150376 0x16bc2fb80c080c7 0x3a8a035c04d0aae 0x18c28840918006)))) (q (q (q (w 0x36600180010122 0x1ac2ed810b064d 0x2447c385db10b6 0x3664001800101b2) (w 0x161464240038006 0x24611c804080d7 0x10942138585091d 0x36e42281ee81b3)) (q (w 0x1de03d807703e1 0x148434882390f8d 0x1a4411c87c480f7 0x99c07f40ef8a42) (w 0x3382078c60901e2 0x54c1cf8dcb0ca2 0x6c40c8e65006a 0x79c1ff86ad0c12))) (q (q (w 0x177403340358002 0xd6001803500cf 0x3fe18c81c50091 0x192c36781cd1e95) (w 0x1de421785190a9a 0x56c09c81790d36 0x92415b84508203 0xcdc5648cf918ee)) (q (w 0x56c08086490922 0x40e13386ad0036 0x34c4282864b066d 0x1b2c2fe84350d3a) (w 0xffc081860f0886 0x40e356801b04ce 0x41e5ab8c150201 0x18940f68bd11345))))) (q (q (q (q (w 0x1fa450689ab14be 0x78c1cc41098092 0x2d741a08cd10e16 0xc5c0c084890a6a) (w 0x94c1a285ea821f 0x7bc1e68417012a 0xb943b389ab0eae 0xc042fa86d30706)) (q (w 0x148c446804b0136 0x43c09085670ad6 0x212c0c08109062e 0x1b941e283ef05aa) (w 0x1fc161831d0caa 0x8bc253877b08a2 0x1cec13b8c1502b6 0x23ac07f880311c6))) (q (q (w 0x23a435b85ef1116 0x79c00d8103020e 0x122025c6ad0002 0x1c1878097153a) (w 0x40c08388e90096 0x222c00d88eb19ca 0x435b86ad11b6 0x33ea025c5ef03ce)) (q (w 0x12c5e6407f8d3a 0x19c11b8003006a 0x24400140358006 0x9f2025c001006a) (w 0x3ec01780af130e 0xd400181e707fe 0xe0c10340678002 0x170c2df82d71096)))) (q (q (q (w 0xf1462c833e812b 0x2a3404a805110c2 0xb443dd87b50ee2 0x235447580410ade) (w 0x13403386b311b6 0x401a80030096 0x19e06385108097 0xc9c0288adb14f9)) (q (w 0x26e08580958d22 0x180444340af814e 0x36bc219865b1eea 0x1b9404b83070c7a) (w 0x396c1fa83eb000e 0x1c941ab8a8d0f1e 0x13a475681ed189a 0x5f43fa40ff94ae))) (q (q (w 0x3fc03489930906 0x3ab47658e8d09d2 0xb7c3538a3702a2 0x23a2057c0af14ae) (w 0x2a1c07fc3f51d2a 0x235446f88db0bde 0x17bc3a48f808207 0x1c5dc8d4a820f)) (q (w 0x176402c83f519ca 0x27f408380290062 0x26d4392878f0206 0x235446d88df11c2) (w 0x41e1f584028053 0x3fa081c0af0205 0x48408189fd01a6 0x236c46f85ef0052)))))) (q (q (q (q (q (w 0x1ab4014c0af11aa 0x1c01087d8815f 0x10cc2098ce507ea 0x6c46d88df0ad6) (w 0x182461188028043 0x236c2708ce509d6 0x3b403f8ce081ff 0x212c1fa8007012e)) (q (w 0x3fc62685af0b6a 0x13444f80210242 0x6c0e48b490d56 0x237c46d88c511aa) (w 0x8601480af11c2 0x110c451815b18ad 0x146401f40298866 0x3aa01fc5670ad6))) (q (q (w 0x3afc02989fd0a42 0xfd400380970176 0x141203fc0210d5a 0x1fc51b40af84ea) (w 0x1acc048804c80ff 0x1fe356807f0042 0x1ca42d78bdf03dd 0xc1c02e87930ba2)) (q (w 0x124c1fa80070b9a 0x159c2198523111a 0x79c625803f0ad6 0x8dc075c0ff11b6) (w 0x72400d80210242 0x50a076c07f11c2 0x1e040a4843b002e 0x158c21183870a46)))) (q (q (q (w 0x134421984590956 0x174c3c78533060e 0x2ca402e87250ba2 0x3ac1fa80070b9a) (w 0x842f781e70a9e 0x1adc00d88e311b6 0x1fc47081c901fe 0x31400bc23701da)) (q (w 0x1da02ec02100fe 0x3fc1fa80070b9a 0x5c063804d00ba 0x8403f88e111b6) (w 0x924044401783ce 0x1e8c4fa88288043 0xc241908589010e 0x4840988127009a))) (q (q (w 0xc242c080b080bb 0x8c40c5407f8bde 0x8da044c3a51a1e 0x1ab4058c01b0612) (w 0x82075c017018b 0x11fc0038bff19e6 0x143c29288410106 0x2d3446f88e9010e)) (q (w 0x111c06380d30642 0x5c2f7812113fa 0x112041c8d501d6 0x174c27083f5070a) (w 0x295c022c3090ade 0x237c4da89ab0f5e 0x5c04189fd018e 0x2d9a041c8d501d6))))) (q (q (q (q (w 0x30c58e40ed8d26 0x5ec06d40c3810e 0x122c547845d0f62 0xaf429b858d078a) (w 0x96c3088b490316 0x7446a80890462 0xe9407683f50186 0x22600b80eb0106)) (q (w 0x16bc0da848b05c5 0x1ebc470801d167e 0x224425837d1356 0x5c1fa87090186) (w 0xe94076804d11aa 0x3ac04181e7017e 0x36c083807281b7 0x3ac0f380bf074a))) (q (q (w 0x13cc40140db8106 0x23844758b471a2a 0x23144dc80870a4a 0x107c1908b4d0ade) (w 0x48406d8309018e 0x36e04180eb002e 0x173c24585af0369 0x1ebc020856f055a)) (q (w 0x2244258eb91356 0xfd4003801d03ce 0x3ac46a808301b6 0x2844014089802e) (w 0x266c475888d09e6 0x173c27085af1676 0x3b62b9801d0862 0x5ec28f85bd0b51)))) (q (q (q (w 0x1ca40f881ed0186 0x352061c0ed0f76 0x16bc01681b50d22 0x13843d78b3b0b9e) (w 0x60475c8b5d1356 0x209c2b980c31096 0x36c46a81e70112 0x1bc1fa801d009a)) (q (w 0x238400b808301d6 0x1cc2d781ce805b 0x237c02688d50aae 0x20c075802d11c2) (w 0x13c43d7810c805b 0x23ac5ae86b51356 0x23144dc88e1136a 0x31c20f856f11be))) (q (q (w 0x36c016854f0612 0x238c46a80830d6e 0xb607580170bde 0x173c22a89330f75) (w 0x33c03085af0a82 0x484184856f003a 0x18652b8521169a 0x3ac00b89fd08da)) (q (w 0x1c3e689b480df 0x1eec00487290dfe 0xc240f38045013a 0x1a9c4cb8ead088e) (w 0x295c03885d91eea 0xb435382df1d1a 0x5c075806f13fa 0x1acc01640459d7e))))))) (q (q (q (q (q (q (w 0x2d345b4844880df 0x107c290858900fe 0x1bc026830901b2 0x114075801703ce) (w 0x1ce053802c80df 0x166c24384f106c9 0x6542878a63168e 0x20dc410883f0e42)) (q (w 0x1743d18b4d0046 0x3ac0908069024e 0x16242b7806f005a 0x252c04389b90612) (w 0x1cc2238045083e 0x16bc04a405d802e 0x1a64d587af0b9e 0x15bc075805d03e2))) (q (q (w 0x107c4a580870612 0x5c0398447008a 0x2e5c1bd8aa880bb 0x8e01183f5000e) (w 0x8a041c3f50709 0x1c8439287590e86 0x21c02e895913ea 0x1bc223841f1296)) (q (w 0x1140398083005a 0x281a011c01701d6 0x8c47d882900d2 0x15bc2c4894b010e) (w 0x1cc1848447083e 0x5c075802d008a 0x4dc09e8020802f 0x1eec3d187028047)))) (q (q (q (w 0xb65a385d3032a 0x28c022c00d0a05 0x3a8c00bc01700bb 0x275c292834e80d3) (w 0x1a644c6851116fa 0x1be03480170bb6 0x35a006c00d0a21 0x5c08f4073919a)) (q (w 0x22603388c48107 0x263204ec01700cd 0x16bc2f4406380c6 0x26ac3d7801502ae) (w 0x21c03940a7931a 0x29c72381ef1006 0x4844c681e900c6 0x1a40038089013a))) (q (q (w 0x1bc1fa801711c2 0x1ce00b85110106 0x90461c8d2b048d 0x1f542d7814701ee) (w 0x18c053802b002a 0x14444d580c70f5e 0x22403981ed131a 0x1bc04188e100d2)) (q (w 0x3600b800d002e 0x3400b84131319 0x8e425f81f2801b 0x13420f8309012a) (w 0x47c05e86b30d5a 0x5e0068cfd001a 0x2f408f80911479 0x26c51e4063801a))))) (q (q (q (q (w 0x18c006811f017a 0x5e00b86ad07ee 0x3600b800d19f9 0x5e4eb875b16f9) (w 0x9e2031c2491889 0xb9c160406985ce 0x1ce17383fe80df 0x1a041c2fd000d)) (q (w 0x2ac003408985fe 0x26e1738baa812b 0x352a04ec2e718d1 0xb9c6b040a785ce) (w 0x30e1738e148157 0x259a067c2f5000d 0xb9c28940d585ce 0x3661738bf481af))) (q (q (w 0x187a06dc2e70ad1 0xb9c1c240eb85ce 0x17e02f800681db 0x1aa07bc2e716a1) (w 0x1b4003406b85ce 0x1e004800680db 0x2630785530d9d 0x15bc2b983090125)) (q (w 0x54077810a81ff 0x16bc1e2805081df 0x41e00680728207 0x42626681eb09dd) (w 0x13dc24680cf0ce1 0x26405e40cf8c8a 0x1b4a04cc11f001a 0x3da004c2ad0012)))) (q (q (q (w 0x16fc24886e51882 0x12c47d40f78c92 0x262086c00d11e2 0x266356811f150e) (w 0x62087c42705dd 0x15bc2c488290712 0x3447888fd111e 0x15bc02d88068223)) (q (w 0xefa089c30900fe 0x4564eb801706c6 0x38ba08bc6ad0132 0x1d7c3b78829078a) (w 0xc2420f81110b12 0x21ac048810d11f2 0x216c75f80931e92 0x23c435688fb0d66))) (q (q (w 0x74c184410d801a 0x287c10c88608223 0x38b437d876f0c7a 0x16bc31e8da48233) (w 0x4641e280511402 0x41c08888f50233 0x176c359809303d2 0x2643568ebd022e)) (q (w 0x434482800d11e2 0x74c06b411b91f6 0x49620f83090856 0x2f208dc0450235) (w 0x3b3a094c00d0002 0x10943af86e90086 0x10e348841f088e 0x304093856f16b9)))))) (q (q (q (q (q (w 0x87401d810b1056 0xf143d387ae824f 0x1d7c4278e970226 0x49c20f8043084a) (w 0x28ec04889110246 0x1a4408d800d1226 0x26408b85db0d5a 0x15bc78f40438252)) (q (w 0x1dbc2d78a1f0182 0x12a068c40901a2 0x16241844113801a 0x35ac29283968247) (w 0x252c04a80890042 0x107c22383090362 0x24c0f480910006 0x1a4400680430d66))) (q (q (w 0x26408b85db0d5a 0x288422f40438252 0x207c1e287fd13e2 0x48c3af80070ade) (w 0x21dc20f84470612 0xf143e440079e92 0x207c028863d0712 0xec08587d70dae)) (q (w 0x28f4048800710e2 0x34021886d10fe 0x45c2ed8f490baa 0x1e09486ad0132) (w 0x115432e858f00d9 0x22040f480910612 0x220408986291e92 0x34003891b12de)))) (q (q (q (w 0x26408b85db1e92 0x1e02281290d5a 0x1c00681e700e5 0x1cc09286288087) (w 0x45c2ed86ad001a 0x1b604c80070252 0x21dc440811910e1 0x104085407390da)) (q (w 0x1acc01b80930182 0x34021806d00e6 0x45c2ed86ad0236 0x11404c80070252) (w 0x1d7c2d282d6800f 0x5c1b083631586 0x6ec4a1401793ae 0x193c40c82910012))) (q (q (w 0x17e406c80c301d6 0x1ec0bf40378c12 0x7da036c5b90087 0x43408f803704ce) (w 0x14c09480070132 0x3182003c045000e 0x21a2022c4250abe 0x14e0068001000e)) (q (w 0x3d24434407b9e92 0x25614485648113 0x51c04cc02b02ad 0x54462809504ca) (w 0x21a44708511018e 0x1c75180170bb6 0x1684016409580f6 0xe0c4e982e30ade))))) (q (q (q (q (w 0x2f1c18c84f301a2 0x21c02d80831006 0x3a8c00b85db012a 0x235400688d700f6) (w 0x1c43488e111d6 0x1c058802d9e92 0x107c212807e8107 0x256215810e80ff)) (q (w 0x112c1a88b911119 0x10400e809502c6 0x12c45658410812b 0x2b6c457884b07da) (w 0x16bc2da80510182 0x13404a88df0aae 0x1c47088d500fe 0x15bc1a940c38d22))) (q (q (w 0x3441c189d31422 0x30c02d88030632 0x2384475800d11ae 0x1ec0168083150e) (w 0x28c0038089000e 0x33c277402d800e 0x344348001099a 0x16e7a48007005a)) (q (w 0x18ca03dc0010111 0x400380838036 0x13340008017001a 0x16c2ed800d005a) (w 0x1ea02dc0070112 0x34266802d0106 0x2fc023407b800e 0xab42708383104e)))) (q (q (q (w 0x3cc508856f008a 0x235c26685ed0d22 0x1ec471888b11aa 0x17c2f7865913f6) (w 0x21a400085b9009a 0x16c016800d000e 0x28c7a4800711c2 0x2942c94001800e)) (q (w 0x3b44fe402d810e 0x263400080070162 0x1c058898c808f 0x149c0d585a880b7) (w 0x212202fc01d111a 0x38c08884e10856 0x1c647788eb00e2 0x2bc45a6813f0569))) (q (q (w 0x35a03dc51b0d2e 0x1c417c807b0222 0x238402d89fd0176 0x1c00688d711de) (w 0x11c029898d0002 0xefa023c0070146 0x41c0004053917a 0x1724387854680b7)) (q (w 0xfc2038c0150376 0x2f1c3af85c71416 0x3400a81e900e2 0x302038c0470d22) (w 0x235a03dccf51b3e 0x15a041c007001a 0x15e24d80a9096e 0xc6a044c5250695)))))))) (q (q (q (q (q (w 0x2232052c0ad0282 0x5403880570112 0x29400381e9018e 0x3a8c288805b008e) (w 0x3a8c08a804680af 0x2a1a02bc0570bb6 0x1c602b8047018a 0x2232029c053069d)) (q (w 0x1ec00e8095015a 0x16c09280530faa 0x14e00380470002 0x17c68e8f3b043d) (w 0x2c47580950a4e 0x3fc66e400b9722 0x8ac116884b104e 0x30420888ae80bf))) (q (q (w 0x273c42583110452 0x7fc02f880309e6 0x17e34888eb11c2 0x17a044c02b0561) (w 0x280202fc8df1bd6 0x1d041e28acd062a 0x17c043802d13b2 0x3c5c8800b0112)) (q (w 0x5c09285d500a6 0x2e64474830f0162 0x235c46a88e111d6 0x16c0238007001a) (w 0x2e000807100ae 0x28d2007c109008d 0x218406684050c7a 0x182472c855f0706)))) (q (q (q (w 0x5c2ea85db0166 0x1334319801b0d22 0x235400688d7008e 0x400388e91732) (w 0x1c051800b001e 0x21a401a88e08003 0x4003800d11ae 0xc02580668017)) (q (w 0x3446b886911c2 0xe0058001000e 0xa005c60f00d5 0x3dc01f400f9e92) (w 0x44425895711be 0x143c269808d1006 0x23542b585670866 0x5e003800111b6))) (q (q (w 0x1cd4307844308f9 0x3dc080402d98ba 0x2b5c08e4035801a 0x212c467831103be) (w 0x27ac1e283cb0706 0xa9437c403f9c5a 0x15dc2bd862b000a 0x19846e1830b05a2)) (q (w 0x1dbc5468a1f1782 0xd446f803f0eda 0x7e4413803d005a 0x5c09f813b03ea) (w 0x1e8452f89c718ba 0x236c46a86a90092 0x188c445830f0002 0x235c00d88ef1d46))))) (q (q (q (w 0x33940718007001a 0x3446b88eb0002 0x160038003001e 0x15fc2d7867b17c1) (w 0x17941e5837311be 0x6cc40180111096 0x1d5c0028b9911d2 0x23543548049138e)) (q (w 0xc3c46d80031116 0x40078ce501c6 0x1c475800d11ae 0x1600388e1046e) (w 0x1c00bcce502b1 0xb600780830002 0x4003811911b5 0x140078083005a))) (w 0x1c470800711d6 0x2c0070146 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1695930),(1,12483543072),(2,1966266),(3,1523767),(4,1121523314499977369),(5,9187519004480523280431),(6,1581242),(8,118208171581585),(9,66498705320962372656046219),(10,1121525514597228658),(11,5030631855188320358869832361697312),(12,71281879755114352782148243267682295833),(13,14563565622),(14,14698537099),(15,8782530966035846037480816169443342),(16,8523364149782950002822),(17,8523364149783419871370),(18,1017933926738837618),(19,596756922482278332102608388210),(20,6774896802114429387439021291331615),(21,14161666199),(23,75264524642098970635665522),(24,1058472920454586482),(25,1040449725315358862),(27,1121528813870399535),(28,1121515066619011186),(29,9187460451637449138290),(32,1121523315506872434),(33,1121528812796493938),(34,1099010815800582349),(38,14362820694),(39,1080982120619196528),(40,136903963148402),(42,1121528813870252205),(44,8892389116448660373618),(46,33),(48,5030609578618385016248139151310879),(49,9150666051473898553478),(52,92370185011247),(54,1121528813870309490),(55,1053936882281431087),(57,5050914264794886889603940556734494),(58,9187537015030875889778),(59,29319661219454985995280398),(60,43524908566333550380703766),(61,9187460451088028811378),(62,560805281397808215825753889614347641307168),(63,1121523315238363278),(64,1121515618656813170),(66,942113),(69,8634071641874446803142),(71,132506923434153),(72,1121523315506864242),(73,1753174),(76,616566683599771424287813656690),(77,596756922519140291203740860463),(78,9187523510829668040751),(79,1040449725315358735),(80,1040445877024596103),(81,442401),(83,1040455772025176111),(85,8523413693780991197231),(87,1040430481513177223),(90,4594454426482128090202614164124268826668056608),(91,29319808766378283138105373),(92,968391028410359922),(93,136354139676786),(94,16643448862),(95,117658348617751),(96,136903963377778),(99,120410952581174),(100,14564335804),(101,1117025213437395058),(105,1058472920454709362),(106,7674777888648294653999),(109,8523413693780991475759),(110,614091105900292572029304561778),(111,104580717454789893650038810),(112,15436832979),(113,36574175444396339576037408),(114,337600155644457797560260334780218801733746),(115,74962293205222907535048912),(116,155186539809358292502740654338078587346978),(118,8671010164368804298799),(119,9187537021078056058994),(120,9187564043224971616371),(122,9187564043226314309777),(124,1121523862712033394),(125,1121528814138777714),(129,136896848830525),(130,1121528809910419486),(133,995415378846400626),(140,616528598119379447088528351264),(154,264946674421302480245042307089),(156,14228750536),(162,119311441690777),(165,136354006147224),(167,1753203),(171,75264487744112722690883698),(173,14832853192),(194,3579082724901046706193),(203,7969961829223145652376),(225,1121528812796502220),(228,2031731),(232,75264524646616315769389208),(236,14508844018487257410486286),(257,15436316700),(258,128658297282746),(262,2398324453952106733582),(270,8855365002463449587776),(279,9187559541275551695048),(284,1121516718302879858),(306,14832836817),(307,15705333875),(341,195614173281016867888986054670),(342,136903761952921),(358,9187564043223227007144),(380,8892371096552592826482),(387,12322785372643577421855),(388,127008090284239),(392,14832697501),(409,98968060395688),(413,16174653495),(417,120410617741466),(419,75264635322574959376261330),(420,102816485367922),(422,102816350888050),(429,1121528813064659058),(435,1085494517749325969),(447,1121528813132111986),(454,136352327991353),(456,132505379938511),(457,9187460452737296728210),(477,1103502319323422907),(478,136904970092658),(479,1121528264315601077),(519,995414829023428760),(520,119311374590104),(526,1058466323385409650),(527,1121523315238363340),(528,124259244089458),(535,120410953392282),(540,86441110935733452277014553),(563,9187518998431464382578),(583,69823546729544850863652978),(599,8671010155020405497970),(600,8043744285425212391538),(602,542281209391555010140188172302),(620,98967926169768),(638,1058470171474780360),(648,1884374),(656,120410953375858),(658,118211661160562),(660,75264524642106118736388210),(670,1121495274805854322),(675,1121515066552057970),(676,9187496483181502464114),(677,1085484071852146845),(687,1085495068377948360),(716,1085496718383448252),(732,1121528813870309583),(742,927828388281180175),(748,129208120270962),(749,15705358563),(751,121510196109427),(758,75264524574545525981036622),(761,75264266311108648865300594),(788,1753143),(792,34155069282441135797829663),(796,129207784546474),(831,134705409843314),(837,134154512908402),(840,16712114290),(902,1040449725382910154),(933,9150670557278186832060),(943,136902956515442),(948,1085494517279621265),(952,3547457),(967,3481935),(970,117110606110834),(971,1531950),(1002,136903291977842),(1016,124259646742642),(1017,124259109585010),(1048,842271545871089778),(1060,70730683825120790760251596),(1066,9150670557827942711496),(1072,136905037152370),(1094,80273610948662),(1105,12322780866295170981919),(1108,8634058125577939419334),(1112,75262532168530987465097330),(1113,986407080079966322),(1125,1085487371528036553),(1128,19647073926784454924361742),(1129,105563720712225),(1159,986406525491798130),(1201,120410818887794),(1222,2031846),(1237,3383583),(1239,124807254859944),(1245,1099003118413635752),(1249,1121520564580032626),(1259,136904365719666),(1269,11806425149669892284448),(1271,1099002568590942322),(1275,1121528813870096557),(1278,2031830),(1280,136905036890226),(1281,124256962101362),(1287,132506923630800),(1288,136904768422002),(1291,19647258394216945615552526),(1295,3514721),(1307,16644685902),(1309,14362869824),(1310,14362591262),(1319,16644292638),(1321,16644571200),(1323,2031712),(1325,124257364779122),(1331,136904768684146),(1340,1017931725836279922),(1341,19647110820264355939139598),(1344,14508844000472858901004302),(1347,136904970133618),(1348,72846304004942792456896626),(1360,990912327095312498),(1379,74962256293718162583183475),(1381,1121530463137374361),(1385,136903694557298),(1389,136903963025522),(1400,118211795632242),(1403,9187577548526832779416),(1410,29319845722916825407553568),(1413,1058460275534569670),(1426,1121528812259319953),(1428,10551893420373096783894),(1429,127007620407462),(1446,1040449725517127830),(1460,118211594018951),(1463,132505983983665),(1470,136904365981810),(1475,1121530463808970968),(1484,1053944571010342955),(1488,1058466323049701515),(1497,96718234826095207838384153),(1511,134155184070813),(1545,1085494518957662409),(1557,8892398117600668303566),(1569,127008761258150),(1573,1040450275608019079),(1582,1040450275608092807),(1584,134156593627341),(1590,1445717610041507888),(1606,1121528814138753193),(1611,62127843434550),(1621,1044962122311327951),(1632,981843547941068854),(1642,1121523315305160857),(1650,1080977166776803382),(1658,981904030141407378),(1674,932325396946477110),(1709,1040455773166624934),(1713,1098998170074448028),(1718,128107534688406),(1719,127008760782983),(1720,120410080534685),(1724,1040450824827379878),(1729,13355924648408021327914),(1733,7600923336362504347663),(1740,1884256),(1745,129207784399021),(1751,12322906976431257542670),(1765,1121528814205984944),(1767,136905036882101),(1817,2398328957001978265617),(1836,1121530463808970936),(1837,16644276252),(1838,1085496716705767594),(1842,1121528813870317752),(1873,1884275),(1874,32342344752912628957028366),(1878,16644784218),(1893,16644964464),(1906,596757829619378413292138127536),(1916,1058470170803527819),(1949,120410617389210),(1956,1302574),(1957,7084401006901038776476),(1965,990912328303599755),(1977,15436611648),(1978,16644915306),(1987,15436824666),(1990,15436726350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568399 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x299c02a89f70191 0xa007c609020a 0x3d24001c0070146 0x27dc5958598805b) (w 0xb34034826700aa 0xdb43048cd5013a 0x1c00d8e65170e 0x3a8c30481d1000a)) (q (w 0x140e4802d001a 0x3a8a01ac0070036 0x1c00d804d18ba 0xd601a80030d56) (w 0x200c275830d0269 0x120c05b884b0022 0x1647a488e91732 0x238406589fd11be))) (q (q (w 0x3446b88d511b6 0xd40018001000e 0x3ec008c005131a 0x4a01ec005006a) (w 0xbc63084a30a52 0x1a446b885c31e76 0x440028001001a 0x1444001819f006a)) (q (w 0x1c01a80c7007a 0xd402180048027 0x1442017c0010022 0x4401a803f950e) (w 0x101408185ce808f 0x1f443e78771143e 0x17541c1856f1b06 0x182401b8a1114ce)))) (q (q (q (w 0x11c4748b990a22 0x4c46f802d005e 0x235c0088035000a 0x446d80a3001a) (w 0x3a2009c00711c2 0x3d2c1c1805116de 0x222c1ad80411422 0x3446b884b0796)) (q (w 0xd47a4800711aa 0x1400886090006 0x13447482050d5e 0x4c01a80c7007a) (w 0x10c288402d800e 0x440028001150e 0x2e647a44005806a 0x144748483016e))) (q (q (w 0x4c425802d11be 0x3446b800311c2 0x1c00088db11aa 0xe03d8b7c8003) (w 0x2002c3f30001 0xf6c00040078692 0x4615d8000801b 0x2009c8310001)) (q (w 0xf84000402d8786 0xd63cb8000805f 0x201ec3fb0001 0xedc00040478782) (w 0x12e1dc80008093 0x2026c34d0001 0x270c000405387be 0x15e6e7800080ab))))) (q (q (q (q (w 0x202dcba10001 0x2a84000405f94b6 0x1a67ad800080cf 0x2035cef90001) (w 0xeec00040719162 0x20e4d7800080f7 0x2043cda30001 0x29e400040899376)) (q (w 0x2565e78000811b 0x204ec4670001 0x1446b4001809e 0x1fe03f8ac6809f) (w 0xd403f8d6f0155 0xa466088a280ff 0xa601a856b0866 0x99c75180370391))) (q (q (w 0x1a411740a3806a 0x177c0bd80df111a 0x159c014850f01fa 0x236c474801b1896) (w 0x1e4c01a82670016 0x1f4470400b8f52 0x7c40ec89ab054e 0xc3c00f800b0242)) (q (w 0x1a84471888b0bde 0x7243558093006a 0x13c47488eb11b6 0x2c03f814e8017) (w 0x21a41338ea30146 0xc240a7400b8d5a 0x6c00585cd0053 0x2e75180350d5a)))) (q (q (q (w 0x26ac16380b511c1 0x17bc5948a1703b2 0xc3c00f87e50d6e 0x13e01a88e31116) (w 0x15ac2198c97060d 0x1e4c00d804f0242 0x1446b830f003e 0x53c01a88e31116)) (q (w 0x11fc0c2401f91b6 0x238437286370b5e 0x15c04184d91006 0xdc6e580f1191a) (w 0x173400f88eb0c86 0x6c005803511b6 0xa475186ad10d2 0x72475186ad0036))) (q (q (w 0x32ac14a80da8017 0x341df401b9ab6 0x7e24d806a801b 0x2e01e80850015) (w 0x2c54380ef0a21 0x176422180a68053 0x50a027c00b006a 0x26342ec80d3011a)) (q (w 0x263202bc0290016 0x2c01480570062 0x236a014c02913fa 0x244202bc82f0712) (w 0x36bc219856f1166 0x10c10e83070ba6 0xa448c800b14a6 0x1ebc392878f1b16)))))) (q (q (q (q (q (w 0x235c43684391356 0x28ec01a882b121a 0x2382034c8d31226 0xc3c08c8835041a) (w 0x25c00580430002 0x2242a4406b806a 0x1a442f98af700fb 0x18c400b8a5680ff)) (q (w 0x2c000803500d6 0x2160058090802f 0x24d4060856f0031 0x2ecc3b780850216) (w 0x20bc46d8a3700ae 0x5c49c8897126e 0x5e00580350002 0x206c3b4815b1855))) (q (q (w 0x138427583030ce2 0x148442184b5041a 0x28dc04b80c70176 0x6601a800b0086) (w 0x110c609867f0ac5 0x15e04a8a890a96 0x3a9472d802f0f2a 0x25c00c82f91d5a)) (q (w 0x10c52b8f75146e 0x5e0058035002e 0x3d42e785af0111 0x138467287af06ce) (w 0x1e403b85731356 0x236c41388e103e2 0x27f435986910b9a 0x2c00b8093017e)))) (q (q (q (w 0x1a446980350052 0x6604b82aa802f 0x234c4c6806b1f19 0x5c288801700d2) (w 0xd40218072802f 0x5c4698a4f0016 0x5e01e8017147a 0x9942ad8b0b0725)) (q (w 0x3b4015852502ae 0x2c00a841d006a 0x1240408196802b 0x5600580150faa) (w 0x2c01a80ed1319 0xfa00ac017002a 0x29a014c0150016 0x13f421f8c43015e))) (q (q (w 0x176450187f3010e 0x12ba01fc00b006a 0x21c00983330896 0x176401f805f003e) (w 0xa44fe401f8016 0x12c72e4015802a 0x2c32181c31402 0x39c0158d6c8053)) (q (w 0xfe3218855141e 0x1d2c021c04915e1 0xa401f84fb0722 0x54288801f0016) (w 0x1d7a00ac017003e 0xa6005841f013a 0x1374033890f0041 0x13842d788a901aa))))) (q (q (q (q (w 0x1dbc50f85d30b9e 0x52c52989eb14ae 0x15bc22380350002 0x2c00b838d0612) (w 0x8600a80170052 0x16bc2da80950405 0x1441888d628053 0x3e1c0148b05078a)) (q (w 0x16147b9830f1b32 0x27bc01581570ade 0xd400b869116fa 0x842ed84210002) (w 0x844c6800b002a 0xe4402180c88003 0x18405e40218016 0x540a58849018e))) (q (q (w 0x2c2dc80350036 0x5c00083090042 0x8e42ad808a8053 0x13342f6837f16fa) (w 0xae00584210722 0x940728b690025 0xac06e801d0a42 0x176c210808d0722)) (q (w 0x5c00580010052 0x103c1174001802a 0xa445698d790822 0x3400b807f0752) (w 0x27f400a80010016 0xa600085110002 0x28400380710059 0x2c9427f83a90106)))) (q (q (q (w 0x28ec71986b31006 0x24c00e835b00de 0xe0c00b8035006e 0x1e00586911cb2) (w 0x14e402880490fa9 0x1c46585910abe 0x542f68609001e 0x2c2668001017e)) (q (w 0x44fe80170052 0xf446980010a22 0x2c5434001800a 0xc402d8012800f) (w 0x2c2ec8521004a 0x2802007c00713fa 0x2b4c2a380830c96 0x4e000800b0072))) (q (q (w 0x400583bd00ea 0x54007898c802b 0x4c2c48510801f 0x1c000800b077a) (w 0x2a041bb8a7a800f 0x4e40088638802b 0x234210804f00c6 0x27f400585d90062)) (q (w 0x1e003898d000e 0x4c0418265011d 0x2c1de8a0110c2 0x7c02c40118c86) (w 0x3c008898d0016 0x16fc03e4007800e 0x10434882ad1596 0x3e000800b001a))))))) (q (q (q (q (q (w 0x1a44008c0450559 0x1824000800b0082 0x3845be400f801e 0x1c00785db0016) (w 0x14ec1a38628801f 0x299c30781390fe2 0x14c50084c5055a 0x1a44565853d15b6)) (q (w 0x1c0058001001a 0xcec56584b08027 0x182407c869100da 0x3c00980010016) (w 0x162404c803a8027 0x275c5be804d0006 0x176c00bc0010016 0x76003800f0026))) (q (q (w 0x151c026858919e9 0x419d89d716fa 0x5200fc00b00aa 0x7c00e401591a2) (w 0x3c00380130bb6 0x180463689ea8027 0xab40048a670706 0x14c500875f0c7a)) (q (w 0x343488acb0a7a 0x23ac187800b0002 0x2600388d7006a 0x2c348801114cd) (w 0x2600486090002 0x134001802b0075 0x1c000800b13ae 0x4c00485db002e)))) (q (q (q (w 0x294c001c007001e 0x28dc04f80148013 0x27f47658631061e 0xd400180010012) (w 0x8c2928b4c801b 0x1c3401980651a2a 0x200c4fe80010016 0x38c2708ce509e6)) (q (w 0x235c47088ef11d6 0x3601a8003001a 0x12421780270685 0x3e0058521008e) (w 0x123c32785bf0dc9 0x258c345807b1512 0x27f40058521001e 0x26a007c00d0006))) (q (q (w 0x847728083066a 0xc240a285831512 0xbe400080350036 0x1da42a540118016) (w 0x218c40d802f0172 0x647528303061a 0x3ab43538a37012e 0xd40088a571eea)) (q (w 0xc00380010016 0x27f40078009001a 0x2e402b40098006 0x236c752884b005e) (w 0xd417c80110b9a 0x1c474800b0002 0x238400789fd11be 0x263400680030012))))) (q (w 0x1740018a4f0006 0x5007a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h91 h95 h97 h112 h126
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u62 := (R u126 Z3177 126)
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
  have good : Claims4 f s2568399 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3900,(R u1 Z9 1),(R u1 Z9 1)⟩,Z777,Z1606,Z2647⟩,⟨⟨Z293,Z3977,Z293,Z293⟩,(R u18 Z971 18),Z1854,Z2947⟩,⟨⟨Z455,Z4059,Z455,Z455⟩,(R Z1178 u119 119),Z2053,Z3341⟩,⟨⟨Z621,Z4148,Z621,Z621⟩,(R Z1362 u31 31),Z2252,Z3644⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3920,(R u1 Z104 1),(R u1 Z104 1)⟩,Z794,(R u34 Z1720 34),Z2699⟩,⟨⟨Z333,Z3998,Z333,Z333⟩,(R u82 Z1012 82),(R Z1900 u97 97),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z512,Z4079,Z512,Z512⟩,Z1213,Z2102,Z3462⟩,⟨Z650,Z1437,Z2307,Z3733⟩⟩,⟨⟨⟨Z184,Z3937,Z184,Z184⟩,(R u18 (R u1 Z840 1) 18),Z1779,(R Z2779 u62 62)⟩,⟨⟨Z377,Z4022,Z377,Z377⟩,Z1072,(R u98 Z1943 98),Z3091⟩,⟨⟨Z556,Z4110,Z556,Z556⟩,Z1242,(R u98 Z2154 98),Z3538⟩,⟨Z677,(R u95 Z1485 95),Z2364,Z3793⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3958,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z910 82),(R u34 Z1813 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z415 1),(R (R Z4041 u91 91) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1120 82),Z2011,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z597,Z4129,Z597,Z597⟩,(R u82 Z1316 82),Z2211,Z3602⟩,⟨Z721,(R u126 Z1536 126),(R u34 (R u18 Z2551 18) 34),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3904,(R u65 Z24 65),(R u65 Z24 65)⟩,Z781,(R (R Z1631 u31 31) u64 64),Z2678⟩,⟨⟨Z308,Z3982,Z308,Z308⟩,(R u18 Z982 18),Z1877,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z471,Z4063,Z471,Z471⟩,Z1187,(R Z2061 u112 112),Z3399⟩,⟨⟨Z626,Z4154,Z626,Z626⟩,Z1400,Z2259,Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3924,(R u65 Z118 65),(R u65 Z118 65)⟩,Z804,(R u98 Z1737 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z341,Z4006,Z341,Z341⟩,Z1038,(R u34 Z1906 34),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z519,Z4091,Z519,Z519⟩,Z1218,(R Z2112 u97 97),Z3467⟩,⟨Z654,(R Z1441 u91 91),(R (R Z2325 u111 111) u125 125),Z3741⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3943,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 (R u65 Z866 65) 82),Z1790,(R u126 Z2787 126)⟩,⟨⟨Z385,Z4027,Z385,Z385⟩,(R u18 Z1087 18),(R u98 Z1950 98),Z3113⟩,⟨⟨Z565,(R Z4115 u112 112),Z565,Z565⟩,Z1268,(R u98 Z2161 98),Z3553⟩,⟨Z701,Z1502,(R Z2377 u112 112),Z3801⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3964 u91 91),(R u65 Z238 65),(R u65 Z238 65)⟩,Z917,(R u98 Z1826 98),Z2904⟩,⟨⟨(R u1 Z423 1),(R Z4045 u91 91),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1132,Z2019,(R (R u126 Z3229 126) u128 128)⟩,⟨⟨Z605,(R Z4134 u112 112),Z605,Z605⟩,(R u82 Z1325 82),(R Z2220 u123 123),Z3615⟩,⟨Z735,(R u126 Z1541 126),(R u98 (R u82 Z2583 82) 98),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3911,(R u65 Z29 65),(R u65 Z29 65)⟩,Z785,(R u95 Z1640 95),Z2682⟩,⟨⟨Z315,Z3986,Z315,Z315⟩,(R u82 Z998 82),Z1886,(R u126 Z2992 126)⟩,⟨⟨Z489,Z4069,Z489,Z489⟩,Z1192,Z2070,Z3434⟩,⟨⟨Z632,Z4159,Z632,Z632⟩,Z1407,(R Z2271 u112 112),Z3686⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3929,(R u65 Z128 65),(R u65 Z128 65)⟩,Z815,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2733⟩,⟨⟨Z346,Z4011,Z346,Z346⟩,Z1053,(R u34 Z1918 34),(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z531,Z4099,Z531,Z531⟩,Z1225,(R u34 Z2119 34),Z3493⟩,⟨Z663,(R (R Z1470 u31 31) u61 61),Z2330,Z3759⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3949,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z891 18),(R Z1795 u97 97),(R u126 Z2794 126)⟩,⟨⟨Z401,Z4031,Z401,Z401⟩,(R u18 Z1095 18),(R (R Z1982 u47 47) u55 55),(R Z3121 u123 123)⟩,⟨⟨Z581,Z4119,Z581,Z581⟩,(R Z1283 u91 91),(R u59 Z2173 59),Z3575⟩,⟨Z705,(R Z1525 u62 62),(R (R Z2459 u47 47) u64 64),Z3809⟩⟩,⟨⟨⟨Z275,Z3969,Z275,Z275⟩,Z941,(R u98 Z1836 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4050,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1155 u31 31) u55 55),Z2028,Z3323⟩,⟨⟨Z612,(R Z4138 u112 112),Z612,Z612⟩,(R u82 Z1332 82),Z2229,Z3619⟩,⟨(R (R Z749 u31 31) u47 47),Z1547,Z2623,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3915,(R u1 Z89 1),(R u1 Z89 1)⟩,Z790,(R u34 (R u1 Z1666 1) 34),Z2693⟩,⟨⟨Z328,Z3994,Z328,Z328⟩,(R u82 Z1008 82),Z1893,(R u126 Z2998 126)⟩,⟨⟨Z498,Z4074,Z498,Z498⟩,Z1202,Z2091,Z3452⟩,⟨⟨Z638,Z4165,Z638,Z638⟩,Z1418,(R (R Z2297 u47 47) u61 61),Z3703⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3933,(R Z164 u2 2),(R Z164 u2 2)⟩,(R Z827 u112 112),Z1765,(R Z2751 u125 125)⟩,⟨⟨Z351,(R Z4017 u91 91),Z351,Z351⟩,Z1065,(R u98 Z1936 98),(R u59 Z3074 59)⟩,⟨⟨Z543,Z4106,Z543,Z543⟩,Z1229,(R u98 Z2145 98),Z3500⟩,⟨Z668,(R u95 Z1475 95),(R Z2354 u62 62),Z3763⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3954,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z903 82),(R u34 Z1801 34),Z2859⟩,⟨⟨Z405,(R Z4036 u91 91),Z405,Z405⟩,(R u82 Z1113 82),(R Z2006 u111 111),(R u126 Z3221 126)⟩,⟨⟨Z592,(R Z4124 u112 112),Z592,Z592⟩,(R u18 Z1299 18),(R u59 Z2190 59),Z3591⟩,⟨Z716,Z1532,Z2525,Z3817⟩⟩,⟨⟨⟨Z282,Z3973,Z282,Z282⟩,(R Z964 u91 91),(R u98 Z1840 98),(R u59 Z2926 59)⟩,⟨⟨(R u65 Z447 65),Z4055,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1161,Z2041,Z3333⟩,⟨⟨Z617,Z4144,Z617,Z617⟩,(R u59 Z1351 59),Z2240,Z3635⟩,⟨(R u95 Z762 95),(R u127 (R u95 Z1594 95) 127),(R (R Z2642 u119 119) u123 123),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3901 u91 91),(R u1 Z10 1),(R u1 Z10 1)⟩,Z778,(R (R Z1628 u31 31) u64 64),Z2652⟩,⟨⟨(R Z296 u66 66),Z3978,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z972 18),Z1866,Z2948⟩,⟨⟨Z459,Z4060,Z459,Z459⟩,Z1182,Z2056,Z3359⟩,⟨⟨Z622,Z4149,Z622,Z622⟩,Z1394,Z2253,Z3649⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3921,(R u65 Z115 65),(R u65 Z115 65)⟩,Z795,(R u34 (R Z1729 u2 2) 34),Z2700⟩,⟨⟨Z334,(R Z3999 u112 112),Z334,Z334⟩,Z1023,(R Z1901 u97 97),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z513,Z4081,Z513,Z513⟩,Z1214,Z2103,Z3463⟩,⟨Z651,Z1438,Z2309,Z3735⟩⟩,⟨⟨⟨Z185,Z3938,Z185,Z185⟩,(R u82 (R u65 Z859 65) 82),Z1780,(R u126 Z2781 126)⟩,⟨⟨Z378,Z4023,Z378,Z378⟩,Z1076,(R u98 Z1944 98),(R Z3097 u64 64)⟩,⟨⟨(R Z559 u91 91),Z4111,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1248,(R u98 Z2157 98),Z3540⟩,⟨Z690,(R Z1498 u125 125),(R u126 Z2365 126),Z3794⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3959,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z912 82),(R u34 Z1814 34),Z2897⟩,⟨⟨(R u1 Z417 1),(R Z4042 u91 91),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1121 82),Z2013,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨Z599,Z4130,Z599,Z599⟩,(R u82 Z1319 82),(R (R Z2217 u111 111) u123 123),Z3604⟩,⟨Z722,Z1538,(R u34 (R u18 Z2557 18) 34),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3906,(R u65 Z25 65),(R u65 Z25 65)⟩,Z782,(R u95 Z1633 95),Z2679⟩,⟨⟨Z309,(R Z3983 u91 91),Z309,Z309⟩,(R u18 Z985 18),Z1880,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z472,Z4065,Z472,Z472⟩,Z1189,(R Z2062 u112 112),Z3405⟩,⟨⟨Z628,Z4155,Z628,Z628⟩,Z1401,Z2265,Z3680⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3925,(R u65 Z125 65),(R u65 Z125 65)⟩,Z805,(R u98 Z1739 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z342,Z4008,Z342,Z342⟩,Z1039,(R u34 Z1910 34),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z522,Z4093,Z522,Z522⟩,Z1222,(R Z2114 u97 97),Z3488⟩,⟨Z657,(R Z1442 u91 91),(R (R Z2326 u111 111) u125 125),Z3745⟩⟩,⟨⟨⟨Z194,(R Z3944 u91 91),Z194,Z194⟩,(R u18 Z886 18),Z1791,(R u126 Z2788 126)⟩,⟨⟨Z391,Z4028,Z391,Z391⟩,(R u18 Z1088 18),Z1955,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z568,Z4116,Z568,Z568⟩,Z1271,(R u98 Z2163 98),Z3560⟩,⟨Z702,Z1503,(R (R Z2456 u47 47) u64 64),Z3803⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3965,(R u65 Z239 65),(R u65 Z239 65)⟩,Z922,(R u98 Z1827 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z424 1),(R Z4046 u91 91),(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1151 u31 31) u55 55),Z2020,Z3317⟩,⟨⟨Z606,(R Z4135 u112 112),Z606,Z606⟩,(R u82 Z1328 82),(R (R Z2221 u111 111) u123 123),Z3616⟩,⟨(R Z746 u47 47),(R u126 Z1542 126),(R u98 (R u82 Z2586 82) 98),Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3912,(R u65 Z31 65),(R u65 Z31 65)⟩,Z786,Z1643,Z2690⟩,⟨⟨Z317,Z3988,Z317,Z317⟩,(R u82 Z999 82),Z1887,Z2994⟩,⟨⟨Z491,(R Z4070 u112 112),Z491,Z491⟩,Z1197,Z2076,Z3437⟩,⟨⟨Z633,Z4160,Z633,Z633⟩,Z1411,(R Z2275 u112 112),Z3688⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3930,(R u65 Z129 65),(R u65 Z129 65)⟩,Z817,Z1746,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z347,Z4012,Z347,Z347⟩,Z1057,(R u34 Z1922 34),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z536,Z4103,Z536,Z536⟩,Z1226,(R u34 Z2128 34),Z3495⟩,⟨Z664,(R (R Z1471 u31 31) u61 61),Z2331,Z3760⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3950,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 (R Z900 u2 2) 18),(R Z1796 u97 97),Z2795⟩,⟨⟨Z402,Z4032,Z402,Z402⟩,(R u82 Z1103 82),(R (R Z1983 u47 47) u55 55),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z586,Z4120,Z586,Z586⟩,Z1288,(R u59 Z2178 59),Z3579⟩,⟨Z706,(R Z1526 u62 62),(R (R Z2460 u47 47) u64 64),Z3810⟩⟩,⟨⟨⟨Z276,Z3970,Z276,Z276⟩,Z950,(R u98 Z1837 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4051,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u95 Z1157 95),Z2031,Z3325⟩,⟨⟨Z613,(R Z4139 u112 112),Z613,Z613⟩,Z1337,Z2230,Z3620⟩,⟨(R (R Z750 u31 31) u47 47),(R u127 (R u95 Z1583 95) 127),Z2624,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3916,(R u1 Z100 1),(R u1 Z100 1)⟩,Z791,(R u34 (R u1 Z1668 1) 34),Z2695⟩,⟨⟨Z329,Z3995,Z329,Z329⟩,(R u82 Z1009 82),Z1894,(R u126 Z3003 126)⟩,⟨⟨Z504,Z4075,Z504,Z504⟩,Z1210,Z2093,Z3456⟩,⟨Z645,Z1432,(R (R Z2299 u47 47) u61 61),Z3706⟩⟩,⟨⟨⟨Z172,Z3934,Z172,Z172⟩,(R u18 (R u1 Z833 1) 18),Z1770,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z352,Z4018,Z352,Z352⟩,Z1069,(R u98 Z1937 98),(R u59 Z3079 59)⟩,⟨⟨Z545,Z4107,Z545,Z545⟩,Z1230,(R u98 Z2148 98),Z3505⟩,⟨Z669,(R u95 Z1476 95),(R u126 Z2361 126),Z3764⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3955,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z906 82),(R u34 Z1802 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z406,(R Z4038 u91 91),Z406,Z406⟩,(R u82 Z1114 82),(R (R Z2008 u111 111) u119 119),(R u126 Z3222 126)⟩,⟨⟨Z593,Z4125,Z593,Z593⟩,(R u18 Z1302 18),Z2198,Z3594⟩,⟨Z718,(R u126 Z1533 126),(R Z2537 u97 97),Z3823⟩⟩,⟨⟨⟨Z287,Z3974,Z287,Z287⟩,(R Z967 u91 91),(R u98 Z1841 98),(R u59 Z2927 59)⟩,⟨⟨(R u65 Z449 65),(R Z4056 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u95 Z1163 95),Z2043,Z3335⟩,⟨⟨Z618,Z4145,Z618,Z618⟩,(R u59 Z1356 59),Z2241,Z3639⟩,⟨(R u95 Z764 95),(R u127 (R u95 Z1595 95) 127),(R Z2644 u123 123),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3902,(R u1 Z11 1),(R u1 Z11 1)⟩,Z779,(R (R Z1629 u31 31) u64 64),Z2653⟩,⟨⟨(R Z298 u66 66),Z3979,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z974 18),Z1867,Z2958⟩,⟨⟨Z460,Z4061,Z460,Z460⟩,Z1184,(R Z2058 u112 112),Z3395⟩,⟨⟨Z624,Z4150,Z624,Z624⟩,Z1395,Z2257,Z3651⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3922,(R u65 Z116 65),(R u65 Z116 65)⟩,Z796,(R u98 Z1735 98),Z2710⟩,⟨⟨Z335,(R Z4000 u112 112),Z335,Z335⟩,Z1025,(R Z1903 u97 97),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z517,Z4083,Z517,Z517⟩,Z1215,Z2106,Z3464⟩,⟨Z652,Z1439,Z2311,Z3738⟩⟩,⟨⟨⟨Z187,Z3940,Z187,Z187⟩,(R u82 (R u65 Z862 65) 82),Z1781,Z2782⟩,⟨⟨Z382,Z4024,Z382,Z382⟩,(R u18 Z1077 18),(R u98 Z1948 98),Z3111⟩,⟨⟨(R Z562 u91 91),Z4112,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1254,(R u98 Z2158 98),Z3542⟩,⟨Z694,Z1500,(R u126 Z2374 126),Z3799⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3962,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z914 82),(R u34 Z1815 34),Z2898⟩,⟨⟨(R u1 Z420 1),(R Z4043 u91 91),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1126,Z2016,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨Z600,Z4131,Z600,Z600⟩,(R u82 Z1322 82),(R Z2218 u111 111),Z3613⟩,⟨Z723,(R u126 Z1539 126),(R u34 (R u18 Z2560 18) 34),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3907,(R u65 Z26 65),(R u65 Z26 65)⟩,Z783,(R u95 Z1634 95),Z2680⟩,⟨⟨Z310,(R Z3984 u91 91),Z310,Z310⟩,(R u18 Z986 18),Z1881,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z483 u2 2),Z4067,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1190,(R Z2063 u112 112),Z3417⟩,⟨⟨Z630,Z4156,Z630,Z630⟩,Z1404,Z2269,Z3682⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3926,(R u65 Z126 65),(R u65 Z126 65)⟩,Z808,(R u98 Z1740 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z344,Z4009,Z344,Z344⟩,Z1046,(R u34 Z1911 34),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z524,Z4095,Z524,Z524⟩,Z1223,(R Z2115 u97 97),Z3489⟩,⟨Z659,Z1447,(R (R Z2328 u111 111) u125 125),Z3756⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3945,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z887 18),Z1792,Z2789⟩,⟨⟨Z398,Z4029,Z398,Z398⟩,(R u18 Z1089 18),Z1958,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z575,Z4117,Z575,Z575⟩,Z1280,Z2166,Z3568⟩,⟨Z703,Z1506,(R Z2457 u47 47),Z3806⟩⟩,⟨⟨⟨Z244,Z3966,Z244,Z244⟩,Z934,(R u98 Z1828 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z429,(R Z4047 u91 91),Z429,Z429⟩,(R (R Z1153 u31 31) u55 55),Z2021,Z3318⟩,⟨⟨Z607,(R Z4136 u112 112),Z607,Z607⟩,(R u82 Z1329 82),(R (R Z2222 u111 111) u123 123),Z3617⟩,⟨(R (R Z747 u31 31) u47 47),(R u126 Z1545 126),(R u98 (R u82 Z2587 82) 98),Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3913,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z787,(R Z1658 u128 128),Z2691⟩,⟨⟨Z318,Z3989,Z318,Z318⟩,(R u82 Z1000 82),Z1888,Z2995⟩,⟨⟨Z492,Z4072,Z492,Z492⟩,Z1199,Z2083,Z3439⟩,⟨⟨Z634,Z4162,Z634,Z634⟩,Z1412,Z2276,Z3690⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3931 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,Z820,Z1752,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z349,Z4013,Z349,Z349⟩,Z1058,(R u34 Z1923 34),(R u59 Z3042 59)⟩,⟨⟨Z539,Z4104,Z539,Z539⟩,Z1227,(R u34 Z2132 34),Z3496⟩,⟨Z665,(R (R Z1473 u31 31) u61 61),Z2333,Z3761⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3951,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z901 82),Z1799,(R u126 Z2799 126)⟩,⟨⟨Z403,(R Z4034 u91 91),Z403,Z403⟩,(R u82 Z1107 82),(R (R Z1984 u47 47) u55 55),(R Z3123 u128 128)⟩,⟨⟨Z588,Z4121,Z588,Z588⟩,(R u18 Z1290 18),(R u59 Z2180 59),Z3582⟩,⟨Z713,Z1529,Z2488,Z3813⟩⟩,⟨⟨⟨Z277,Z3971,Z277,Z277⟩,Z953,(R u98 Z1838 98),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z443 65),Z4053,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1158,Z2034,Z3327⟩,⟨⟨Z614,Z4142,Z614,Z614⟩,(R u59 Z1345 59),Z2233,Z3632⟩,⟨(R u95 Z756 95),(R u127 (R u95 Z1588 95) 127),Z2630,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3918,(R u1 Z101 1),(R u1 Z101 1)⟩,Z792,(R u34 (R u1 Z1669 1) 34),Z2696⟩,⟨⟨Z330,Z3996,Z330,Z330⟩,(R u82 Z1010 82),Z1898,(R u126 Z3004 126)⟩,⟨⟨(R Z509 u66 66),Z4076,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1211,Z2094,Z3458⟩,⟨Z646,Z1433,(R (R Z2300 u47 47) u61 61),Z3726⟩⟩,⟨⟨⟨Z175,Z3935,Z175,Z175⟩,(R u18 (R u1 Z836 1) 18),Z1777,Z2753⟩,⟨⟨Z353,Z4019,Z353,Z353⟩,Z1070,(R u98 Z1938 98),(R u59 Z3080 59)⟩,⟨⟨Z547,Z4108,Z547,Z547⟩,Z1231,(R u98 Z2151 98),Z3524⟩,⟨Z670,Z1478,Z2362,Z3767⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3956,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z907 82),(R u34 Z1810 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z4039 u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1115 82),(R (R Z2009 u111 111) u119 119),(R u126 Z3223 126)⟩,⟨⟨Z594,Z4126,Z594,Z594⟩,(R u18 Z1305 18),Z2200,Z3595⟩,⟨Z719,Z1534,(R Z2538 u97 97),Z3826⟩⟩,⟨⟨⟨Z288,Z3975,Z288,Z288⟩,(R Z969 u91 91),Z1850,(R u59 Z2928 59)⟩,⟨⟨(R u65 Z450 65),Z4057,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u95 Z1169 95),Z2044,Z3337⟩,⟨⟨Z619,Z4146,Z619,Z619⟩,(R u59 Z1357 59),Z2242,Z3641⟩,⟨(R u95 Z767 95),(R u127 (R u95 Z1599 95) 127),(R (R Z2645 u119 119) u123 123),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3903,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z780,(R (R Z1630 u31 31) u64 64),Z2671⟩,⟨⟨Z300,Z3981,Z300,Z300⟩,(R u18 Z981 18),Z1872,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z462,Z4062,Z462,Z462⟩,Z1186,(R Z2059 u112 112),Z3397⟩,⟨⟨Z625,Z4153,Z625,Z625⟩,Z1399,Z2258,Z3652⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3923 u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,Z797,(R u98 Z1736 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z336,Z4004,Z336,Z336⟩,Z1027,Z1905,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z518,(R Z4085 u112 112),Z518,Z518⟩,Z1217,Z2109,Z3465⟩,⟨Z653,Z1440,(R (R Z2323 u111 111) u125 125),Z3739⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3942,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 (R u65 Z864 65) 82),Z1789,Z2783⟩,⟨⟨Z383,(R Z4025 u112 112),Z383,Z383⟩,(R u18 Z1081 18),(R u98 Z1949 98),Z3112⟩,⟨⟨(R Z564 u91 91),Z4114,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1259,(R u98 Z2160 98),Z3543⟩,⟨Z695,Z1501,(R u126 Z2375 126),Z3800⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3963,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 (R Z916 u66 66) 82),Z1824,Z2901⟩,⟨⟨(R u1 Z421 1),(R Z4044 u91 91),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1129,Z2017,(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨Z601,(R Z4133 u112 112),Z601,Z601⟩,(R u82 Z1323 82),(R (R Z2219 u111 111) u123 123),Z3614⟩,⟨Z724,Z1540,(R u98 (R u82 Z2577 82) 98),Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3909 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z784,(R u95 Z1637 95),Z2681⟩,⟨⟨Z314,Z3985,Z314,Z314⟩,(R u82 Z997 82),Z1882,Z2965⟩,⟨⟨Z486,Z4068,Z486,Z486⟩,Z1191,Z2064,Z3424⟩,⟨⟨Z631,Z4158,Z631,Z631⟩,Z1406,(R Z2270 u112 112),Z3684⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3928,(R u65 Z127 65),(R u65 Z127 65)⟩,Z814,(R u98 Z1742 98),Z2732⟩,⟨⟨Z345,Z4010,Z345,Z345⟩,Z1052,(R u34 Z1916 34),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z529,Z4097,Z529,Z529⟩,Z1224,(R Z2116 u97 97),Z3491⟩,⟨Z660,(R (R Z1469 u31 31) u61 61),Z2329,Z3758⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3946,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z890 18),(R Z1794 u97 97),(R u126 Z2793 126)⟩,⟨⟨Z400,Z4030,Z400,Z400⟩,(R u18 Z1094 18),(R (R Z1979 u47 47) u55 55),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z579,Z4118,Z579,Z579⟩,(R Z1282 u91 91),Z2170,Z3572⟩,⟨Z704,Z1514,(R (R Z2458 u47 47) u64 64),Z3808⟩⟩,⟨⟨⟨Z247,Z3967,Z247,Z247⟩,Z935,(R u98 Z1829 98),(R Z2908 u119 119)⟩,⟨⟨(R u65 Z437 65),(R Z4048 u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1154 u31 31) u55 55),Z2025,Z3319⟩,⟨⟨Z611,(R Z4137 u112 112),Z611,Z611⟩,(R u82 Z1331 82),Z2223,Z3618⟩,⟨(R (R Z748 u31 31) u47 47),(R u126 Z1546 126),Z2594,Z3861⟩⟩⟩,⟨⟨⟨⟨Z88,Z3914,Z88,Z88⟩,Z789,(R u34 (R u1 Z1663 1) 34),Z2692⟩,⟨⟨Z320,Z3993,Z320,Z320⟩,(R u82 Z1007 82),Z1892,(R u126 Z2997 126)⟩,⟨⟨Z497,Z4073,Z497,Z497⟩,Z1200,Z2088,Z3451⟩,⟨⟨Z637,Z4163,Z637,Z637⟩,Z1413,Z2285,Z3697⟩⟩,⟨⟨⟨Z139,Z3932,Z139,Z139⟩,(R Z826 u112 112),Z1763,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z350,Z4014,Z350,Z350⟩,Z1064,(R u98 Z1932 98),Z3071⟩,⟨⟨Z542,(R Z4105 u112 112),Z542,Z542⟩,Z1228,(R u34 Z2135 34),Z3498⟩,⟨Z667,(R u95 Z1474 95),Z2342,Z3762⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3952 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z902 82),(R u34 Z1800 34),Z2802⟩,⟨⟨Z404,(R Z4035 u91 91),Z404,Z404⟩,(R u82 Z1109 82),(R (R Z2005 u111 111) u119 119),(R u126 Z3220 126)⟩,⟨⟨Z590,Z4122,Z590,Z590⟩,(R u18 Z1293 18),(R u59 Z2186 59),Z3589⟩,⟨Z715,(R u126 Z1530 126),Z2512,Z3816⟩⟩,⟨⟨⟨Z281,(R Z3972 u112 112),Z281,Z281⟩,Z962,(R u98 Z1839 98),Z2912⟩,⟨⟨(R u65 Z446 65),Z4054,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u95 Z1160 95),Z2040,Z3328⟩,⟨⟨Z616,Z4143,Z616,Z616⟩,(R u59 Z1350 59),Z2236,Z3633⟩,⟨(R u95 Z758 95),(R u127 (R u95 Z1589 95) 127),(R (R Z2641 u119 119) u123 123),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3919,(R u1 Z102 1),(R u1 Z102 1)⟩,Z793,(R u34 Z1715 34),Z2697⟩,⟨⟨Z331,Z3997,Z331,Z331⟩,(R u82 Z1011 82),(R Z1899 u97 97),Z3015⟩,⟨⟨(R Z510 u66 66),Z4077,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1212,Z2096,Z3460⟩,⟨Z648,Z1436,(R (R Z2302 u47 47) u61 61),Z3730⟩⟩,⟨⟨⟨Z176,Z3936,Z176,Z176⟩,(R u18 (R u1 Z838 1) 18),Z1778,(R Z2778 u62 62)⟩,⟨⟨Z362,Z4020,Z362,Z362⟩,Z1071,(R u98 Z1942 98),(R u59 Z3081 59)⟩,⟨⟨Z551,Z4109,Z551,Z551⟩,Z1235,(R u98 Z2152 98),Z3536⟩,⟨Z671,(R u95 Z1484 95),(R u126 Z2363 126),Z3769⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3957,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z909 82),(R u34 Z1812 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u1 Z411 1),(R Z4040 u91 91),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1119 82),(R (R Z2010 u111 111) u119 119),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z595,Z4127,Z595,Z595⟩,Z1311,Z2205,Z3596⟩,⟨Z720,(R u126 Z1535 126),(R Z2539 u97 97),Z3829⟩⟩,⟨⟨⟨Z289,Z3976,Z289,Z289⟩,Z970,Z1852,Z2946⟩,⟨⟨(R u65 Z452 65),Z4058,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u95 Z1172 95),Z2047,Z3339⟩,⟨⟨Z620,Z4147,Z620,Z620⟩,(R u59 Z1361 59),Z2247,Z3642⟩,⟨(R Z772 u111 111),(R u95 (R Z1600 u91 91) 95),(R (R Z2646 u119 119) u123 123),Z3899⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
