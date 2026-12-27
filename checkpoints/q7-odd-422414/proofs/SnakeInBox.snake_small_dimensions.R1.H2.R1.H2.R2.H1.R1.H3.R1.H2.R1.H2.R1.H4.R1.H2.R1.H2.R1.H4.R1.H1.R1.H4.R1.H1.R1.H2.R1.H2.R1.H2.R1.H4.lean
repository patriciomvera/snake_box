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
private def s2387281 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16241279011) (lf 90119) (lf 90119)) (lf 7046766631) (lf 101553901283135817486237712) (lf 136905641238745)) (node (node (lf 112711552966797) (lf 15369683030) (lf 112711552966797) (lf 112711552966797)) (lf 131953275011216) (lf 1777753) (lf 3309863)) (node (lf 47830836387863) (lf 12684992669) (lf 1089997568963535010) (lf 3375457)) (node (lf 8117414157133615939724) (lf 58829979639883) (lf 16175177963) (lf 10201071640))) (node (node (node (lf 2617368583) (lf 16241279022) (lf 2617368583) (lf 2617368583)) (lf 1400875) (lf 63228026183699) (lf 15839494332)) (node (node (lf 113259362508938) (lf 15435874400) (lf 113259362508938) (lf 113259362508938)) (lf 4094074901) (lf 119311441666201) (lf 3277117)) (node (lf 48932092846089) (lf 1745097) (lf 128108608643239) (lf 3441003)) (node (lf 53330676293663) (lf 981897982156300426) (lf 132507057856721) (lf 10469507100))) (node (node (node (lf 84122371432583) (lf 13825065024) (lf 84122371432583) (lf 84122371432583)) (lf 4094009357) (lf 6241820755) (lf 3293449)) (node (node (lf 1812111379) (lf 131956831289446) (lf 1812111379) (lf 1812111379)) (lf 1466519) (lf 120960977617098) (lf 3162439)) (node (lf 7969822190145161560200) (lf 118210990497927) (lf 136905372803303) (lf 3277175)) (node (lf 811043) (lf 15906513101) (lf 134706483585203) (lf 548894))) (node (node (node (lf 13624254603) (lf 16107044931) (lf 13624254603) (lf 13624254603)) (lf 1360113478899384334) (lf 5973401683) (lf 3391773)) (node (lf 14161240211) (lf 136901614280857) (lf 14832853149) (lf 3162451)) (node (lf 120407060603027) (lf 7047159881) (lf 1630362445917470794) (lf 9664225296)) (node (lf 1876141) (lf 114363102478478) (lf 136905641074869) (lf 1335360)))) (node (node (node (node (lf 9518817198302440800262) (lf 475182) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046897705) (lf 114912858284177) (lf 136905574121688)) (node (node (lf 43432789811215) (lf 133055269191766) (lf 43432789811215) (lf 43432789811215)) (lf 63225878437907) (lf 66526963769431) (lf 3408175)) (node (lf 118207768879251) (lf 1441187618913452064) (lf 893029) (lf 3490145)) (node (lf 1288047087694594062) (lf 99740291233316286277107722) (lf 15906726061) (lf 119856968712216))) (node (node (node (lf 9597689991) (lf 13825065018) (lf 9597689991) (lf 9597689991)) (lf 58827831894059) (lf 118211795902611) (lf 3187075)) (node (node (lf 82209907429036952849072140) (lf 16643981408) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12685090997) (lf 1117012018962530504) (lf 3375425)) (node (lf 84628054252200188107194376) (lf 1876181) (lf 127558852821158) (lf 3244397)) (node (lf 53328528777233) (lf 1679437) (lf 132506990739632) (lf 119857237147676))) (node (node (node (lf 900812294652502150) (lf 1876032) (lf 900812294652502150) (lf 900812294652502150)) (lf 11611234445) (lf 6241820693) (lf 3457297)) (node (node (lf 5570224147) (lf 133056611369066) (lf 5570224147) (lf 5570224147)) (lf 1515577) (lf 120410617757850) (lf 3375433)) (node (lf 32437673631771) (lf 127007486173319) (lf 136904835915945) (lf 3449251)) (node (lf 1859747) (lf 15906480269) (lf 134156727763122) (lf 786462))) (node (node (node (lf 11476885643) (lf 119860592590926) (lf 11476885643) (lf 11476885643)) (lf 35737416622121) (lf 5839151127) (lf 3440927)) (node (lf 29139004497941) (lf 1414163272303001626) (lf 53332555800657) (lf 3424599)) (node (lf 119857237680266) (lf 14564270279) (lf 130307900334283) (lf 9664462864)) (node (lf 56628003282983) (lf 53331750412365) (lf 991335) (lf 14362001443)))) (node (node (node (node (lf 1204363) (lf 14362001454) (lf 1204363) (lf 1204363)) (lf 15637749927) (lf 1080978823360118984) (lf 136904768684216)) (node (node (lf 25840603750407) (lf 15369715802) (lf 25840603750407) (lf 25840603750407)) (lf 133602810945683) (lf 53332287332377) (lf 3162419)) (node (lf 14429642899) (lf 614467) (lf 2007269) (lf 3309923)) (node (lf 18144022470673) (lf 129207314784459) (lf 132507057627309) (lf 128653061865496))) (node (node (node (lf 11208351879) (lf 827450) (lf 11208351879) (lf 11208351879)) (lf 94569476931722) (lf 120410953375891) (lf 3293443)) (node (node (lf 114910844559497) (lf 15705350250) (lf 114910844559497) (lf 114910844559497)) (lf 9002857885867424759956) (lf 51133398278171) (lf 3522881)) (node (lf 119309428007061) (lf 43435608825863) (lf 1908841) (lf 3375473)) (node (lf 53330676293649) (lf 6241787981) (lf 1990771) (lf 131951865233436))) (node (node (node (lf 2885804043) (lf 16241279040) (lf 2885804043) (lf 2885804043)) (lf 15906250925) (lf 14295916693) (lf 3162391)) (node (node (lf 10134659219) (lf 136355683172466) (lf 10134659219) (lf 10134659219)) (lf 66524816023593) (lf 53332555816989) (lf 3293515)) (node (lf 32437673615379) (lf 1035945575462789254) (lf 132506789159081) (lf 3383707)) (node (lf 10773348927599370633250) (lf 1504246261309063238) (lf 16712114419) (lf 15704342558))) (node (node (node (lf 9887797121271134789642) (lf 126457662455886) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 62125695688721) (lf 119311441748119) (lf 3178789)) (node (lf 99516339626131) (lf 35738222026805) (lf 1585320401323098192) (lf 3277145)) (node (lf 51131384569883) (lf 15638077641) (lf 129758144512170) (lf 131951059927056)) (node (lf 15503532199) (lf 62128917192783) (lf 843863) (lf 786467)))) (node (node (node (node (lf 1105927) (lf 1876014) (lf 1105927) (lf 1105927)) (lf 12416524425) (lf 50033618231379) (lf 15906611389)) (node (node (lf 81605370723237347941498886) (lf 133055537627226) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 3825639475) (lf 103972048106303450790821912) (lf 3391803)) (node (lf 48929945346057) (lf 696393) (lf 7047274535) (lf 3309929)) (node (lf 35736342749209) (lf 120410416439435) (lf 1657386792527921232) (lf 10469228572))) (node (node (node (lf 13356032135) (lf 16107044922) (lf 13356032135) (lf 13356032135)) (lf 3020251149) (lf 1089988771796639890) (lf 3514795)) (node (node (lf 7674638256168252850316) (lf 16242221170) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1515687) (lf 1558296054712582170) (lf 3227973)) (node (lf 7969714099905612644488) (lf 118211393167559) (lf 66528037642313) (lf 3539313)) (node (lf 10805772432) (lf 14832738507) (lf 63228563054643) (lf 1335326))) (node (node (node (lf 5033517067) (lf 14630469699) (lf 5033517067) (lf 5033517067)) (lf 8707709976289488486540) (lf 16443482325) (lf 3522841)) (node (lf 10403111059) (lf 16711622837) (lf 14832853205) (lf 3457359)) (node (lf 50031738740763) (lf 4899528713) (lf 9150666052578913616040) (lf 10939924496)) (node (lf 1417385) (lf 114912858267791) (lf 16443662517) (lf 376867))) (node (node (node (lf 95118293049483) (lf 136353267253326) (lf 95118293049483) (lf 95118293049483)) (lf 132503030833297) (lf 118761685926038) (lf 3309861)) (node (lf 954862087519248530) (lf 35738221977629) (lf 1859683) (lf 3490139)) (node (lf 121506572230805) (lf 15638012041) (lf 62129722712141) (lf 10200793112)) (node (lf 1384489) (lf 53331750395921) (lf 8121032761) (lf 15436374118))))) (node (node (node (node (node (lf 155655) (lf 16241680498) (lf 155655) (lf 155655)) (lf 3825606697) (lf 132505178595533) (lf 136905641238713)) (node (node (lf 918828891648401546) (lf 126458199326806) (lf 918828891648401546) (lf 918828891648401546)) (lf 131953274978448) (lf 53332287348821) (lf 3326247)) (node (lf 47830836371475) (lf 103915929829532) (lf 1089999767986790562) (lf 3408225)) (node (lf 8117414155484147122316) (lf 50033081278475) (lf 132507057873101) (lf 10201096216))) (node (node (node (lf 4764852231) (lf 16643981358) (lf 4764852231) (lf 4764852231)) (lf 32438747504683) (lf 102158438002440724053245970) (lf 134156258083004)) (node (node (lf 113259362508934) (lf 15704342624) (lf 113259362508934) (lf 113259362508934)) (lf 12416622771) (lf 136903762043033) (lf 3309885)) (node (lf 84628054144109948558278664) (lf 1876169) (lf 128108608413863) (lf 3457387)) (node (lf 35736342732825) (lf 1053955576194228362) (lf 132507057660081) (lf 10469531676))) (node (node (node (lf 92918464454791) (lf 14362001472) (lf 92918464454791) (lf 92918464454791)) (lf 7315365933) (lf 7852433491) (lf 3326221)) (node (node (lf 5570207763) (lf 133056342933606) (lf 5570207763) (lf 5570207763)) (lf 12013854871) (lf 990912328639266970) (lf 3211591)) (node (lf 1269787) (lf 127007083520135) (lf 132506789404873) (lf 3309943)) (node (lf 1368227) (lf 14027432077) (lf 133605898215603) (lf 13825064990))) (node (node (node (lf 10403045515) (lf 16241279043) (lf 10403045515) (lf 10403045515)) (lf 1360112928808026126) (lf 5973401671) (lf 3522845)) (node (lf 14161436819) (lf 136901614182553) (lf 14832803997) (lf 3277139)) (node (lf 120407060603019) (lf 5973286921) (lf 1630362445917470762) (lf 113259361976336)) (node (lf 1876149) (lf 114363102445710) (lf 16443416757) (lf 1335363)))) (node (node (node (node (lf 1138823) (lf 524334) (lf 1138823) (lf 1138823)) (lf 7046766601) (lf 132505178595473) (lf 136905574121656)) (node (node (lf 43433863553039) (lf 136353804124246) (lf 43433863553039) (lf 43433863553039)) (lf 11289920812058490978322) (lf 53332287348761) (lf 3457327)) (node (lf 10268893319) (lf 1441187618913386528) (lf 1876195) (lf 3514795)) (node (lf 1288047087694561294) (lf 120410416455883) (lf 130307900154029) (lf 10201333784))) (node (node (node (lf 11208302727) (lf 14362001466) (lf 11208302727) (lf 11208302727)) (lf 58827831861259) (lf 133605361361107) (lf 3195139)) (node (node (lf 82209907429036952849072136) (lf 15435874405) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12416622741) (lf 977398781112287384) (lf 3440961)) (node (lf 119307817394327) (lf 125358554317000) (lf 1044962122311188646) (lf 3309933)) (node (lf 53330676293661) (lf 5436448843) (lf 132506990543024) (lf 10469769244))) (node (node (node (lf 900812294652559497) (lf 15435874368) (lf 900812294652559497) (lf 900812294652559497)) (lf 15906218155) (lf 14564368595) (lf 3490065)) (node (node (lf 3422773267) (lf 136355146301546) (lf 3422773267) (lf 3422773267)) (lf 35737953542169) (lf 1810525) (lf 3162443)) (node (lf 50029859676187) (lf 127008023044231) (lf 128108608430249) (lf 3187075)) (node (lf 434211) (lf 8707854109071898132620) (lf 1099011914909499570) (lf 827422))) (node (node (node (lf 13624369291) (lf 13825212494) (lf 13624369291) (lf 13624369291)) (lf 62125695688745) (lf 5839052823) (lf 3473695)) (node (lf 46731190542357) (lf 1414163272302936090) (lf 53332555800609) (lf 3473751)) (node (lf 119857170497674) (lf 15638012103) (lf 130307900137643) (lf 15369109520)) (node (lf 56628003266567) (lf 62127843434573) (lf 991319) (lf 14362632278)))) (node (node (node (node (lf 1335435) (lf 14630469678) (lf 1335435) (lf 1335435)) (lf 12416589993) (lf 941365585509941392) (lf 16443613405)) (node (node (lf 43432789794823) (lf 126458467762266) (lf 43432789794823) (lf 43432789794823)) (lf 16308920467) (lf 66526963769417) (lf 3309875)) (node (lf 14429642887) (lf 680003) (lf 1892455) (lf 3342691)) (node (lf 35736342749213) (lf 120410282221707) (lf 15906480301) (lf 131951596797976))) (node (node (node (lf 13355835527) (lf 1876026) (lf 13355835527) (lf 13355835527)) (lf 128654337392778) (lf 133605092909203) (lf 3326211)) (node (node (lf 6493974569610265067656) (lf 16107044965) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1515699) (lf 51133398212635) (lf 3547567)) (node (lf 119309428072601) (lf 47834057990151) (lf 66528037642343) (lf 3457393)) (node (lf 88521223381137) (lf 5436448781) (lf 7718330451) (lf 133051376877596))) (node (node (node (lf 5033287691) (lf 16643981376) (lf 5033287691) (lf 5033287691)) (lf 12684992653) (lf 14832836821) (lf 3277079)) (node (lf 10403094675) (lf 66524816023577) (lf 53332555767837) (lf 3342667)) (node (lf 50029859659795) (lf 1646665) (lf 136904835670185) (lf 83572547584016)) (node (lf 1384611) (lf 1504246261309063182) (lf 136905641320661) (lf 16107044894))) (node (node (node (lf 86321394720907) (lf 128656685744206) (lf 86321394720907) (lf 86321394720907)) (lf 62126769446957) (lf 119311441649815) (lf 3195173)) (node (lf 99516339658901) (lf 35738222026797) (lf 1585320401323098144) (lf 3359067)) (node (lf 85837127663781805736280084) (lf 14027399305) (lf 129758144315562) (lf 133050571571216)) (node (lf 127004935774343) (lf 53331750412305) (lf 1684412238985478230) (lf 1335392)))) (node (node (node (node (lf 2617319431) (lf 15435874350) (lf 2617319431) (lf 2617319431)) (lf 15637881001) (lf 47834460741651) (lf 16376496348)) (node (node (lf 113809185431691) (lf 136354072559706) (lf 113809185431691) (lf 113809185431691)) (lf 4094074931) (lf 136903762043093) (lf 3473723)) (node (lf 48932092846103) (lf 696397) (lf 6913024039) (lf 3342697)) (node (lf 53328528793625) (lf 129206509461643) (lf 1657386792527921200) (lf 10940022812))) (node (node (node (lf 7305658333200028598407) (lf 16241279034) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234859) (lf 1089990970819895442) (lf 3547567)) (node (node (lf 7674638256168252850312) (lf 16643981413) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1515671) (lf 1558295504352788506) (lf 3260741)) (node (lf 7969822190145161576596) (lf 127007486189767) (lf 66528037642281) (lf 3539315)) (node (lf 319523) (lf 15906480331) (lf 13651113095330339110962) (lf 376862))) (node (node (node (lf 9597722763) (lf 786499) (lf 9597722763) (lf 9597722763)) (lf 26941189349391) (lf 16443416725) (lf 3244315)) (node (lf 12013723795) (lf 12416524441) (lf 121510733455517) (lf 3490127)) (node (lf 50031738707987) (lf 5973352521) (lf 1925227) (lf 9664053264)) (node (lf 1482921) (lf 113813078204559) (lf 134706483601589) (lf 1335342))) (node (node (node (lf 95118293082253) (lf 119861129461846) (lf 95118293082253) (lf 95118293082253)) (lf 132503030800529) (lf 972895731106496662) (lf 3326245)) (node (lf 1237015) (lf 35738221912093) (lf 106994141352965631956762658) (lf 3539291)) (node (lf 121506572181645) (lf 8560262142083443769480) (lf 62129722712109) (lf 10939990040)) (node (lf 3288670247) (lf 62128917192777) (lf 8120901689) (lf 15704809578))))) (node (node (node (node (node (lf 286727) (lf 16643981347) (lf 286727) (lf 286727)) (lf 3288670217) (lf 114912858316945) (lf 136905641107641)) (node (node (lf 1171471) (lf 128657222615126) (lf 1171471) (lf 1171471)) (lf 1466419) (lf 48934106603545) (lf 3309867)) (node (lf 10256777027746147745798) (lf 35738222010417) (lf 827491) (lf 3440993)) (node (lf 8117414157133615890572) (lf 99739700883462732043010058) (lf 132507057873069) (lf 113259898847256))) (node (node (node (lf 2617434119) (lf 524346) (lf 2617434119) (lf 2617434119)) (lf 58827026571307) (lf 120410953392339) (lf 134156258083004)) (node (node (lf 113259295359110) (lf 16107044960) (lf 113259295359110) (lf 113259295359110)) (lf 12685058227) (lf 136903762026649) (lf 3326269)) (node (lf 84628054252200188107210772) (lf 1745101) (lf 127008828350631) (lf 3506539)) (node (lf 53328528777241) (lf 1053962173263995018) (lf 132506789224625) (lf 113260167282716))) (node (node (node (lf 92919001391241) (lf 14630469696) (lf 92919001391241) (lf 92919001391241)) (lf 11879686315) (lf 6241853525) (lf 3162383)) (node (node (lf 1812127763) (lf 136354877866086) (lf 1812127763) (lf 1812127763)) (lf 1368215) (lf 120960977617050) (lf 3293511)) (node (lf 17044376608787) (lf 127008023109831) (lf 132506789404841) (lf 3342711)) (node (lf 1400995) (lf 15906611405) (lf 134156727894226) (lf 14362001438))) (node (node (node (lf 11476787339) (lf 16643981379) (lf 11476787339) (lf 11476787339)) (lf 1450033) (lf 5973401623) (lf 3359007)) (node (lf 7748434236364146507923) (lf 33539064422427) (lf 14832738461) (lf 3342675)) (node (lf 85772310036618) (lf 99135754527527676485877768) (lf 1630362445917274154) (lf 117657408552976)) (node (lf 1026919682631073954) (lf 113813011087502) (lf 9150688575524852891828) (lf 13825064995)))) (node (node (node (node (lf 1204359) (lf 548910) (lf 1204359) (lf 1204359)) (lf 11879653543) (lf 132505178579089) (lf 136905573990584)) (node (node (lf 25840603750411) (lf 14630518874) (lf 25840603750411) (lf 25840603750411)) (lf 12148170899) (lf 66526426882073) (lf 3506479)) (node (lf 118207768879239) (lf 1441187618644951072) (lf 1908965) (lf 3539297)) (node (lf 1288046537603203086) (lf 129206509478091) (lf 16175177933) (lf 15369175064))) (node (node (node (lf 13355786375) (lf 14630469690) (lf 13355786375) (lf 13355786375)) (lf 90067113590792198824411146) (lf 133604958691475) (lf 3227907)) (node (node (lf 97317584773263) (lf 15436914790) (lf 97317584773263) (lf 97317584773263)) (lf 16443220149) (lf 1117012018828214424) (lf 3473729)) (node (lf 119307280507017) (lf 1630279) (lf 127558852591782) (lf 3342701)) (node (lf 35736342700049) (lf 6241755211) (lf 132506722107568) (lf 126454307012636))) (node (node (node (lf 1138699) (lf 15704342592) (lf 1138699) (lf 1138699)) (lf 12685025453) (lf 14832804051) (lf 3522833)) (node (node (lf 5570256915) (lf 133057014022256) (lf 5570256915) (lf 5570256915)) (lf 66524816023605) (lf 53332555817045) (lf 3195211)) (node (lf 32437539397651) (lf 963883583378350214) (lf 136905372803273) (lf 3219847)) (node (lf 368681) (lf 1695823) (lf 133605831098546) (lf 1875998))) (node (node (node (lf 13624500363) (lf 13825253454) (lf 13624500363) (lf 13624500363)) (lf 35737416622097) (lf 12617969311018801217558) (lf 3490079)) (node (lf 10182981059645284720658) (lf 1414162721943142426) (lf 53332555735073) (lf 3539287)) (node (lf 1286173) (lf 13490512009) (lf 129207851638955) (lf 126453501706256)) (node (lf 10847144904496058220550) (lf 53331750412361) (lf 942183) (lf 14630469667)))) (node (node (node (node (lf 1335443) (lf 786478) (lf 1335443) (lf 1335443)) (lf 11879653513) (lf 1080978823225868432) (lf 16443613373)) (node (node (lf 43433863667727) (lf 128657491050586) (lf 43433863667727) (lf 43433863667727)) (lf 1089970077883973778) (lf 53332287234073) (lf 3211577)) (node (lf 963853893275631750) (lf 811075) (lf 7047274595) (lf 3178857)) (node (lf 53328528793629) (lf 129206375243915) (lf 8855504637150434525356) (lf 133051108442136))) (node (node (node (lf 11208417415) (lf 15435874362) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 133605361344659) (lf 3350935)) (node (node (lf 7674566190327676371080) (lf 16108003440) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12416606375) (lf 1558296054712647754) (lf 3178821)) (node (lf 119309428007049) (lf 98531217785703672605851654) (lf 62129454243913) (lf 3482023)) (node (lf 10805805208) (lf 7315628109) (lf 7718330419) (lf 136349911810076))) (node (node (node (lf 2885902347) (lf 13825065027) (lf 2885902347) (lf 2885902347)) (lf 15906349229) (lf 16443449557) (lf 3375385)) (node (lf 12013707411) (lf 11511308765289616048152) (lf 53332555702301) (lf 3359055)) (node (lf 32437673615371) (lf 5973286983) (lf 8855486620552901755048) (lf 85771570872336)) (node (lf 1417379) (lf 1504246261309030414) (lf 136905641320629) (lf 16241279006))) (node (node (node (lf 95117487743115) (lf 131955220676686) (lf 95117487743115) (lf 95117487743115)) (lf 62126769446953) (lf 118211661586583) (lf 3227941)) (node (lf 117108525703317) (lf 35738222026781) (lf 1585320401323032608) (lf 3391835)) (node (lf 85837127663781805736280076) (lf 15638143177) (lf 129207784521898) (lf 136349106503696)) (node (lf 15503515783) (lf 62127843434513) (lf 2039929) (lf 1876131)))) (node (node (node (node (lf 4764803079) (lf 15704342574) (lf 4764803079) (lf 4764803079)) (lf 15637749897) (lf 63228026200147) (lf 16376496316)) (node (node (lf 113809185431687) (lf 827488) (lf 113809185431687) (lf 113809185431687)) (lf 4094107701) (lf 119311441764505) (lf 3506491)) (node (lf 31337759285257) (lf 11953940565911115726914) (lf 6912794663) (lf 3359083)) (node (lf 35736342749201) (lf 129207314768011) (lf 1657386792527724592) (lf 10469359644))) (node (node (node (lf 9740205152083120300038) (lf 16643981370) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 4094042157) (lf 1089990970954113170) (lf 3178761)) (node (node (lf 7674638256168252833928) (lf 16644874360) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12416508055) (lf 121510733439131) (lf 3293509)) (node (lf 7969822186296669536392) (lf 113812943986823) (lf 62129453998121) (lf 3162487)) (node (lf 352291) (lf 13758980237) (lf 134706483716307) (lf 475166))) (node (node (node (lf 10403029131) (lf 15435874371) (lf 10403029131) (lf 10403029131)) (lf 1360113478899417126) (lf 9003002018649834406036) (lf 3277083)) (node (lf 14161207443) (lf 16711622825) (lf 14832853197) (lf 3539279)) (node (lf 50031738707979) (lf 7047094345) (lf 59930565173323) (lf 9664151568)) (node (lf 1876137) (lf 114363102478534) (lf 16712114389) (lf 475171))) (node (node (node (lf 112710479126669) (lf 14362083414) (lf 112710479126669) (lf 112710479126669)) (lf 97318323159184) (lf 118761685827734) (lf 3162407)) (node (lf 17044108140563) (lf 11658617006051033448476) (lf 133606435250403) (lf 3244381)) (node (lf 8117288054694580748428) (lf 1663051) (lf 13429720636300764741676) (lf 10200924184)) (node (lf 3825541159) (lf 53331750363153) (lf 66527500640313) (lf 16107044899))))) (node (node (node (node (node (lf 548871) (lf 16644333688) (lf 548871) (lf 548871)) (lf 3825541129) (lf 132505178595529) (lf 136904835801273)) (node (node (lf 25840603766799) (lf 131955757547606) (lf 25840603766799) (lf 25840603766799)) (lf 63225878454323) (lf 53332287348809) (lf 3359023)) (node (lf 10268893331) (lf 1441187618913452080) (lf 860261) (lf 3473761)) (node (lf 1288047087694594070) (lf 99740291179273090748661770) (lf 15906726093) (lf 117657945423896))) (node (node (node (lf 4764917767) (lf 548922) (lf 4764917767) (lf 4764917767)) (lf 32438747488267) (lf 133605092925651) (lf 3162371)) (node (node (lf 1187857) (lf 16241279072) (lf 1187857) (lf 1187857)) (lf 16443154611) (lf 136903761928345) (lf 3350935)) (node (lf 84628054252200188107210760) (lf 1876173) (lf 127558852821190) (lf 3539307)) (node (lf 35736342732817) (lf 1053962173398212746) (lf 132506990739664) (lf 117658213859356))) (node (node (node (lf 110511187435657) (lf 786496) (lf 110511187435657) (lf 110511187435657)) (lf 12684992683) (lf 5973385237) (lf 3244303)) (node (node (lf 3422740499) (lf 131957099724906) (lf 3422740499) (lf 3422740499)) (lf 101167016493206) (lf 120960977551514) (lf 3342663)) (node (lf 17044376608779) (lf 118211393151111) (lf 136904835915977) (lf 3424633)) (node (lf 1466531) (lf 14832738445) (lf 134156727894194) (lf 14630469662))) (node (node (node (lf 13624270987) (lf 117661569302606) (lf 13624270987) (lf 13624270987)) (lf 35737416622125) (lf 5839151175) (lf 3408159)) (node (lf 46730922074131) (lf 1414163272303001642) (lf 995415378645057692) (lf 3359063)) (node (lf 119857237680274) (lf 14027399367) (lf 1630361895557480490) (lf 119856431841296)) (node (lf 1368103) (lf 1712209) (lf 991347) (lf 13825761358)))) (node (node (node (node (lf 1335431) (lf 13825065006) (lf 1335431) (lf 1335431)) (lf 12416524455) (lf 132505178546321) (lf 1121530463204868280)) (node (node (lf 43432789794827) (lf 14630559834) (lf 43432789794827) (lf 43432789794827)) (lf 16308936883) (lf 66526963769429) (lf 3522863)) (node (lf 14429659287) (lf 581699) (lf 1941733) (lf 3162467)) (node (lf 1318945) (lf 113813212455051) (lf 16175177901) (lf 126454038577176))) (node (node (node (lf 10134610055) (lf 786490) (lf 10134610055) (lf 10134610055)) (lf 129204227498123) (lf 133605361377491) (lf 3260675)) (node (node (lf 97316510998665) (lf 15704342629) (lf 97316510998665) (lf 97316510998665)) (lf 16443154581) (lf 1794139) (lf 3506497)) (node (lf 119307280490633) (lf 56630151028807) (lf 127008761233574) (lf 3285391)) (node (lf 53330676293657) (lf 7315497035) (lf 1085497268139327664) (lf 128653330300956))) (node (node (node (lf 1812062219) (lf 16107044928) (lf 1812062219) (lf 1812062219)) (lf 11879686285) (lf 16443416787) (lf 3277077)) (node (node (lf 5570453523) (lf 136355548954736) (lf 5570453523) (lf 5570453523)) (lf 35737953443865) (lf 53332555817037) (lf 3244363)) (node (lf 50031738724379) (lf 1035941177416278150) (lf 136905372803241) (lf 3416479)) (node (lf 434217) (lf 44535523139599) (lf 2007157) (lf 15435874334))) (node (node (node (lf 7453250302387237781643) (lf 15369617486) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62126769446959) (lf 119311441748167) (lf 3522847)) (node (lf 86321931657363) (lf 1548349) (lf 53332287299617) (lf 3178841)) (node (lf 51129237069837) (lf 14564335817) (lf 129758144512202) (lf 128652524994576)) (node (lf 11342766215) (lf 62127843434569) (lf 942167) (lf 14631067738)))) (node (node (node (node (lf 89070240874630) (lf 827438) (lf 89070240874630) (lf 89070240874630)) (lf 15637815465) (lf 1728595) (lf 16443482301)) (node (node (lf 81605370651179753903570950) (lf 131956025983066) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1482805) (lf 66526963769369) (lf 3359035)) (node (lf 1253401) (lf 630857) (lf 7047274567) (lf 3211625)) (node (lf 18144022437905) (lf 129207314800843) (lf 1974385) (lf 136349643374616))) (node (node (node (lf 13355901063) (lf 15704342586) (lf 13355901063) (lf 13355901063)) (lf 4094009387) (lf 981902380739747986) (lf 3482023)) (node (node (lf 7674638247921714299016) (lf 16241279077) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12416606359) (lf 1558296054712647706) (lf 3195205)) (node (lf 6789122479188201341064) (lf 98531217821732469624815622) (lf 62129454243881) (lf 3506545)) (node (lf 10805805200) (lf 14027432139) (lf 7718199347) (lf 286750))) (node (node (node (lf 5033385995) (lf 14362001475) (lf 5033385995) (lf 5033385995)) (lf 15906218125) (lf 14564368533) (lf 3424537)) (node (lf 14161191059) (lf 12416622745) (lf 12839352759550854397980) (lf 3408207)) (node (lf 50029859659787) (lf 7047028807) (lf 9150634525732254580904) (lf 9663922192)) (node (lf 1482915) (lf 1504245711217672206) (lf 16443662549) (lf 16643981342))) (node (node (node (lf 112709673787531) (lf 133054732320846) (lf 112709673787531) (lf 112709673787531)) (lf 62126769446929) (lf 118761685926086) (lf 3260709)) (node (lf 954862087250813074) (lf 33539064504349) (lf 1585320401054597152) (lf 3473755)) (node (lf 103914386186389) (lf 14564270217) (lf 1941613) (lf 85772107743256)) (node (lf 1035920284480454790) (lf 62128917192781) (lf 8121032793) (lf 15435874339)))) (node (node (node (node (lf 1543626759) (lf 16107044910) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034123400) (lf 50033618214931) (lf 16376365244)) (node (node (lf 79174434898054) (lf 1876064) (lf 79174434898054) (lf 79174434898054)) (lf 3825639445) (lf 136903762043081) (lf 3522875)) (node (lf 48932092846101) (lf 1679561) (lf 128108608643271) (lf 3391851)) (node (lf 53328528793617) (lf 1053962173398221003) (lf 1657386792259289136) (lf 10469457948))) (node (node (node (lf 9740205152083657170950) (lf 548928) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3288702989) (lf 1744981) (lf 3211529)) (node (node (lf 1204243) (lf 128658296356966) (lf 1204243) (lf 1204243)) (lf 1466535) (lf 120410684874907) (lf 3342661)) (node (lf 7969822190145161576584) (lf 127008023060679) (lf 108807751456828358694338600) (lf 3252619)) (node (lf 417827) (lf 14832771277) (lf 134706483716275) (lf 524318))) (node (node (node (lf 11476770955) (lf 15704342595) (lf 11476770955) (lf 11476770955)) (lf 1360113478899417102) (lf 1761367) (lf 3375389)) (node (lf 12013756563) (lf 16711622809) (lf 121510733389981) (lf 3211601)) (node (lf 85232590957988797898440714) (lf 5436416009) (lf 59930564976683) (lf 9664200720)) (node (lf 1482925) (lf 936862535504150670) (lf 16712114357) (lf 1335354))) (node (node (node (lf 112711552868493) (lf 14362124374) (lf 112711552868493) (lf 112711552868493)) (lf 131953275011240) (lf 118211594469526) (lf 3211559)) (node (lf 17044108140551) (lf 12685058205) (lf 1053968771944571042) (lf 3318163)) (node (lf 8117414157133615939732) (lf 50033081294923) (lf 13429734148748914294828) (lf 10201022488)) (node (lf 2751782921) (lf 62128917192721) (lf 13872496542763149099064) (lf 16107462768))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15f2469c42f08ed 0x9dc40548d58a12 0x9bc3af48d784e2 0xf4246cc8d70eb6) (w 0x22a443c88db87e2 0xdbc19548dd919e 0xf941b383e091bf 0x238e2f8888a91c3)) (q (w 0x1aa4472c7510cc9 0x23a624b878e91cf 0x1e4a475c7510d51 0x23b646788a5092e) (w 0x684477c159030d 0x23c644d87d7107a 0xf82479c065013d 0x18ec35848f5880a))) (q (q (w 0x228247bc30d0d63 0x1aba474c8c511d2 0x23e6336830d0c72 0x20ba3a3c7490e8d) (w 0x13f429348fb82b2 0x23fe250832a91fb 0x13da480c7510d0d 0x56441a49038342)) (q (w 0x239438049059126 0x1a5a484c18b120f 0xffc3b646978ea2 0xffc3ab490b9182) (w 0x1bfc33c490d8fa6 0xc74487c1d10d7a 0x244e0d884f69223 0x1302343c8eb0d0d)))) (q (q (q (w 0x8442ac4915872e 0x246601783e2922f 0xf8c48dc3b711bd 0x247e3a88730923b) (w 0x248620284090655 0x19ba491c38f0655 0x1cfc394466f8c76 0x15f618e857d0d72)) (q (w 0x1cdc325c70b0c95 0x249e2de856e924b 0xc32494c9010e61 0x13443d8492b84de) (w 0x1cd4335492d912e 0xbd43d8492f8d16 0x24ce19683e29263 0x24d618482f50f51))) (q (q (w 0x220a49bc10d08f9 0x231249cc5e90bd6 0x622471c93911c6 0x24f60d0893b82b2) (w 0x24fe41185eb1021 0x230248ec91d07c9 0x8a412f494183e2 0x25163dd87bd1287)) (q (w 0x251e0d0819d0ed1 0xc3427b85fd0b3d 0x17f635487010e62 0xa2c338874b0d21) (w 0x14ec2cd469183a2 0xdbc23e426b84d6 0x100c195494986ce 0x6224a5c367069e))))) (q (q (q (q (w 0x92c30e494d925e 0x1a5c354494f848e 0x254e18482e712a3 0x15ca4aac5810b4d) (w 0x112c48d49578b02 0x256e251861092b3 0x62a4aec5d10b91 0x18224afc30b11ce)) (q (w 0x1fac00b49618a9a 0x2596385870892c7 0x25a627a89678d5e 0x1cd436c496b8616) (w 0x1b6e38586da8db3 0x241c27a496d8d1a 0x1bce3a886f292df 0x18e434e49718e02))) (q (q (w 0x25d63a7869892e7 0x25cc37c49778cce 0x1fbe3f7801692e7 0x5a3f0c7e1002d) (w 0x1f7c00b47f38fe6 0x193c39786768fbf 0xf72076c0ed03a2 0xe2c263464f868a)) (q (w 0x127447f497989ba 0x25ee4b3830a91ff 0x984345c6370d15 0xc0c30e497d8d5a) (w 0x7840f1850f0a22 0x5a4008816692ff 0xcac3fa801682cf 0x143c288861a82d3)))) (q (q (q (w 0x1ba63a486e88feb 0x1992373c7510dcd 0xf0430d4665923e 0x167c31d87389303) (w 0x261631d868e9307 0x19b24c3c4dd0655 0x25ac3e446398c72 0x1d34339466d8f7e)) (q (w 0x22a24c4c1d10d2a 0x7924c5c87d0bd6 0xc723f5c8810fd6 0x144430e498d8d6a) (w 0x17ac41e498f8a1e 0x17ac3eb49919056 0x18d433d49938f8a 0xa7c487463583a2))) (q (q (w 0x1744306467b863a 0x142c28885c6921f 0x9844808700932b 0x26662188478932f) (w 0x21424cdc58d0b4d 0x21424cec8530bce 0x171a4cfc8430bde 0x13f42b849a18ba2)) (q (w 0x26964be830a9347 0x1c044d3c7510da9 0x26ae3a786f49353 0x18224d6c34507c5) (w 0x1b6433549af8ba2 0x16aa4d9c3d51363 0x151429649b58b1a 0x26e6033809e936f)))))) (q (q (q (q (q (w 0x22024ddc3e307ba 0x13024dec8bd0bd6 0xbd43d649bf8732 0xbd441d49c1906a) (w 0x23e40c549c38f66 0x26264c482d4938b 0x5a4e3c7db002d 0x14442e247e78fce)) (q (w 0x24bc0c549c98a16 0xc040c149cb84c2 0x16442d349cd89ca 0x11e24e7c32b1296) (w 0x7da4e8c49d0852 0x8442d641f78386 0x17b444449d3841a 0x5243d649d58be2))) (q (q (w 0x182a4ebc8350f9e 0x16b24ecc50d0a22 0x10524edc36f06ea 0xf8c1f2836f076e) (w 0x277e31b873293bb 0x278603585730a05 0x278e40884891045 0x279612382550ae5)) (q (w 0x279e19083250829 0xf8a3a8c7510e39 0x9b418649e98692 0x27b64be830c93d7) (w 0x16a24f7c9290b35 0x23ac38e49f18aee 0x84c13e471d8612 0xdee10d837a91d7)))) (q (q (q (w 0x19c44f9c74b0c4d 0x16aa4fac1d10012 0x8a413149f784ca 0x27ee354830a93f3) (w 0x27f612f86870615 0x189e31486270011 0xf8a314c36706a1 0x18a41f049ff806e)) (q (w 0x2544185462987ca 0x280e3a786889403 0x25441844a058d32 0x25464a882ea940f) (w 0x282641e82291045 0x1a7a505c4070655 0x142c280463b8c76 0x1ac2ba45018392))) (q (q (w 0xe5c1f2469f80d2 0x1940338574941b 0x28462c08570941f 0x1ab236ac91f0da9) (w 0x187a31bc7330c6e 0x160430d473385de 0x261e26c8986923f 0x27bc12f4a138982)) (q (w 0x285622a85e493df 0x187a50bc2a70c3d 0x1c8a50cc4cb0b9e 0x287634d8a1b8e6a) (w 0x287e31082ad0c35 0xbaa510c2290ac9 0x1c7a50ec565143a 0x113c21c4a238e9e))))) (q (q (q (q (w 0x289e20383e2944b 0x169a514c5770c41 0x24a412f4a2b8a86 0x1c7e501871e9253) (w 0x1882501c5770b4d 0x1d2c3704a2d88b2 0x1d2c36546e18d6a 0x28be1cb84c88d97)) (q (w 0x87a518c5dd0c3d 0x1dc2519c36d06d6 0x9bc51ac81f04da 0x28d646c8a34946f) (w 0x132251cc33b07c5 0xd141f24a3b885e 0xd401c847e947b 0x2906229832a947f))) (q (q (w 0x290e1df894908f2 0x11f2522c33907b9 0x85c2ab495992b2 0xcaa2abc5a70b56) (w 0x9341814a4788aa 0x292e1a3847e9493 0x293619584530989 0x2092527c3690655)) (q (w 0x11341954a518452 0xa0c0ec828094a7 0x1a643a786d68503 0x1a6629886108507) (w 0x1824306821b0aa9 0x24a6494859c94ab 0x5a347c9830d1d 0x27cc35a477b8ef6)))) (q (q (q (w 0x5a35ac31d0012 0x14c430541d383a6 0x27ce17786209307 0x1e9a52bc4550c35) (w 0x13fa52cc87b029e 0xda41a644ff8a16 0x29764bd84f294b7 0xf9252fc3ff09ed)) (q (w 0x1c2c39b4a6180d6 0x2996217847894c7 0x299e26e8391098d 0x171249bc8ff126d) (w 0xe5c1ee4a6988b2 0x154c24f860894d7 0x182410d860c94db 0x11fc1b4847894df))) (q (q (w 0x9542b4859494e3 0x187c30d85c50776 0x61c48384f294e7 0x13040a184cb14eb) (w 0x131253bc42f1476 0x61a53cc4c90772 0x1d3c3334a7b8202 0xdc41b3852c94fb)) (q (w 0x2a0627e85c494ff 0x1314260806b0745 0xaa412a81e49507 0x2a163068a6f0c36) (w 0xfc41e989a909e1 0xb41b68048950f 0x16b2545c2191513 0x29f437a4a8d8a82))))))) (q (q (q (q (q (q (w 0x56425c88ef0deb 0x107c20c86b494fb 0xe040a584b8883f 0x1c8c39a86f6951f) (w 0x2a4648384f68e47 0x2241f98a938312 0x2a5e0a48186952b 0x2a6630182b90a51)) (q (w 0x2a6e19584250741 0x2f405c80290091 0x2a761a2847e8053 0x2a7e1f180311375) (w 0x2a86035806307c1 0x12dc551c97109e5 0x2a9e2c3856e954b 0x298c3844aa9871a))) (q (q (w 0x298e21788128e13 0xf42555c5d70655 0x61a556c4f71352 0xfc42cc4aaf9522) (w 0x7c42a285289563 0x2ad62eb85c49567 0xfb427b4ab789fa 0x2aee1f8881e9573)) (q (w 0x1df255ec20d03ed 0x1afc18e4abf8336 0x2b0609d877c8d7f 0x1724561c2c108f1) (w 0x206a562c5d30936 0x43c3be4ac78bd2 0x2b1456388229593 0x1c041f384f4958b)))) (q (q (q (w 0x17c440d4acb87c2 0x2b3e2d08608959b 0x2042568cacd1021 0x2b145684ad38be2) (w 0x2b562f48822958b 0x11e2483c907030d 0xf7256bc477006e 0xcc1ee4ad987ce)) (q (w 0xbc1f24adb87c2 0x13c256eca4b068e 0x166256fc5990e12 0xfc446d8ae18daa) (w 0x2b1655b8ac495c7 0x2b9656b834f08ed 0x2b9e1ee8adb06a1 0x66c574c159155d))) (q (q (w 0x128c07d877d0f76 0x202423b847f0902 0x2bb61f8859c95d7 0x2b14577c5870655) (w 0x25c427a4ac59032 0x5640d084b715e3 0x2bce40487bb1016 0x2a9257ac2df0ef9)) (q (w 0x1eec40581590342 0x83c3084af79012 0x171a107c5490a52 0x7c42944af98566) (w 0xa3c2e34afb8a92 0x2a1430f4afd8baa 0x1744195844b089a 0x122c57a4a858b0e))))) (q (q (q (q (w 0x20645428ac495eb 0x1ae418e4a858fb6 0x2bfe40c8aee8d73 0x149c29480390699) (w 0x2c0e1a4852e9603 0x2b1457f8427127d 0x245c2974a85950a 0x14c42cc49178a4e)) (q (w 0x2bfe2a08608958b 0x1712582c03107c5 0x174430d4b078ba2 0x1941f083bf1613) (w 0x8c2585c38d0ae6 0x1f6c58585d1129e 0x1eea585c38d0ae6 0x6c44054abf957e))) (q (q (w 0x2c2e5428b0a961b 0xb1a575c34f15d5 0x15ca302c5c90c0a 0xc0a587c22106fa) (w 0x13941dc8b1193ca 0x16fc1478b090c3a 0x2bac51f81130c0a 0x2b9440783f1150a)) (q (w 0x20641958b071616 0xe445094605903e 0x206419586051026 0x5641764605902a) (w 0x2bae0d8875a947f 0x1722585c2110aa9 0x2b42589c5d5051e 0xb7c25546058c0a)))) (q (q (q (w 0x2c5e0ac84b8962b 0x11dc23f810f0959 0x1af635e831c9633 0x181640d860515a9) (w 0x27942d3854f03c9 0x18741dc83bf054a 0x2b542e88b090b92 0xcac40d8a850fb6)) (q (w 0x13d2302c6051032 0x2c761e98b1b9352 0xc7258fc1591011 0x68440546e18dc2) (w 0x2c8e252860c9643 0x12e237cc70b0df1 0x53c1be82e912e6 0x1e740f2880913ca))) (q (q (w 0x138c17782a514de 0x2c2430e84cb08a6 0xa142e988190fb6 0x18142e985c9150a) (w 0x204c26c8b088e17 0x18163028a850e16 0x1172385c1af1015 0x181456a4b2581ea)) (q (w 0x136430d46059036 0x15bc03683a095ab 0xb4c5644b278ae2 0x132c30d4ac99016) (w 0x2cae14282e69653 0x11da596c2470461 0x2adc3024b2f868a 0xcac1dc8620956f)))))) (q (q (q (q (q (w 0x1b45968819156e 0x18144d184fd0ade 0x169a302c7db150a 0x2240c447db8a82) (w 0x2244d98188956f 0x13fe0e484fe9367 0x179214ac1c70529 0x72428145e58a22)) (q (w 0x8c60e282308a07 0x1652119c1c50465 0x14342aa45958a1e 0x156628685588aab) (w 0xcda50ac5111429 0xc441c44337861e 0xe1e18883868713 0x14fa1c2c3110709))) (q (q (w 0x6fc145453f8a0e 0x15fe284857e8517 0x8b2211c3130845 0x6ec0f6422d837a) (w 0xcd6187833483db 0x27420e0c1c109f5 0x2044e644fb8212 0x27461778a18939b)) (q (w 0x2782348c1bf0d21 0xc4c20f49e18392 0x273e0f089ce883f 0x22318c6310011) (w 0x18ac00446338c66 0x18b631680088c57 0x742004c62f0011 0x19cc0e8462f8ce2)))) (q (q (q (w 0x19ce33a81d08ce3 0x74233ac67703a1 0x1adc18e41d18cf2 0xc7635d831c8cef) (w 0x17ca1b2c6c906c9 0x1d0c2f946798e82 0x1aee3a285f28d6f 0x19822f9c73d0be5)) (q (w 0x1d2432b46618e9e 0x192639a86488caf 0x1962326c6b30c99 0x1acc33146598d66) (w 0x1ace3a5870e8cc7 0x1912360c74b0d81 0x1d2c32846458e96 0x19f63a5867c8ca3))) (q (q (w 0x1b322f9c74b0be5 0x1d3431546c98e9a 0x19c63a686708c57 0x18b233bc74d0ced) (w 0x1cfc339462d8e7e 0x1ae639f86b88ce7 0x19d2004c72f0011 0x1cbc18e46758e5e)) (q (w 0x190637f8640863b 0x1b42362c6ff0d89 0x1bfc31846cd8dfe 0x1af637f86bc8c63) (w 0x1a0a321c6a70c85 0x1a9c35246838d4e 0x18ce35386328d4b 0x5a0e1c1c3002d))))) (q (q (q (q (w 0x72400b41d783ae 0x7160e280168393 0x5a0e3c1c7002d 0x1f8c00b41d583aa) (w 0x1b463dc80168d4f 0x5a37fc7f9002d 0x1ffc00b470f9006 0x1cd63cd80168e5f)) (q (w 0x5a39ec807002d 0x1d6400b473f8ff6 0x3e00781e4802f 0x792009c01303c9) (w 0xc540e04015802a 0x142c28141c18a0a 0x140e03489e083cb 0x271a3a0c19f1529))) (q (q (w 0x71a3a1c3e100ca 0xc223a2c013001e 0x53c3ce474985ea 0x1d361e285aa8e97) (w 0x1a4a3a7c6370b39 0x2b9a3acc28b0c62 0x16342ab479b8716 0x1f8e2268a688f73)) (q (w 0x1fe62e3844f0b99 0xf5c3fdc9b10311 0x200e0c487ba8fff 0xf74403c0670749) (w 0x9542ca49e187c6 0x2bfa534c61f1433 0x109c5974a958ba6 0x2cc64ef859c965b)))) (q (q (q (w 0x1732599c0e3086d 0x18cc3894b3589f2 0x1d3c1854b378382 0x2ce631986e48e9f) (w 0x3c4e34b3b8846 0x172259ec013002a 0xf4a59fc285082e 0x105c59a47fb8ff6)) (q (w 0x288c2b04b35850a 0x1514126827c9683 0x16342d385ab0c42 0x44408989c69687) (w 0x2d1e1a589c6968b 0xf425a4c34b08fd 0x1ac41844b4b865a 0x2d065a086d6969b))) (q (q (w 0xf8a5a7c6f5096d 0x2d46033800b06a2 0x1b562cc86d507a1 0x2b025a9c1870f75) (w 0x202c1648ac905a6 0x2d5607d847c9583 0x2d5e30d85770b31 0x2c9a5acc6bd0e31)) (q (w 0x19c4e34b5b8b02 0x2b5c06c89c696bb 0x1ac4e34b5f88f2 0x2b5c26084c501b2) (w 0x2d8e2128b6188f2 0x12fc5508adb138d 0x16241548b3c897f 0x29bc306861b0c3e)))))))) (q (q (q (q (q (q (q (w 0x186a5b2c8190bba 0x2d9e2ee8a6994d2 0xdf45b4c143098d 0x2db62ee861a96d7) (w 0x11e25b7c37d0981 0x18dc2cf4b71882e 0xab43104b73861a 0x2dde15685e496eb)) (q (w 0x6140c080d301ed 0x2dee019847e96f3 0x2dde30d8b770c41 0x2ca430f8a851431) (w 0x206419585d70996 0x108c0118b389433 0x12e41e9822b019a 0x159c1e88809096a))) (q (q (w 0x171440e84f90702 0x24fc2f584270c0a 0x1c044d386f30ea2 0x10fc2eb8a1909e2) (w 0x1f6440688190656 0x207c1f888211046 0x43c55f8aac9673 0xfc423b8479065a)) (q (w 0x240c4b884ba96fb 0x202440587bb02b2 0xfc45be841716ff 0x2df64098381103e) (w 0x1b9419b83190845 0x13c06686330d8e 0x236c25a84b90046 0x245c1ca8b469703)))) (q (q (q (w 0x181427e84330ade 0x24fc5be881d150a 0x20844118819158e 0x2d1e40788131672) (w 0x12d4196841708ed 0x1bcc5c1c8db16fb 0x15ba5c3c9a7170b 0x2bac1854b898772)) (q (w 0x16a42d38265081a 0x2e2e177880b15d7 0x16f418082310ae1 0x134459486210f3a) (w 0x8ec2bf4b8d8996 0x2e462b38b8f8ac2 0x132c2c68b8b0c41 0x1d6c4b289129717))) (q (q (w 0x169c575840d0d5e 0x2bae40c8b3c9227 0x15142d383e71225 0xbbc180880b15d6) (w 0x163459486210bb2 0x244e268879d0996 0x1c9c0d782d31699 0x3d42b0880b0efa)) (q (w 0x11742bb82ef09f2 0x109c594861f0b8a 0x1e74489832b0bae 0x2cf640c84cb09a2) (w 0x202c5c9c1ab14b9 0xbbc2d5879d04ca 0x186c30e83bf09ca 0x2df41e84b958b1a))))) (q (q (q (q (w 0x13c438089a70de6 0x15141268aea96fb 0x2df41f385a70b56 0x297417a880896fb) (w 0x1e74132880b0356 0x18841df84e50b56 0x16345ca85d916fa 0x2df430e4b978702)) (q (w 0x1b8637084229733 0x13c406683ed07d2 0x1be44b284b50972 0x2e642bb85610e4a) (w 0x17142e484f9051e 0xcac21f85d7084e 0x17a440d8b3d172e 0x203440b88190702))) (q (q (w 0x15ba5cbc45f1042 0x2ca45c685bd072a 0x155c1df891e971b 0x2df25ccc4fd0b7a) (w 0x155c48f86210bb2 0x15bc1be83b70772 0x109c1958b8d1732 0x2e5c40e8a850c0a)) (q (w 0x2df641088231032 0x24fa5cbc3810969 0x204c4078b4716fa 0x2df60118336968f) (w 0x2e661f883d311b6 0x2d1c5cdc5e71045 0xc244054b47902a 0x8c31986c6973b)))) (q (q (q (w 0x2e64210804f173f 0x12d425c88db07a6 0x13941954ba187e2 0x2e963108ba389c6) (w 0xbbc56082af0c39 0x2bac405830b061a 0x1d6c132827b04f2 0x13d41f383f30b56)) (q (w 0x2e9e58f87ba9583 0x105c25a4ba98972 0x1cc419686f308f6 0x17dc2cc86d5021e) (w 0x15dc542881d0702 0x11ee1f884970efa 0x105c2b7837d0969 0x2ea236ac60509fa))) (q (q (w 0x2ea636a881d0702 0x13d45d5cb210f75 0x2ea44d58703175b 0xfc423d85e91036) (w 0x2c7c25c4baf9026 0x1eec2b087250df2 0x175c21385c509f2 0x163440e832b0702)) (q (w 0x2ec640c8577150a 0x1ac43818bab1581 0x206c5d486fb1356 0x2ebc40f8bb10bd2) (w 0x208c4f18813101e 0x2e62560cb9b1042 0xe042f485f715c2 0x124c2bb8a85103a)))))) (q (q (q (q (q (w 0x2e343024ae18912 0x2ebe4108a19171b 0x2e6418486b10db9 0x20741c085e90bf6) (w 0x1884177880b175e 0x2084244881f15c2 0x1b0c27484eb0996 0x203440b84cf0cee)) (q (w 0x2c92570c493091e 0x2e32592c5d7084e 0x87409f4b8d8b1a 0xc241648b8b1592) (w 0x2ca42ec8aeb05de 0x1634310880b0602 0x2e2e268879d0996 0xf4c1e885e916f9))) (q (q (w 0xe045c586a9134e 0x2c941958b8d103a 0x19dc3ce86c315c2 0x133c27584e909a2) (w 0x2e6c4108ac10996 0x122424784970efa 0x20645a389e30926 0x208c40a880d102e)) (q (w 0x18ca275c813101e 0x15401186c7019a 0x236c25a84b90d8f 0xe042b28a871732) (w 0x2a1456f881d0a72 0xfc43ec880d0aee 0xcb420b847e9583 0x20741c088db096a)))) (q (q (q (w 0x12b40878ac10daa 0x17ac59c881b064a 0x1bcc4d385e9127e 0x179c41087010ea2) (w 0x205424083f109e2 0x2d0259cc823103e 0x1b0c3888b990382 0x245a5a0c6770d7a)) (q (w 0xcb43a8856109f2 0x14e42cc8ae30e62 0xe042f4881b1682 0x20642bb8a85103a) (w 0xfc4411880d102e 0x2d1e410845f103e 0x207419683811559 0x1eec302847f1642))) (q (q (w 0x7c416d82c70b82 0xc045638aeb021e 0x2d1c59486210bb2 0x286419284ad0952) (w 0x13443ce8b9b1042 0x2ce426584cf099a 0x208c40a881f07e2 0x295a50cc481101e)) (q (w 0x1c2c2794a5788a6 0x158439289651673 0x171447f84f90efa 0xe042eb844b127e) (w 0x2a142c6881d0656 0x2d1e24088190aee 0x12045c5c41715ed 0xf44196847e971b))))) (q (q (q (q (w 0x2e662788701134e 0x9ec5d7c27915d5 0xf9c1f985ab0eb6 0x181440e83811732) (w 0x2e5408785d9171a 0x2d1c52b832b0902 0x295c25684a91032 0x20545cd8821168e)) (q (w 0x204c2758a19101e 0x2d1e52b8b768953 0x6bc169871d0ac1 0x23fc2e2877d09f2) (w 0x202c49f871d9032 0x175c225861f05de 0x163440e832b0702 0x208c40c8577150a))) (q (q (w 0x2e664108813101e 0x295c1958913158d 0x132c5cd88211732 0x13ac2408a190952) (w 0x204c41188151032 0xf443618b7c8953 0x124c274867707a6 0x28660d7830889d7)) (q (w 0x11f423b80dd0875 0x149a5d8c33f1733 0x2ed619f8bb38a86 0x12da5d8c3211761) (w 0xcfc2934bb7882e 0x2eee087847c9773 0x17a440d8bbd867e 0x125c3be848108f6)))) (q (q (q (w 0x2ea40c78af088f7 0x208425783cd0952 0xcfc23e4af19736 0x206c0878af1177f) (w 0x278c240847b0bd2 0x125c3be8b9b1042 0x11ee40f83f11046 0x2ed25e0c31f164d)) (q (w 0xd9c2d34bc389fa 0xdc42d44bc586d6 0x2f0c5424bc78b56 0xcac21384789793) (w 0x2efc08788190b1a 0x2f2e087881b1042 0x2f361a581f50a5d 0x18141ca8433138e))) (q (q (w 0x13f45e1856f164e 0x994186880a979f 0x1bec2d586b117a3 0x2bc45d483e709de) (w 0x2f2c40d85fb1042 0x125c3be847b0bd2 0x2e6c24089e31046 0xf4c5be83d089df)) (q (w 0x13bc5e2847c95e3 0x12042f4810f1796 0x125c3be8b9b13c6 0x2bc223dc47b1046) (w 0x12d425c88db0d8e 0x20741c08565150e 0xd4c19f853111fa 0x20342bb8ac115be))))))) (q (q (q (q (q (q (w 0x13be40d83f10fb2 0x12bc27e8bc10da9 0xe045c08a868d8f 0x1d4427786c7103a) (w 0x1c0440d89a70de6 0x13c42f4893f0bd6 0xf343ec880d07e2 0x11ec5cd88211046)) (q (w 0x1b1e2c6832a89df 0x2f3a36ac819087e 0x33459b4ac19792 0x12d42b0804f0046) (w 0x1d441e883d30972 0x13c438089a70de6 0x1b543704b378702 0x205c25c84b5019a))) (q (q (w 0x63c25446d5901a 0x26ac38184f316fb 0x13ca36ac4af0daa 0x1c944b28b819756) (w 0x1b545da84f90ac2 0x15dc59b83ed07d2 0x17ac23d87d9101a 0x206c560881d0702)) (q (w 0x207c49f88230bd2 0x12bc5cd882109de 0xc6457846d5879a 0x18ac37186c30846) (w 0x13c01180cd0012 0xf441e984b9096a 0x13c438089a70de6 0xb1c2918b188633)))) (q (q (q (w 0x2bac1648ac9051e 0x14c42a282790bfe 0x1b8e41185a70b56 0x110c5c087050e8e) (w 0x33420b86e1087e 0x203440b84b9096a 0x2084560881d0702 0x1bcc51583cd095e)) (q (w 0x1d6c5d584f30e02 0xf9c1f683e907e6 0x20741c086d50632 0x24fc2f5881b1582) (w 0x11ec277881f0bd2 0x208c1e687d9101a 0x110e5cd8821095e 0x2b8223dc4fd0add))) (q (q (w 0x13be40d8481177e 0x13ac36b8a231721 0x165c560881d0702 0x206c0e0810f09de) (w 0x1df439487110bd2 0x122424b86b90d7a 0x203440b89e30926 0x20842578823079a)) (q (w 0x110c26684cf1736 0x13be21385c489d7 0x2ed459e832b08aa 0x20741c0856109f2) (w 0x244c40c85771792 0x1c460f8852c8dab 0x175c2774ae1867e 0x6cc023813e89df))))) (q (q (q (q (w 0x2b24169877d0942 0x202c18682c91016 0x2b262a185ad04ca 0x187c40582ef0e39) (w 0x2cf419585d7084e 0xfcc276875b1592 0x1e74265881907ce 0x20741c0891309a2)) (q (w 0x15dc1e684af1582 0x206c36a87270d62 0x110c275893f0bd2 0x13b64118b9b1042) (w 0x12a43be84a11775 0xf440c7870b065a 0x1b6c4b284ed09ee 0x110c27586d50e4a))) (q (q (w 0x206c560881d0702 0x2084411893f0bd2 0x13b61e684af1736 0x2b8236ac33f0a59) (w 0x175c575832b0a8a 0x1884594830105fe 0x132c40c891309da 0x208422184d10f3a)) (q (w 0x206c49f84eb1736 0x2b12276c8230bd2 0x20744d388fd0e62 0x206c4108b4115e2) (w 0x205c33b86c307e2 0x17642e3471d901a 0x152c5758ac1851e 0x207427e88fd0b12)))) (q (q (q (w 0xd4c19f871d0702 0x1c762bb881b1042 0x1cdc4b28b7d09ed 0xe045a085390b32) (w 0x15dc38e8a85103a 0x12bc1e6880d102e 0x13342678b9b1042 0x24fc2f484eb0886)) (q (w 0x207c1f888230bd6 0x152c296471d89da 0xc0417f8aeb03e2 0x152e310881b067e) (w 0x236416981b30ef9 0x1c34358830b0612 0x63c17784f71016 0x12bc41184a90c42))) (q (q (w 0x152c268879d0996 0x13b440f83f10e3a 0x1e7427585e9127e 0xf3422184cb09a2) (w 0x6ac40544439046 0xcac21586048953 0xbfc57544eb9032 0x1ae437e84d689db)) (q (w 0x10bc5e1860489af 0x160c1c8856e8a97 0x10c40b189c68dfb 0x2d238ec4c1098e) (w 0x44c5a44ac5877a 0x4cc09a80b49593 0x2a0c25682c7077a 0xda4292875b1236)))))) (q (q (q (q (q (w 0x11fc3a0845509fa 0x1eec05285c90b9a 0x2b244e380df0222 0x13140a1806b16be) (w 0x206c410842f0982 0xf3440c85e90bce 0x204c49f84cb1046 0x10bc5b041338886)) (q (w 0x2b842f3882095c3 0x132c49f81330902 0x4ce22188131046 0x169a59bc6350e35) (w 0xcfc23b4b3d8c26 0xc244b384f29683 0x2d865a6870c9693 0xc7c192858d0dc5))) (q (q (w 0x29c4162852c8dc7 0x1b8a5bec33f0a86 0x2e541db8b430b9e 0x2df44c38a830982) (w 0x68427987050e8e 0x20642a5880b0f76 0xdd423b454b885e 0x1b8e302833f11fa)) (q (w 0xc941be8b4b1631 0xf3454184c1063e 0x66c54b88088e0b 0x23fc07d877d0f76) (w 0xcfc3ce847708fe 0x1c144c384dd09c2 0x1c0433789a70dc6 0x207c1f884f10e1a)))) (q (q (q (w 0x206c410842f0a96 0x206449f85e90bce 0x110c4098823079a 0x91c11841338266) (w 0x20840878a648a97 0x278c24b877d0bce 0x110c40981330902 0x11410f41339046)) (q (w 0x14bc1b585288887 0x2e4617a8b928e0b 0x249e2c08927123d 0x13f423d83b9164d) (w 0x2ea61a5847c9727 0x11da5e0c34108f9 0x25bc0c34bc9978a 0xdbc1ba89549797))) (q (q (w 0x2f262c08bc9179f 0x2f4e0868109138d 0x10e25eac0ef01c9 0x10da5ebc4c701c2) (w 0x2e625ecc3a10022 0x2dc25edc32106ce 0xe8c2634b7181f6 0x2a0c21c801101c2)) (q (w 0x2dc65b884b697bb 0x27d25a7cb4f030d 0x9d407e80ff011e 0x61c0c4823d05f2) (w 0x1ac43378309061a 0x4ce099881485f3 0xc224f8c26513e1 0x136c1954bdf8592))))) (q (q (q (q (w 0x17b440d44db89be 0x2d665ac853e97c3 0x13da5f1c58d0c35 0x127c23e4be58902) (w 0xb241864be7867e 0x14a415c861097d3 0x84c5d7841297d7 0x169a5d7c5a90b4e)) (q (w 0x15ba5f6c583081a 0x15341954bef8b06 0x127c24d832a97e3 0x2fd62a3852697e7) (w 0x2ea25dcc5471771 0x1a44e34bf78226 0x130426385750862 0x20645dc832b0722))) (q (q (w 0xcfc218847697f3 0xe441ce832b138e 0xda45804bfb9032 0x1ac45f44bfd8a4e) (w 0x129c252832a97d3 0x30060808aae97ff 0x237e22983bf11bd 0x934601c21315d5)) (q (w 0x18842d485df0c22 0x30162c0891f0a82 0x14b25ebcbd70981 0x2ea41a58547006a) (w 0x20641c88bfb0656 0x16244f2862097f7 0x302615d847c980f 0xcac2a3833f0c22)))) (q (q (q (w 0x10c40b285030b0e 0x13042638bf90e3a 0x17bc4088bfb17ee 0x4cc410881916ca) (w 0x15bc281823097f3 0x299c2c38c070ae6 0x17bc4088bf30722 0x4cc410881917f2)) (q (w 0x2fe6409882117c2 0x2f461648bd1178d 0x17bc408833f1811 0x20644c385470c22) (w 0x17bc4084bfb8266 0x3036099849f1817 0x261c6068bfb17c1 0x204c410881917f2))) (q (q (w 0x2ac08c818a97f3 0x2fee0b084c48233 0x1c741c989c70862 0x11bc5b78aac8e3b) (w 0x302a5b7c481065a 0x4cc0cd877d0946 0x303e2a08bea981b 0x304623e82bd0a55)) (q (w 0x1304262839316bd 0x304e14489f496bf 0x62417482990126 0x1ac4337863b0612) (w 0x16ec1438c12982b 0x236c1ea855d0126 0x2ca049c57b07e2 0x11f408781b50092))))))))) (q (q (q (q (q (q (q (q (w 0x1b7439d8093065a 0x202413a8149182a 0x2bac129880b11b2 0x18842e785df05de) (w 0x15dc2bd82650c36 0x203440b85990b3e 0x20541f881330fb2 0xa1416340938f3a)) (q (w 0xc2417482c90abb 0x11f4291880b05ea 0x19bc31d8a9701f6 0x50c39c88090d62) (w 0xe4c26380630126 0x105c21889c7009a 0xcac38e879d16be 0x206429885470a92))) (q (q (w 0x20545908bf716c6 0x303c40f8beb0266 0x17bc2f688111036 0x79440e87bb1042) (w 0x24e409813317f2 0x13042c6891b0b4d 0x2ff42378bf30936 0x13da2ddc5410a4e)) (q (w 0x173e1f88481181a 0x1cee298860116ad 0x2d5e2ef82d90c15 0xc2c13a822b1829) (w 0x202c404814905d6 0x8d42c9862105de 0x1c743ce8b5715d6 0x1cec29581f503e2)))) (q (q (q (w 0x128c3be819b16de 0x277c2f7881117e6 0x1c3438386b10c76 0x16ec40f83f10b9e) (w 0x1f6440688171032 0x1a02115c133079a 0x8ac5f045bb8c62 0x205440988210126)) (q (w 0x2fe440e81e50f76 0x8ae60886108127 0x2fcc2a385cf867e 0x17bc2f688111036) (w 0x794049898709ba 0x2084099881917f2 0xe4455340939026 0x2a9e5b881868e3b))) (q (q (w 0x17845afc2d90c19 0x19bc3798aa696df 0x2a9e27a870d0e02 0x16245b8c3010c41) (w 0x30362f7882097f3 0x6c427a896717a1 0x2ebc207875b1016 0x18442ef83e7077e)) (q (w 0x150457f85a70996 0x20541e68581180a 0x29bc2764c058266 0xb7430844ed8c3e) (w 0x2bac609c5491823 0x1e745fc84ed0bbe 0x2a9a276c4cb09a2 0x1eec4048b2102b2))))) (q (q (q (q (w 0x2c8616e8aea954f 0x2c7c27282f90f39 0x203440b88190656 0xc2417786210fb2) (w 0x13b455342f98d62 0x2044602881f07e2 0x4cc40a8093181a 0x16a4109861089db)) (q (w 0x4fa553c5810a9e 0x177c5754c05808a 0x20842768be0981b 0xbfc1808aea89db) (w 0x1eec0ac822c982b 0x60c03c8594845b 0x11442148325138e 0x50c23b8b9917ee))) (q (q (w 0x1d442b085b30976 0x166419687310de6 0xe04257857715c6 0x206c2f78811103a) (w 0x207c1f888210bda 0x13443ce8c150c42 0x15242a085310996 0x1e641085ed1036)) (q (w 0xd544d386f31741 0x2b8c2cc8adf0e62 0x2eb2214c3f10702 0x2e62571c6d90e0e) (w 0x2bc43618677087e 0x26ac38184f106aa 0x2b8c46d832d1706 0xfc403c84290af2)))) (q (q (q (w 0x204440d8541103e 0x205c29885ef0bda 0x208425787d9101a 0x24c276881d0702) (w 0x2d2a03cc133102a 0xd562d3852707ce 0x2ec419585930c41 0x177c6098c1515d6)) (q (w 0x1824408881b0bba 0x13443ce85ef0bda 0x12bc41088190996 0x1e409988150126) (w 0xd541f38ae28853 0x304c57585930b4e 0x18242ee832b0bbe 0x2e1438043559032))) (q (q (w 0x207c1f884f515c6 0x1df440581af06aa 0x17bc4088bb105be 0x79441084af0c22) (w 0x24c276881d0702 0x10a403c8133102a 0x2d4a03cc82117c2 0xa446c435581f6)) (q (w 0x6d4405827f14ba 0xf1c38582ef13ca 0x187446f83b909ca 0x20642c38b290c36) (w 0x207c3be88150902 0x159c342822c8853 0x13c21085b30c62 0xf4425c84b50046)))))) (q (q (q (q (q (w 0x1c044d386f30ea2 0x2a1c56f84f10af6 0x8e1f887d9101a 0x13443ce8c150c3d) (w 0x2074011822d8996 0x15042a4881f0852 0x120404985310c02 0x127c40c8bf3102a)) (q (w 0x20842f788110946 0x12ea011c0790266 0x3ec379847f082e 0x2ab45578701065a) (w 0x2fb440f83f109ee 0x1eec58f87410eb6 0x2fcc24080930e16 0x2044251877d1032))) (q (q (w 0x1e409988210bde 0xcb43858aac8843 0x128c240877d0a4e 0x207a276c5ef1022) (w 0x13b41f383f11336 0x2054011842103ca 0x20842f7881117e6 0x8e40c813300f2)) (q (w 0x132c2688bf90f39 0x15042a484288843 0xbcc31744298c02 0x189c17582cf0596) (w 0x3f407f863b05f2 0xfc427b8aaf0e1a 0x1d6c2148bed103e 0x202c3dd8b1f0e82)))) (q (q (q (w 0x203440b88090e16 0x126c24f84810fb2 0x8841c184a30efa 0x20445f985870ae6) (w 0x4cc03c88210bde 0xe0440e837d1032 0x2f8440a80930046 0x11bc30240239042)) (q (w 0x23f427e836917fa 0x24e1b5847680f3 0x2bcc20b82f98c0a 0x2d7a214c3f10707) (w 0x9e43ad44ed8baa 0xe0c1f383f30b56 0x10a440f854f15d6 0x10bc17c438389da))) (q (q (w 0x10a621a85cc85f3 0x18145428b291719 0x1d2c552468586ea 0x105c0d784e51012) (w 0x1df44058b091652 0x127c25185870c0a 0x206c2f8881117e6 0x2064240868500f2)) (q (w 0xe0a03cc5d1079a 0x13b457585890842 0x205403c8a6f0c12 0x2e4c58443838ba2) (w 0x2042342c547150a 0x1a1440d85f10706 0xf3425780790c12 0x2c2203cc5d1102a))))) (q (q (q (q (w 0x20645428383930e 0x127c47e8ad08d0b 0x2b42361c36906ea 0x1b0c30482f90a8e) (w 0x174403c88130d0a 0x2aea03cc1330046 0x203440d83190a82 0x2fa430546c38fb2)) (q (w 0x2bac27985d50e1a 0x99413c827b035e 0x207c3ad85ad1016 0xc641f383f107e6) (w 0x8c2d887d9101a 0x9e42d743198266 0x1b0c2a4822c8e07 0xfc45bf46c39036))) (q (q (w 0x2e34594858d103e 0x144c27f85c5082e 0x1d2e240881d0702 0xc243ecc96709ed) (w 0xbbc1f8880b035e 0x132c489861f103e 0x1b0c30583190592 0x128c3be874b1036)) (q (w 0x16c440c845f17e6 0x1744240881d0702 0x12d218cc0230266 0x269c37988db08ce) (w 0x119e1f884f10e02 0x15042a4881f045a 0x2eba361c5f11036 0x2e542c786b117a2)))) (q (q (q (w 0x119c279881f0e1a 0xb745ab8aeb079a 0xb7c3be880b035e 0xe0424086c30c16) (w 0x4cc01185d1103a 0x205403c83191022 0x1d2e12a861e88cf 0x2bac23384cb1652)) (q (w 0x1b0c3058b5705ba 0x12042e883191022 0xe0440a81330046 0x13d218cc079103a) (w 0x27c42b044678e12 0xbbc2bb861c93e3 0x1ac44ef83090b32 0x6bc27a870d0e0e))) (q (q (w 0xb2416f877d1016 0x3054254879c9577 0x18341f88aba95a3 0x8c2e886090a62) (w 0xbbc5a64abb8266 0x202c30e86fb0e16 0xb7c2c684b50efa 0x13bc2e2832b082e)) (q (w 0x207c2a0854d09fe 0x20741c088191576 0x174430682c90c12 0x1b0a55dc1330046) (w 0x8b455d881115ea 0x1744304860d14de 0x4cc01183810632 0x1e603c881d102a))))))) (q (q (q (q (q (q (w 0xc661e283bb0981 0x2fcc18c84dd1611 0x4cc40c86c3885e 0x15dc56f481d8046) (w 0x261c40f8b0907e2 0x206429883750a82 0x6d405e4abb8902 0x163c12b8377146a)) (q (w 0x18744c384e111be 0xc2413282ef0c3e 0x13cc38686b1061a 0x1df44058aeb035e) (w 0x182c16482df05ba 0x206c2e88abb16ae 0x206440e88110be2 0x1e440988150266))) (q (q (w 0x1c921bbc4810046 0xc645f9481d92ca 0x259427b4abb885e 0x1cec3ce87370952) (w 0x152440f8c1507e2 0x182a254c4810a82 0x206c2548b571642 0x95455d88110be2)) (q (w 0x132c2e88b090c3e 0x2054099881906ee 0xdde01180791026 0x261a254c3bf0655) (w 0x2064570842f0126 0x261c3a58b088127 0x206c276854715d6 0x29bc04988110be2)))) (q (q (q (w 0x204c1bb85d10c12 0x4cc011881900f2 0x1e61f38a028047 0x24e57582e1157d) (w 0x300a099c07b0165 0xdde2d385ad0b0a 0x2c2239dc58f0c39 0x261c501c32b0b1a)) (q (w 0x2ccc2e34abb8856 0x13f45dc4abf8b8a 0x2b8e27e8bea95bf 0x2b9a579c3450a4d) (w 0x245258fc3dd06d2 0xeec30d4b218896 0x17b440d864f0772 0x2ca446f89809653))) (q (q (w 0x2fcc4108023101e 0x301a4c0c6011032 0x7c43278aeb11be 0x2d5c0f2852d071a) (w 0x17b440d8af3068a 0x2cce40c8bf31042 0x302c011880f1302 0x21440149819042)) (q (w 0x2d2e1c58bd69007 0x279a5a6c38d0655 0xe6c1ee83e50136 0x2bfc15e852f03ca) (w 0x11f42278b450c1a 0x206c59783451732 0x20842f785ed1022 0x2d4e125823093cf))))) (q (q (q (q (w 0x24661a3891908f9 0x2e0e19085dd14a9 0xcaa5c2c09b07c9 0x11345b24b8d889e) (w 0x27404d89c696cb 0x263436583869743 0x153c2a081f6870f 0x2eb62ee832a8d97)) (q (w 0x279a59cc48b1671 0x2604011880f095e 0x21448484f4975f 0xf741f2870b07ce) (w 0x43c1cc877d0f76 0x10c423e89c701f6 0x206c597834517ee 0x203c2f785ed1022))) (q (q (w 0x113c48a4bd18046 0x2d9c1954be988b2 0x2d2e1928b4a96cf 0x2db64c38b6d0655) (w 0x20545d78bd11025 0xf8a4c0c9811042 0xd14327891916ba 0x3c607882b096bb)) (q (w 0x200a5d7c18b0f75 0x136c2634bd18286 0x2d7406e847c97db 0x2eba5aecb2f068a) (w 0x2e625d7c08501f6 0xf82601c3210672 0xe6c2ba8c1780ca 0x20844c08b9a9833)))) (q (q (q (w 0x2c862298b209303 0xcac5f48987123d 0x1df25cdc403080e 0x120424b847d17a6) (w 0x2fa61c68bee97a7 0x2fbe60c8919138d 0x30661cb8bd1098d 0x131c25fc0e1097d)) (q (w 0x2a7260dc397122a 0xcac4e384250222 0xdd41c583990062 0x20645ae864f07c6) (w 0xc842734c1d868a 0x9cc13a8634983f 0x308e14c86909843 0x1812612c37d07c1))) (q (q (w 0x10b41954c278672 0x2d74251877c9853 0xe3423d4c2b8e16 0x2b7c2778a850656) (w 0x204a56fc4fd1032 0xafc57b87050d0a 0x2a0420b84fd0b8e 0x29c430242bf8ba2)) (q (w 0x2bdc0ac841706aa 0x1a163dd88091756 0x206436182f90c11 0x1a1440942f98ba2) (w 0xafc40d8ad305f2 0xafe5c0870d0cde 0x2a7424d8baf1239 0xbe61a28819165e)))))) (q (q (q (q (q (w 0x1c043798ba7096d 0x19bc17c841714c6 0x2cb419542f98e1a 0x1df420284090946) (w 0x2c343858c2b0eb6 0x205417c86859032 0x10bc57b881285f3 0xbe427f85c5082e)) (q (w 0xafc2e88023101e 0x298e40a89811046 0x18745d082570169 0x24c56883790866) (w 0x18245378a550b8a 0x1d6c25184ff0c1a 0xf9c1ff877d1856 0x13cc278818f0e16))) (q (q (w 0x8c407881914c6 0x208c15f85d1103e 0x23ba049c8151302 0x1eec4048af708d2) (w 0x261c53984c0857f 0x1724159860b0a8e 0xae43054a638ba2 0x29ce2a3833b0a5a)) (q (w 0x25e4568c3c1097d 0x29cc4c3832b1612 0xafc4098a630856 0x1c3433785d11032) (w 0x2b345d58023101e 0x2b361dc8a40857f 0x24c40882bf1701 0x24e4c088151046)))) (q (q (q (w 0xe643dd870b14ed 0x203c0878b450efa 0x2fba15fc0fb0046 0x245c219837106ea) (w 0x206427e86e311fa 0x23bc40446e3868a 0x43c3be87bb0e16 0x202640a8a9d01f6)) (q (w 0x2054386866f1716 0x20545c08023101e 0x10bc15f8a9c94ef 0x260440a8a771026) (w 0xf7253bc023101e 0x13ac19d88fd06e2 0x13ae27e83970e3a 0x24c2fa8a77127d))) (q (q (w 0x2bde1c588fe94ef 0x24e0498a77158d 0x2d741f3868509e9 0x29de1cd83e08d0b) (w 0x2b1e219811108f1 0x11da5a2c5d30b89 0x10141954b81984e 0xdac60488109717)) (q (w 0x206440d8a550be2 0x2c225f7c6090c1a 0x2a045428abf089a 0x151c27e8adf09d6) (w 0x8c4078bef0ba2 0x12044c085d10c12 0x1a125f7c8230126 0x2054011880f05f2))))) (q (q (q (q (w 0x260441180930902 0x171c15b847c85f3 0xbe452a84ff06d6 0x205440c8af51022) (w 0x26042e886090c1a 0x2fbc41180930902 0x1a161a28bba85f3 0x23d257ac5e91036)) (q (w 0x2bd43be48f5871a 0x17d44f1c49713c6 0x203c049848105f2 0x169a049c8150046) (w 0x100c2a0864f0776 0x2bd61c683dc85f3 0x1d0a505c4031415 0xcac2b984031232))) (q (q (w 0x10cc2138819150a 0x101c52247439702 0x2b8e2a08ae2948b 0x2fbe18f838d15cd) (w 0x182430885d506ed 0x15341cd874286ef 0x10cc48c8377138e 0x2e042138a0b1702)) (q (w 0x297440543779032 0x16ac30e826505de 0x1df4201858d0e16 0x120440c84a317e6) (w 0x2f3c52b832a8e87 0x23dc3864b818b02 0x1c2c59c880b1813 0x182c132877d0592)))) (q (q (q (w 0x1c2e2a689db094e 0x182c59cc2130b59 0x13fc5758541184f 0x17242e2858f054a) (w 0x114c2258a570c3e 0x20645ca8b810656 0x2e72615c5d10902 0xbbc358860b0592)) (q (w 0x187c3868b0d0b42 0x237c278875b1612 0x1c2c61583e70816 0x206424087431022) (w 0x1c2e011880f0ba2 0x203c1bb84ff15f1 0x174457f860d0046 0x247c22686048e87))) (q (q (w 0xe9455d85c4961b 0xcac5a88b0d09fe 0x174440c8b9515ce 0x2c3427f87e295cf) (w 0x100c567832b1612 0x18242a68aff1032 0x1d0c5734b0d8ba2 0x1744304854d15fe)) (q (w 0x8c407870b161a 0x16ac126861c8e87 0xa8c2c68aeb15cf 0x13fc27785c70656) (w 0x29bc306881906ee 0x1744304854d15fe 0x163c5734377961a 0x122c3be82e115d6)))))))) (q (q (q (q (q (q (q (w 0x2c343a183771022 0x1744385860d14de 0x24c4c088151046 0xf8a1bbc023101e) (w 0x1c2e1a2864f100e 0x206419584270c09 0x2d742138a0a8c0b 0x27823a1c819165e)) (q (w 0x200a3bec31f0672 0x10bc4098803974e 0x1c343378baf08fe 0xf740338bd309e6) (w 0x201e011880f07c6 0x2b9e27f84ef0655 0xd142ab8a850b1a 0x8c4078819100e))) (q (q (w 0xb0454e48078bea 0x109c27785c909fe 0x100c19586050bae 0x8c4078819100e) (w 0x11fa302c5f5127e 0xf8c5d084330212 0x18165d58604900f 0x29c45c0842f13c1)) (q (w 0x1c343378baf08fa 0xf740338bd309e6 0xc7c40c833907c6 0x8c4078605080e) (w 0x176414885c88c0b 0x274c0188aeb138e 0x150c2d3852d0b1e 0x17d4302893e8523)))) (q (q (q (w 0x205404983771756 0xee452940939302 0x18165d6860c86ef 0x171455f844b16c9) (w 0x17c42e8881b09fa 0x13da4c0c811127e 0x15045794b0d8e12 0x11fc1ed84c296a3)) (q (w 0x2c0e0fa8b0287b7 0x151c19e81f50a59 0x10ac21a832b138e 0x131c26283990716) (w 0x10d45fd4b659032 0x7d41a4852c972b 0x150c582852c973b 0x271c1958349080e))) (q (q (w 0x13141cc838b0856 0x2ca25d3c819098e 0x152460a86250782 0x279c5998bf30c02) (w 0x179c2f688231036 0x10ea4f3c8211032 0x3745974b298896 0x1882599c34508fa)) (q (w 0x36454e4baf8776 0xe6c1184bd381c2 0x10842b7857117f7 0xaf43064c158b02) (w 0x203c4f388109857 0x13443ce84cb0046 0x1e7640a80931026 0x279e2938375122d))))) (q (q (q (q (w 0x30b6192858d16ed 0x30be2a482e30c21 0x10862108c0d0459 0x1e7641085ef0f39) (w 0xbc3808be51751 0x18c60c89c711ca 0xf9c21884c707ca 0x205460d8915072e)) (q (w 0x203c1a280930996 0x50c1aa4be58046 0xf92606c4c5153a 0xcac1c5897917a2) (w 0xd1440c8c0d084a 0x303603183e497a3 0xd41c58979138e 0x2d8c599847d0656))) (q (q (w 0x239438084f70902 0x30741f3837117a2 0x2f940f28af30a5e 0x132c40a8819068a) (w 0x8c407879d0126 0x2fd23cec8211816 0xbd41754b638676 0x2f961e0832a97a3)) (q (w 0x1e76410879d17c1 0x30544c08adf0dc5 0x24c011880f09fa 0x1b8e3ce88151026) (w 0x2c242108a6d1509 0x26042f488230ba2 0x1b8c40d88130996 0x108640a80930f3a)))) (q (q (q (w 0x2e821aac3551539 0x1d6c1f186e1017e 0x13dc52f83e707f6 0x12c41aa88e50e02) (w 0x16c44068817082e 0x24c26684cf0f3a 0x203c1a2845f102a 0x200c1f143558046)) (q (w 0x2dfa258c3451026 0x1b861f3881306fa 0x12c4370880307c9 0x12b2258c3451026) (w 0xc7c19283bb1612 0x1c2c5ae864f100e 0x13dc52f83e70eb6 0xd5425888e50e02))) (q (q (w 0x2054011880f068a 0x108440980930996 0x182a1aac81f0f3a 0x8b4258c54905ba) (w 0x2022370c93f0ba2 0x13dc213870d0cde 0x2fcc1f38407095a 0x1d0c489870b11fe)) (q (w 0x203c40c86e106aa 0x1e7404988150046 0xf721aac4211026 0xcac23783c10776) (w 0x8b42e28a6d14de 0x208c27785d11612 0x20642f885e91022 0xd5440d84ff0996)))))) (q (q (q (q (q (w 0x24c3ce8023101e 0xd564098421102a 0x8b62e88a6f0459 0x203c11689e31045) (w 0x24c409879d0046 0x8b61aa8481102a 0xf8c1aac3e7155d 0x3ec4e3802f0f76)) (q (w 0x50c1a28a9d17a6 0xce415f847e8843 0x108427f84ef095a 0x131448a838b11fe) (w 0x120436184c1137e 0x205440c8ae1085e 0x8b43ce80930996 0x2d9a15fc023101e))) (q (q (w 0x2d945398a6315a2 0x206449f85d11612 0x12fc260442189d6 0x1082275c38b12f2) (w 0x1e7415f80930996 0x1086011880f045a 0x1b861a481f5136d 0x37c15289c715d6)) (q (w 0x1b8e4df84c50b92 0xcac5d38407097d 0x1634371842b086a 0x206430d861f0b1e) (w 0xe642de8290897f 0x150c1ee83e30a4e 0x2064275832b0676 0x12fc2eb8a0b0bae)))) (q (q (q (w 0x24c26588190842 0x1e74011880f045a 0x206c15f8ad28047 0x1c242cf40238046) (w 0x20545d580228127 0x8b64b982ea8047 0xa46217833908ed 0xc7c1b48bcf13c1)) (q (w 0x10861e2861c857f 0x12fe30d88df0c11 0x13ae19583c50b4d 0x163430d86010b4d) (w 0xdd410b85588dc7 0x1e760a784b68e87 0xd601a80dd0385 0x3b2401c34708f9))) (q (q (w 0x47c223829f0186 0x5cc25b8203047e 0x1bcc184830b02ea 0x1c3438086b10cc6) (w 0x111c33d40ed85ea 0x5cc101823f0766 0x13f42ba417582ea 0xf942b6852e847f)) (q (w 0x11f4225891c8767 0x2d22223ca4b068e 0x97a2b6c49705a6 0x554319467b8d0e) (w 0x9a4317480782a2 0x55c318480984ce 0x13445c8481382a6 0xbc41658308902b))))) (q (q (q (q (w 0x20662718a30902f 0x74240dc40d1369 0x184240fc26704d2 0x244e5448a8b043a) (w 0x171249fc2d10c69 0x13f44b9c4550896 0x26d622584369303 0x169a4dbc39b12ad)) (q (w 0x33c34849c78a3e 0x131c07084c0819f 0x298e17f861e93c7 0x13ca539c9f30615) (w 0xedc1d24a858996 0x2b464b884b49513 0x26a41e94ad389e6 0x604069818495bf))) (q (q (w 0x8741bc802881a7 0x9443104ae1817a 0xdd41954aeb849a 0x2d2627e898117fa) (w 0x20a5aec24d0b55 0x20e0be817f04a6 0xcaa129c14b0311 0x2dfe4bc8b658676)) (q (w 0x12e09a82190095 0xf8209ac1a90f31 0x109450941a9813e 0xd1c04e83de8433) (w 0xd1c04e83e29743 0x2eae4c384c4974f 0xf9446f80630985 0x11f2261c39907ba)))) (q (q (q (w 0x9825f0c477006a 0x2fcc304468f8d1e 0x302e1db841297eb 0x71a60ac9510615) (w 0x11342544c1981b6 0xf8a60dc4c9098e 0x25641f14a899512 0x30761b4834e92b3)) (q (w 0x10c4618c47f08f2 0x30d621785cc9867 0x10bc2e282a70b99 0x30e611b89f4986f) (w 0x1e22526ca791499 0x69c1854c3b835e 0x3bc09d4c3d85ea 0x2f562198bd4987f))) (q (q (w 0xd1c525844b08f9 0x229420587689883 0x30f2621c26f04da 0x29c45264c4592a2) (w 0x13843d54a4d88f2 0x15d45a9856e988f 0x1c7e38f856496a7 0x14ba624c3750a59)) (q (w 0xd9c60d4c4b868a 0xcaa626c3e507c2 0x7a44fa4c4f867e 0xf1427341e983d6) (w 0x182a0f5c61f0c3a 0x22f24fac295054e 0xefc20a4c5193b2 0x31564c2825c98a7))))))) (q (q (q (q (q (w 0x142c2868af31159 0x28f44ac8a9c98af 0x11bc48e4959868a 0x1a1c12e491d8896) (w 0x316e1be856698b3 0x11f262ec3450a59 0x131a62fc37506d6 0x285a630c393130e)) (q (w 0xcc60e4a17854a 0x14ba60ec47f08f2 0x166a631c0310066 0x13842634c658a62) (w 0x30961f38c2498cf 0x289a634c44d0871 0x10ac5d54a27867a 0x15042944c6b8656))) (q (q (w 0x31be19d8c4898db 0x169a638c36906a1 0xeec2ba4c738a9a 0x9bc4f74c758ae2) (w 0x22c04a875693df 0x1f0c043876298ef 0xfd42cf4c7798ee 0xfc456f84f698f3)) (q (w 0x1efc0cf875e95bf 0x5243d24c7b908e 0x1ec263ec8290f86 0x31fe41c87d30292) (w 0x31ea640c5850ae1 0x320e0c780bd128e 0x1efa642c3f107a5 0x1c3a643c841012a)))) (q (q (q (w 0x322645c8013001e 0x20cc009800f0fbd 0x132c3104c8b802a 0x12f4226843a991b) (w 0x3c00986d0991f 0x32463e680150f9a 0x3c00980150fc1 0xe0458e4c939092)) (q (w 0xd2401d4c9587e6 0x3266382834c992f 0x14a264dc4fd0a5d 0x113421b4c9d89fa) (w 0x28b651685e4993f 0x21d23a5c74b0c35 0x1dda650c3f307fe 0x12a651c7b5092e))) (q (q (w 0x12e23e803b093e 0x329641784d10f3d 0x16a2653c5771919 0xe041e84ca98b02) (w 0x32ae1c083d287a3 0x1872656c4331861 0xf142ca4caf8ba2 0xc8c2868b008b2b)) (q (w 0x18742ca861e9963 0x17bc58487d48b2b 0x12a2659c7c51326 0xdd458544a988b2) (w 0x131a585c60b0c1a 0xfa65ac39d02c6 0x74201fc3630036 0x2ac11c803f0c82))))) (q (q (q (q (w 0xc9420942398152 0x32e610985a8996f 0x1b4265dc2df1325 0x13d265ec09b013a) (w 0x32bc3eb4cbf87e2 0x33062f685e90faa 0x330e13c827b1921 0x3242662c0470271)) (q (w 0x169c2d6858f041a 0x33260d887be998f 0x1f52665c5eb0f89 0x332c3eb85d10bde) (w 0x1b043174ccb8f8a 0x81c00e8337053a 0x2ac1ea830d0616 0x240432586db0d52))) (q (q (w 0x1f0c63b82610d1a 0x331c22f83e71416 0xc841a985431996 0x79c3e587b70f9a) (w 0x247a00ec5130eae 0x16ba103c58116ea 0x33043eb824d0a9a 0x163c51587cf0bd2)) (q (w 0x1f542e884be8b5f 0x1f342f485ed0fae 0x187400e87be96eb 0x3324132824d0f76) (w 0x2dd43e7852d178e 0xdc41b3840f0eae 0x163c11a81df0b5e 0x18742548620803b)))) (q (q (q (w 0x30c2db86908953 0x5cc1748203053e 0x198c31d8aa50612 0x19b438680ed0d62) (w 0x1edc268814f09ea 0x1efc3e481ab0f96 0x13041db832a8187 0x16a2076c42f0bae)) (q (w 0x1f5c3e7829f8a82 0x1f1a2d7c5e70bda 0x32cc07680c38186 0x12a417783e70c2e) (w 0x261c06140ed8f9a 0x16bc3ea80ed0c36 0xc0412687bd0f32 0x1f341f384a905de))) (q (q (w 0x2d72061c58f046a 0x16be06180ed8b1e 0x1f443e18c771929 0x1efc2b9864f034e) (w 0x9144c987570f76 0xee42d587db1986 0xcac3e487c70f32 0x11644c38ba30f9e)) (w 0x18743108cc10996 0x77c3e680c30b5e 0xc38b1e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(14,1085478022725509150),(17,46),(20,515043509127709532471063355532),(26,116009685147786),(31,9740281713278329225225),(37,5050852365374812762992500056113287),(60,132506721296465),(65,544755278406032920444406988938),(73,1589832797848731696),(97,132504574337054),(103,34458075581659033186435112),(105,8117414157133615882380),(118,132505111339181),(120,73751411801025943633633427),(140,47525417885100442990887960881211252750),(153,53199119357155448965939336),(154,702614870398582801),(179,14631010459),(180,7822338331537795268742),(186,212523165492200682788326650029407069528578917757329434),(212,7674777890846378377350),(224,194621209362531),(225,91819019944070),(226,94018043199622),(227,98416089710726),(228,124804368777350),(232,14905419600110310195234),(233,92918531571846),(234,95117554827398),(235,99515601338502),(242,16242262243),(244,17115838850114959986196219847254360074),(245,1098998170074448028),(246,1324114368224616454),(251,126455112851590),(259,132506923532469),(263,1121523315976634537),(268,8412701704141745504456),(277,75264192600716640591208646),(278,1562782060006162458),(280,11544125578),(281,15704875146),(284,203543699398976242476939802418115188018589915515330574),(287,1094503917571096746),(297,10551947455322220896270),(309,13577348635934796931113),(320,16107577488),(321,2744635),(325,1378164161628233746),(328,8966104026902922125513),(330,133052988022930),(335,1121528814205984944),(351,8892312547557742600393),(380,9187564043225576104141),(396,130306826453197),(398,14794739153262386675778),(410,12027736546106405347334),(411,12027736550504451858438),(426,63169953139549035506647062),(434,124523196739434889154707464),(443,1026942225236975816),(445,65289669010057027776749704),(449,9187573053174482428104),(450,12175256455500821782538),(451,2150183031385254387290908018622474),(452,12175328519691929477130),(473,71032915230475503820652686),(488,12322906976431257542726),(493,544759813907237043329574289551),(527,2028466291749516060052333485178886),(528,134155251327164),(529,12470512451469814947858),(532,1094498968963268755),(545,70124486732194071539032209),(547,8412683685340961161351),(563,1661881594988331040),(573,1094504467595583690),(596,1062974870412394684),(600,136905574113449),(607,9187577556774378307793),(609,68916852369334729495330955),(619,247616118703174372530829410332),(621,1026942225773822109),(629,72846340947973834312122568),(630,136905506881717),(631,133605831139541),(637,118211795427475),(639,15705358563),(640,16242229475),(641,8929287106547042967691),(671,13282196222757367775272),(677,12684976266),(682,1080992019110232232),(683,74962293209726508034818248),(684,1117024664621220008),(686,101166211055667),(694,36573585126059736060657689),(702,269902968788159846498022473772),(703,1639371844329504812),(714,1099010266178748588),(733,10883876259756947619846),(743,75264192600716640591208649),(754,1117027414004367540),(761,1751966233396035670),(766,1020099166546597742856454406176),(770,9187505488183344824504),(787,14351864145614343323654),(788,8486466158039661658246),(789,14499438098204019736582),(790,14647012050793696149510),(791,14315123789751604543522),(792,14942159955973048975366),(793,15089733908562725388294),(794,15089887040847405711394),(795,3023169),(796,3514655),(797,3547451),(800,3318025),(801,3350797),(802,3186959),(804,3481873),(805,3514641),(806,3547409),(807,1040449725382910154),(808,3186967),(811,3449113),(812,3547417),(816,3416349),(817,3547421),(818,3023135),(823,3547423),(824,14499591230488700059682),(825,14647165183078376472610),(826,14794739135668052885538),(827,14499591248083033849922),(828,1801505829297111126),(829,1445681871819456526),(830,3186983),(833,3350823),(834,1040450275608486041),(835,2629935),(837,3481903),(839,34155991687194967395319822),(840,34458075442046894512341010),(843,3383611),(844,136903694680169),(847,129207784136843),(850,3350845),(851,80273610948675),(856,3547457),(857,3187043),(858,2028448957264014187361744988487686),(859,1819520227806593110),(860,14647165200672710262850),(861,1837534626316075094),(862,14942313105852063088706),(863,15052993570294320398402),(864,3187015),(865,9187573048775831920855),(866,3318087),(867,1085497817626738888),(868,3219787),(869,1121528814004134022),(870,3318091),(872,80273610948638),(874,1044962121573015718),(876,3481935),(877,3514703),(880,1085494517682217095),(881,9187564037178396377293),(883,3383639),(884,3449175),(889,3383643),(890,2842911),(892,3514715),(894,1085496717980950733),(895,1035908187906162790),(897,8892393620597372199057),(898,127008761258150),(900,3023201),(901,70730683825120790760251596),(903,1089951383434608754),(904,127558852591785),(910,129207784661197),(911,1364650067902414890),(913,2974043),(919,1080944184179867760),(921,16376365117),(922,702641815480746012),(925,134156593365165),(926,1116972981198831736),(927,1053922586415644778),(928,3579064710499651502097),(929,1117024664621359281),(930,8412526043962317013138),(931,3449209),(932,11806208973589243494429),(933,16376365229),(934,1085489020191482032),(935,34156139261156903793066016),(936,3383659),(940,282270278151781429998077952006),(957,684627416971264024),(958,8634058129426297249993),(973,69521315265630145689002184),(974,12765561280206010277917),(988,74962293182703809416765640),(1004,1445708812606111776),(1005,1121528814205984976),(1007,80273610948666),(1008,80273610948672),(1009,133605831188693),(1011,927821796849270862),(1013,963869287847886934),(1015,981864992377716826),(1017,80273610948704),(1018,1876188),(1020,133605831123122),(1021,24181431311140196295327758),(1023,23879015370781403396653070),(1025,972895730904776839),(1027,123615100291544634567647238),(1028,117269494144196338226946082),(1033,122407096840658888262115334),(1034,29319808829428677921341469),(1035,11806208973589042167833),(1036,136903493386397),(1037,132504909906065),(1038,2974049),(1039,122105197422654854925770786),(1129,1094495120471548102),(1130,1639370194860736556),(1131,7583703057),(1132,9664602161),(1133,12322934001327489499206),(1134,100954456603859264345817158),(1135,125359158403281),(1136,113813011112078),(1137,16644882646),(1138,3383583),(1139,2629919),(1140,1117019161626460249),(1141,101716705247376),(1142,1117024659184681049),(1143,10551947470165694996502),(1144,86447346669357241903620118),(1145,94017909022854),(1146,1058459725644046478),(1147,1950094376537817120),(1148,1292568830941724704),(1149,52782665293851),(1150,1094503917638443206),(1151,1026940026482163865),(1152,3383599),(1153,12986944725439260139551),(1154,1035947767907999771),(1155,1589788262728417302),(1156,1589788262728384526),(1157,8855473062466563088465),(1158,1080943081916342302),(1159,136905506881720),(1160,2028448957264014187371642338213922),(1161,1121515067826962569),(1162,1058466873409683663),(1163,74962256293719262832951494),(1164,972895730972352647),(1165,1026940026280878283),(1166,8412692696942356586638),(1167,134156593750236),(1168,1026937277300465809),(1169,8412670174545636294795),(1170,3023121),(1171,8966203116540420317386),(1172,34156139261147557071765518),(1173,11806425149669892284448),(1174,8855419025868775497821),(1175,2482463),(1176,8855139778499468304443),(1177,114363101986887),(1178,792347517355601883927392223264),(1179,8412683683694915035271),(1180,15436791929),(1181,10551947470165694996494),(1182,86441775180659589822799886),(1183,1012671525831125987457279295522),(1184,1080956830509564006),(1185,11142315338119512449038),(1186,1360145914559447054),(1187,79169199546399),(1188,118211527385238),(1189,72846267160992591470190726),(1190,1364608281359892494),(1191,16375980203),(1192,1445688469694529562),(1193,19647258443769736931393568),(1194,132506923630800),(1195,132506923385002),(1196,8523422700980246069390),(1197,1121523864993988761),(1198,136905506832562),(1199,19647258394216945615552526),(1200,1121530463808848073),(1201,963850593868234838),(1202,3514721),(1203,2892097),(1204,1445708812874547232),(1205,29319845686888028388589600),(1206,2744623),(1207,1292586425543950368),(1208,2892123),(1209,133605831155925),(1210,3416379),(1211,2580767),(1212,120410416455834),(1213,1589806406616612896),(1214,1445681871819423758),(1215,1876124),(1216,1094503917571219669),(1217,136905573728361),(1218,3547439),(1219,125359158419656),(1220,297135834677144667480610062360),(1221,16644751456),(1222,14315123807345938333762),(1223,1876156),(1224,16644751418),(1225,16644751390),(1226,16309330098),(1227,1589797059895279630),(1228,986407080079573139),(1229,132506722107597),(1230,16644980800),(1231,16242098240),(1232,136905506963634),(1233,1094504467595583658),(1234,19647258394225192422604814),(1235,3383631),(1236,2892111),(1237,3416411),(1238,1040449725382910094),(1239,136905507012824),(1240,2744607),(1241,24181431293125797785845777),(1242,981904030141407378),(1243,1085496716705480843),(1244,111610095067270),(1245,936862535235272838),(1246,16644874454),(1247,990912328639307915),(1248,1035913683047817277),(1249,1089956879381569597),(1250,19647110820264355939139598),(1251,8892393620048891740359),(1252,16309330130),(1253,14508844000472858901004302),(1254,923333041904107668),(1255,596757225119548087985425981574),(1256,7852499005),(1257,132505111175335),(1258,16242098279),(1259,126454307012635),(1260,16711983288),(1261,132505715417264),(1262,8855414550312466382990),(1263,3481969),(1264,8634058125577939419334),(1265,120960977551507),(1266,129206173802669),(1267,74962256293719262833090758),(1268,1040445877024571527),(1269,11806208971939372072977),(1270,19647110820272602746191886),(1271,34156139369243293977493518),(1272,109416679050661412314103857),(1273,15839494205),(1274,9187568547372878684306),(1275,132506990542897),(1276,11142315338119445266446),(1277,1855518784631472160),(1278,19647258394225192691040270),(1279,936862532081139847),(1280,1418669620776534048),(1281,75264598474123358255087816),(1282,2580783),(1283,1418669620776599584),(1284,136347495784491),(1285,1085492868750647503),(1286,1058466322848465038),(1287,129207784038539),(1288,132506923581610),(1289,1026941125658230984),(1290,1117027414004408500),(1291,14765433011),(1292,11806353092076122865689),(1293,3481963),(1294,32644945066126123295129626),(1295,15839494325),(1296,13355929156954310008879),(1297,3416427),(1298,1103514963975757970),(1299,1085481323139809415),(1300,14765490285),(1301,1085497268072218825),(1302,9150688575525389566132),(1303,1058466323049865370),(1304,136903963353276),(1305,7416487435123968778406),(1306,131951059542065),(1307,1080943079768596527),(1308,1040445877025054862),(1309,1094495120404332698),(1310,1040449725315760270),(1311,11584965138294637936671),(1312,1026942225639637192),(1313,8412710711340798976150),(1314,1085485721589465289),(1315,1103507267595632840),(1316,103915929870492),(1317,968389382498336903),(1318,8412701704141543784598),(1319,1026940026280837319),(1320,58828167438379),(1321,1026942225236984008),(1322,75264635363109006095352008),(1323,15839469781),(1324,8043744272225300602907),(1325,977398780709625990),(1326,29319845722916825407553568),(1327,12987016787981636993041),(1328,932353984919879819),(1329,134155184021661),(1330,1094495120471548054),(1331,129207314784410),(1332,1099010266179010764),(1333,1058466322915647686),(1334,1121530462063894697),(1335,136905573990569),(1336,118211594494102),(1337,11806979177636813996064),(1338,29319845722898681519357974),(1339,1058460275534053515),(1340,120410617782426),(1341,10551929440923711389721),(1342,27808651491856696322809878),(1343,127007620407462),(1344,1099011915513651410),(1345,8634067138824709456076),(1346,1585388571379564576),(1347,34155733486843123370377230),(1348,70730204160228680669446282),(1349,109413823348873),(1350,1121528813870252208),(1351,104576031414278396255133725),(1352,1292586425275514912),(1353,29319698112917294823981070),(1354,9187573055923462799573),(1355,10551803340134145040406),(1356,1121531012893655225),(1357,564565645462391544464620978314),(1358,1040449725517127830),(1359,936862535235461264),(1360,114363102093451),(1361,1562802403186245664),(1362,29319845736440270149648410),(1363,1121528814138753193),(1364,129207784562893),(1365,1103515514671038664),(1366,29319698112943136233275424),(1367,29319698112917294823981078),(1368,13577312604388730871887),(1369,132506655146153),(1370,133605831123154),(1371,10551893412126692425745),(1372,12986944725439193096224),(1373,75264598474123358187970760),(1374,126455716831366),(1375,9003105606939157643476),(1376,16309305525),(1377,118761685926067),(1378,62871706699349633019265160),(1379,133605160050835),(1380,127008023134343),(1381,124526997282158517313830944),(1382,1026942225639629000),(1383,9187577559523492823249),(1384,1589821252104241226),(1385,29319845736440270149992480),(1386,134156258074837),(1387,118761685926023),(1388,113813011087441),(1389,114363102478471),(1390,968389382498762887),(1391,34155733468823776722681870),(1392,70427603630808318149271692),(1393,9187573055923731357912),(1394,8486475169637500305608),(1395,73450877653768491484414152),(1396,240187873930747283524966146070),(1397,14765400237),(1398,13577312604388260962352),(1399,1067482319605629128),(1400,827042477460455760500823244872),(1401,1044962122311327951),(1402,1058460275534569670),(1403,68916852369337478274441369),(1404,134156727894201),(1405,136904701657257),(1406,136905506963637),(1407,1121530463808970968),(1408,8560329705974331457736),(1409,127008761307271),(1410,936862535235461255),(1411,136905506963666),(1412,136905507045596),(1413,75264635363109006095089831),(1414,1661881594719895584),(1415,129758143275051),(1416,1058456975791521948),(1417,136905506832565),(1418,9187455947488468992185),(1419,12765561280205473407007),(1420,9150553451042149302470),(1421,1508759207657734176),(1422,29319845686895725909377038),(1423,8486479672687237652682),(1424,1058466323519676623),(1425,1121530461929537689),(1426,73450361081876885873598617),(1427,8707921672962785788108),(1428,1089990971155439762),(1429,1414228693312036906),(1430,8966158070098450620623),(1431,1040450275608510671),(1432,1914091971287842864),(1433,1040450275608486035),(1434,133597307232307),(1435,13318999609771288756258),(1436,1085495067505270953),(1437,2312407645893552182416986062536710),(1438,1103514415427985616),(1439,134156726722611),(1440,1040450275608510665),(1441,8892371096002165842064),(1442,1121529913046376658),(1443,1117025764334338265),(1444,601709892008019875145216278732),(1445,8929215044004330725581),(1446,8670996651920655474888),(1447,27808651527870649867649046),(1448,9187564043226314367183),(1449,129207784521866),(1450,118761685827607),(1451,16712007861),(1452,2434149150677748508063339809095720),(1453,8892389113699881304268),(1455,136905573990581),(1456,1589806406616678432),(1457,1121523315976560841),(1458,8523422699330979070151),(1459,75264487762133718606119112),(1460,120960977551387),(1461,120960976511003),(1462,9187541523578440220872),(1463,136903694917813),(1464,129757137445021),(1465,34155991687204313848217632),(1467,1117025764334338260),(1468,544757697290793403921059741836),(1469,968389378673074311),(1470,1085494518219423945),(1471,69823878784447326914666650),(1472,1085496718115152076),(1473,9187559539077065408725),(1474,932356186828841099),(1475,8377170021389043374715695199281226),(1476,1062978719844114637),(1477,8412670175645416358033),(1478,1103507267192979656),(1479,901329760518984575619112189995),(1480,29319845722916825340444701),(1481,73450951463264434129682638),(1482,1094495670428213395),(1483,12765628834750780817487),(1484,8929206035155875692742),(1485,8892389114799460065487),(1486,127558852665479),(1487,98832305488410670100766730),(1488,7933036814230610911367),(1489,125359158263965),(1490,1062974869808316573),(1491,968388282986668167),(1492,1040450275608019079),(1493,1026941125658214554),(1494,1121531012692148424),(1495,120960038035644),(1496,8929264583050610270409),(1497,1085494518957547718),(1498,1085494518957662409),(1499,1558361475721682970),(1500,1121523315976626377),(1501,118761685827737),(1502,1040450275608436889),(1503,1040450275608436886),(1504,972895730502123655),(1505,8966203116541158547657),(1506,132506990485703),(1507,132506990485680),(1508,1085496717242679497),(1509,29319845686869884500394006),(1510,127008761372807),(1511,132506923507913),(1512,11584848044703789326362),(1513,1040449725315375251),(1514,601703845423247139973876596883),(1515,8929215044004330766538),(1516,65894353330339971014951115),(1517,8929206035155875668169),(1518,599233709292125307270466224332),(1519,1441253589946695712),(1520,972895730300936330),(1521,134156593627341),(1522,1067478470241165512),(1523,1121523315238314134),(1524,1085496717980852429),(1525,1121523866068074712),(1526,8412701696994047139994),(1527,8671005660219488985293),(1528,9187564044325960188108),(1529,1121521666105204940),(1530,9187577554575086510284),(1531,127008090284167),(1532,129207381631133),(1533,1058459725510049963),(1534,8560329705974532849870),(1535,1121521666105114777),(1536,240186967199489069562191888409),(1537,8929206035155875651785),(1538,65288783422205408773849233),(1539,129207381868717),(1540,1589806406348177440),(1541,941365585442832528),(1542,932356186828923019),(1543,1121528813870399704),(1544,136904768684201),(1545,136904701575337),(1546,19647258443765338347929626),(1547,936862535503929483),(1548,98416425255046),(1549,8412701700842472407194),(1550,8486470663288824971407),(1551,995415378108162204),(1552,123616834470152191827386402),(1553,34458075464564892649193490),(1554,113808983597131),(1555,9187577559523157213353),(1556,8966144556550051135635),(1557,1121530462130725015),(1558,1117025764669882573),(1559,1121523315305160857),(1560,8486470663288824971398),(1561,69521315270132641979064454),(1562,1094498968963571890),(1563,1094498968963571893),(1564,16616688737389691836617105506075492358),(1565,8043465016613079097377),(1566,11806208973588706598929),(1567,65288783381671362860073107),(1568,968391031765778567),(1569,7711671320714378879023),(1570,160950341171325651746038169617),(1571,121510732496924),(1572,1040450824424702118),(1573,1040455773166624934),(1574,8412701699742960402574),(1575,8523422700980582056135),(1576,15369437304),(1577,1080985420631179408),(1578,1950085030084952102),(1579,125908511481958),(1580,1445681871819456550),(1581,1630414672719790122),(1582,1044962121573064870),(1583,128107534688406),(1584,8412701698643314557067),(1585,127008760782983),(1586,1657452763561164848),(1587,120410080518298),(1588,1089992620221554834),(1589,8966144560948097646746),(1590,1121528813870399654),(1591,1040450824827379878),(1592,1035947225669755014),(1593,1121528814205796553),(1594,129207784546474),(1595,113259361722383),(1596,13577312602188029493265),(1597,9664200737),(1598,113260167282715),(1599,131951865233435),(1600,1085496717980573866),(1601,7674638245172531699743),(1602,12322934001327489499150),(1603,113253993013263),(1604,8929034874177625145458),(1605,1026919682631073850),(1606,15839232093),(1607,1089992620019769490),(1608,98967590600734),(1609,98967590600768),(1611,69823103782471361639809159),(1612,69823804974949734867583110),(1613,1094503917571063974),(1614,1094503917638443174),(1615,995415378779332754),(1616,1080977166776803345),(1617,9150287705671201398812),(1618,85768148836410),(1619,12617359453),(1620,132506923630768),(1621,12322906976431257542670),(1622,73450730012249808406995078),(1623,136905507045564),(1624,1040457423172321486),(1626,1058466873409249419),(1627,959381633421082768),(1628,1085497268139139241),(1629,117660160565278),(1630,932325396946477086),(1631,12987016787981905813536),(1633,1085466478122246174),(1634,65289410570967669760229521),(1635,8892375593002844086302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76061801d0f91 0x13ca061c06b02c9 0x1de43df81af1812 0x182c2408bff0592) (w 0x132c2ef87cd0c12 0x18443098cb8834f 0x2ce22d7c54f14de 0x1f3446f866d8a9e)) (q (w 0x2ce459e860a9673 0x153c3e685af11be 0x2ce62a78c108b5f 0x2d7a59ec5810c39) (w 0x2d7e6488b5d8bbe 0x17c43e24b759672 0x186c2c68bf31823 0x15043e786010f9a))) (q (q (w 0x1efc4fb8814992b 0x1f1c3cc832b0b1a 0x261c5d188df08a6 0x1f342a687c9192a) (w 0x27de5ba84810f7a 0x1f242d68265034d 0x169c3e688df0b1a 0x32420d3c7cd11be)) (q (w 0x27dc5ba81a70b5e 0x2fcc4ea87ce834f 0x7943718cc70a52 0x1f344aa8c270ba2) (w 0x6c44bd84f68b5f 0x1f3425482ef0f92 0x1efc1b783e70902 0x99466185a30eae)))) (q (q (q (w 0xb2430545a38b5e 0x1c34358830912f7 0xbbc3df81af09ee 0x1de43e485dd0c3e) (w 0x16a42c68bff0656 0xf9c24087cd0b46 0x2dd464885af06de 0x186a2d1c1a713ee)) (q (w 0xaa430545af8bbe 0x69c2d185df0c3e 0xe043e341a793ee 0x27de1c084b88b47) (w 0x23da5bac40f0655 0x341a748f784ca 0x26d2613c43b1732 0x13f457c4c9597e6))) (q (q (w 0x32ce26e861a95f3 0x181c10d83750ab1 0x7b40e7828a8437 0x32c31886810d26) (w 0x97c17382eb0042 0x1aa4480869704ba 0xbaa65cc229060e 0x240434b825f009e)) (q (w 0xc1c65c86a91983 0x8a46604cb98452 0x331e11485629983 0x33261ba836911f9) (w 0x1754665c1f11921 0x11ea666c4fd0b8a 0x2604195838d0b0e 0x3242667c33b0f9a))))) (q (q (q (q (w 0x334627e85d5041e 0x171c1478afb1921 0x333e27e8ccf19a2 0x11ec368838d1851) (w 0x1f34667824b045e 0x1b42614c33b0692 0x31d41cd832b085a 0x13f43e68c290aea)) (q (w 0x14a2614c33b0692 0x162c6668c910a92 0x1754195838d08f6 0x1f3461485c50ba6) (w 0xd144c9833b09fa 0x16ac1268c908b17 0x8c2614c5450c42 0x1764614855903b2))) (q (q (w 0xe8419283b7157e 0xd2c580856b1726 0x1b414986d10686 0x2ad2614c4fd0b16) (w 0xe4455ac32b0856 0xa4c36883431852 0x30a603684fd0f9a 0x33361a6800d086d)) (q (w 0x333e1a584330da1 0x333619583911999 0xd0c59384350da1 0x1fe46678ccd063e) (w 0x15ac0368c290b9a 0x15ae2c584fd0f9a 0x2f6421a839d0da1 0xa9c2c48cca97b3)))) (q (q (q (w 0x1c145ec85c50b9a 0x162c190833f0686 0x13f42b58c750ae2 0x15ac63a8ab50687) (w 0xd3255ac4fd0f9a 0x2ad41d0800b09de 0x15ac63a83430656 0xd0e2c584fd0f9a)) (q (w 0x1f3457784fd09dd 0xd0e4c9834308f6 0xd0e1a1833f1325 0x32442c4894f1345) (w 0x17442e3828f15f6 0x32421a1c34309fa 0x84411783a19582 0xd0c47e84fd0a5e))) (q (q (w 0x15ac0ef82308ad7 0xa4c0fa86d08b17 0x10cc4c94ab58a5e 0x2ad42e685c70ba2) (w 0x2bbe1a184fd0ad6 0x1cc42cf83ff0f91 0x1d5c138825d1202 0xde43688c63016e)) (q (w 0x1f4c2ac8aef06e2 0x2ad42e385d1003a 0x324412282490f76 0x14c4110856b0b16) (w 0x13f4297821103ce 0xe822b5c34311fa 0x23f429782110b12 0x13f42b585710686)))))) (q (q (q (q (q (w 0xe86035816a8687 0xf822b5c2c508f9 0xc04312458b872e 0xdc42ac4ab59746) (w 0x1224246878a95df 0x1e5c24588a8891b 0x125c3c3448d891a 0x125c3bc4bd990fa)) (q (w 0x38e07182949853 0x222a631c2a70b82 0x219a246c48d17b2 0x2b925ecc7850916) (w 0x229a665c47706d6 0x1e72666c7950916 0x1f42667c4170df2 0x251412f83d3161e))) (q (q (w 0x1d5c3e18c7707e6 0xd0c3ea47bb8f76 0x17a42f387cf19a3 0xc7c1d288e099a7) (w 0x1434255860899ab 0x335e19185110652 0x19f433b800703d9 0x80429f87150e2e)) (q (w 0x6c43e440078a0e 0x298a4a3c9470eae 0x161c3104cd98bb2 0x337640c832a99b7) (w 0x15ca66fc70109e5 0xf043104ce18442 0x119e233859e99c7 0x17841954ce58996)))) (q (q (q (w 0x33a6079814099cf 0x291a2f1c5e30655 0x237c254861f0782 0x6ac4b54a4786de) (w 0xb84674496b85ea 0xc0c3104ceb97fe 0x323a676c3c900fa 0x251c63d4c8f81c2)) (q (w 0xfe0ff803e98f7 0x1d1256ac5d715a9 0x101c6394745802a 0x140e285850299df) (w 0x2f6a592c49d1649 0xdbc15f4bdb86de 0x2e0e1948b82857f 0x2c2a1c3c311070d))) (q (q (w 0x78455a4b0b93b2 0x33ae0f18cea956b 0x7a23cdc31f0f35 0x1fc67641e98376) (w 0x28400580a299db 0x28e2718b248143 0x15b2592c49f1805 0xf1c676456d835e)) (q (w 0x322e4198c8a99db 0x5925bdc02f16f5 0x13ca678c00b001a 0x143c5934cf392ca) (w 0x143428785a899eb 0x33e61a7847c99ef 0x2c2a67dc5d10c15 0x1c142ac4b0b8ba2))))) (q (q (q (q (w 0xfc44504cfd8a52 0x31866308c6a99ff 0x15c42b7806d0461 0x1b4122823098d7) (w 0x14fa680c9a308f6 0xab43054b37966e 0x1da41fa886a9a07 0x4c00a873c87eb)) (q (w 0x14ba682c8bd001e 0xe6c3144c999932 0xe0425d4d078016 0x342e1c085669a13) (w 0x11e22e5c5db0b95 0xde402445db889e 0x1c8e39185669a1b 0x343e2c78a2d0e75))) (q (q (w 0x722492c9250155 0x142c0078013002a 0x344e00a81c29a23 0x12e268ac6750d41) (w 0x10bc2e24d1786fa 0x346e2178ad69a33 0x51e0a381450c65 0x167a68ec0ff0c65)) (q (w 0xda45204d1f93be 0x14b2520c47908fe 0xdbc3084d218696 0x15dc2cd4d2386e2) (w 0x349e08787789a4b 0x34a63ea83430fa1 0x34ae16c82dd1a21 0x34b6034806d1475)))) (q (q (q (w 0x1cfa697c46b0315 0x22c400a8013001e 0x5400781c49a63 0x4c00787e69a67) (w 0x1ea269ac86f002a 0x62449d8d378292 0x8a438f89429a73 0x8a40a487ae8e3f)) (q (w 0x199c4ba82e705d2 0x8a450e4d3b9a72 0x21ac1c0888c943b 0x34de0ac8d369a7b) (w 0x1cea69fc38114f9 0x3ec23c4d418c06 0x1fcc26887ee9a87 0x3c3f94d458e6a))) (q (q (w 0x1e626a3c013002a 0x1e7a6a4c14f02b2 0x4044154d4b8296 0x24ea6a6c77f0f7a) (w 0x5a6a7c25f125e 0x227c6a34d518026 0x5400786fe9a8f 0x32226a9c8ad0026)) (q (w 0x25b41e94c89802a 0x21c6a74d5584be 0x1f54114819f1aaf 0x16b26acc8c90ee6) (w 0x10bc5264d5b8816 0xdac1ba88d29abb 0x71c1cc8cca86d7 0x234c2e4851f01b6))))))) (q (q (q (q (q (q (w 0x2b3422c87e31a36 0x357451d836b0656 0xdae21784c514f2 0x30e2484c0951211) (w 0x146130825d00a2 0x14fa6afc26f0615 0x21aa6b0c5190402 0x2544e54d63812a)) (q (w 0x359e1d683869acb 0x35a613680871389 0x18226b5cb630655 0x213a6b6c5110a1a) (w 0x9fa6b7ca3711b2 0x85605c80b5042a 0x32e26b8c22d0971 0x179c2f482f1059a))) (q (q (w 0x35d626581809ae7 0x35de0ac80870311 0x28626bcc2291aad 0xb4c50c4d7b8d62) (w 0x2ae62498ab89433 0x7b26bec209166d 0x35fe12e825f0042 0xfec2cc836109ed)) (q (w 0x360611d88d48b33 0x24ac17982f1127d 0xcaa49fc26f0616 0x19f46bf4d838e0a) (w 0x12044814d858c5e 0x36264c389149b0f 0x1a0c3958d811afd 0x123c1da86bf0d7a)))) (q (q (q (w 0x13dc27a853b0a72 0x277c4b2859f0b3a 0x27a229cc6ad0d5e 0xed42be453b813a) (w 0x36061cb89e28afb 0x159a6c5c3990069 0x1a5c3a882eb16d6 0x26c1cc83e09b1b)) (q (w 0x36460aa86269b1f 0x15ca6c9c5410c15 0x365e2c18d95871a 0x10da63cc27718f1) (w 0x6326ccc5cd0ff2 0x1faa6cdc2eb12ee 0x32a26cec2ff0602 0x2f1c5d14d9f8a8a))) (q (q (w 0x13d26d0c58f0c42 0x277c4b2859d194e 0x1afa653c6ad0d5e 0x1bd45474da3891e) (w 0x369e5e389869b4b 0xba26d4c4d10f39 0xffc2ce4dab8292 0x36be2e8861e9b5b)) (q (w 0x314e4708c5307c1 0x219a6d8c09513f9 0xf141954db3812a 0x36426dac5ab13b6) (w 0x36de3178d9182a2 0x1c926dcc5dd1415 0x1e1c66381af19e6 0x13f42408bff110a))))) (q (q (q (q (w 0x151c55f860909f2 0x138c5d184e509c2 0x32bc6d785770996 0x220c43e88810ba2) (w 0x36f653f8a2a9b77 0x219a6dfc26504c1 0x37061be8397190a 0xc8419287e316cd)) (q (w 0x370e4c3861e8fc7 0x18c2632c57718c9 0x187a6e2c091011a 0x37261958dc78bae) (w 0x16742cd835d0a7d 0x16aa6e5c23d0486 0x175c6c14dcd8b02 0x114c6da4d8389fa))) (q (q (w 0x373e497825e9b6b 0x31326e8c3811ae1 0x374e2ba8a0f00d2 0x1faa6eac381162d) (w 0x19e26ebc2d905ba 0x9442b94679863a 0x16445f84dd9848a 0x2dd22c8c5ab0b5a)) (q (w 0x16462c88b75881a 0x1faa5f8c22905cd 0x22c3b2827b04f2 0x308a6edc26513fa) (w 0x308e17582e70196 0x37026eec0fb11dd 0x10da6d9c3971b66 0x25cc14989db1576)))) (q (q (q (w 0x17442e3890f0b8a 0x179c4444dc19102 0x378608389629bbf 0x33ec6d783751745) (w 0xdd43064de3921e 0x37965ab85df0aaa 0x2b026f3c4810d31 0x2c3c25c4de989fa)) (q (w 0x1aa434b86f305d6 0x29643d382f50616 0x22044c38ba310f6 0x103c5154deb8996) (w 0x37be6f48dde9bdb 0x2f1c3f582470951 0x34044d18dcd1b3e 0x37bc6ef85811102))) (q (q (w 0x11ea680c88b11c6 0x15dc43389a317f6 0x277c29c859b07e2 0x215c35486ad1202) (w 0x14e6289855b10fe 0x188430f85871b05 0xbbc17a87a71746 0x1c1429885390616)) (q (w 0x22043f581f10a52 0x37a427e826f1056 0xfdc1fd8da28a73 0x1aa42fe84f3127e) (w 0x1a3448084cb12ca 0x884123825d0c42 0x162467e89a303ce 0x215c27e853903b2)))))) (q (q (q (q (q (w 0x222c41587e910fe 0x238c6ef888704de 0x2044421887d1a02 0x21c3e245399116) (w 0xf3c3648384927f 0x20542b3867f0756 0x33044b28d7f09ee 0xb442fd89010ea2)) (q (w 0x32e43d386a90d5e 0xbbc6ce830b13fa 0x20ac11487e910ae 0xc342fd84f2879f) (w 0x1c9c39286b112ca 0x187c2bb84cb198e 0x2b0427c83cf0c3a 0x16c441581db0bb2))) (q (q (w 0x13dc03c8cc6879f 0x1abc2fd875112ca 0x1e61858cb90d52 0x331c2b383af0afd) (w 0x35fc3448a23075f 0x18d4338872d0cfe 0x14a427c807905e6 0x1fac0fc854503e2)) (q (w 0x21fc42b8d73079e 0x8a4445887d0fd2 0x16c42cb85131056 0xb4434b8c2280f3) (w 0x8a41858cb90d52 0x24fc1c08d54879f 0xf9c203876510ce 0x3684515887b04f2)))) (q (q (q (w 0x18843d38ba309c2 0x163c1e782ef05ea 0x215c2d88079046a 0x222c3f4888110fe) (w 0x377c289882b0452 0x53434840799116 0xeba0a6c2e705d6 0x1cb40a6869b1436)) (q (w 0xbfc31a84f90f4e 0x1fa443f82971582 0x5362d8882b0452 0x1c9c10f86b117bd) (w 0xd3427c8cc70086 0x14a4296857714fe 0x7c42d485ad1ab6 0x103c2d640438a8a))) (q (q (w 0x1634529434d8a86 0x5342e4861d0c3e 0x10c3f5828f0bb2 0xd342cb882b1102) (w 0x187c2c68aaa829b 0xbd43d38ba30c42 0x37421d7c88105de 0x186c43d8a590996)) (q (w 0x219c19585d715aa 0x12a4205840d0602 0xebc0a6858f0b56 0xd3441582291102) (w 0x1e9c0a487c4829b 0x5346ef43af9056 0x9b413482670eca 0x2214445807904ca))))) (q (q (q (q (w 0x17e42cd407991c6 0x277c1e78cb90af6 0x9bc18586ad0bce 0x17ec5428620829b) (w 0x1aa4663830d0aee 0x1a344808a2312ca 0x19fc0e08d7f0d12 0x8a431a86710e26)) (q (w 0xdf41ef43cf8b62 0x13e45d185670676 0x79c2bb8cfd0c42 0x9741358867010a) (w 0x277c1f383f11286 0x1ab465389010ea2 0x7e4168830d0d52 0x9bc1148881079e))) (q (q (w 0x1e9c17882f305de 0x221c289814d05ea 0x21fc3f4882b1116 0x238c03c8ddf10ae) (w 0x210c4458539110a 0x373203cc81110fa 0x13d46eb83e7049a 0x1abc2408965121e)) (q (w 0xbbc265830b14ba 0x27542c08caf1612 0xb245b0414d9106 0x1e9c268860d09ea) (w 0x3674177887b0bba 0x12a45c08b6d0656 0x1d941f3840d0a9e 0x9b46e68ca9178e)))) (q (q (q (w 0x22042c0814d04ca 0x1a5c59589a0829b 0x9ae18586a913aa 0x17446f1873b1bad) (w 0xbd43d389d51102 0x8a413583cf85de 0xb244a945399056 0x20ac4d08dc1050a)) (q (w 0x994415822913aa 0x221427f83cf0a72 0x5364158883029a 0x884308891b0ae5) (w 0xbbc1268ddb1bae 0xf3e4408a0b10ce 0x348c27a82c91811 0xf3c31084a90996))) (q (q (w 0xf9c25f82650bba 0x22042c089551952 0xf3e0a6854116ae 0x18cc0f285b10d75) (w 0x79c01080cb0a52 0x330412e82eb05ce 0x27f435489010d2e 0x14e611485130616)) (q (w 0x1d942c780430fd5 0x14e4132826d053e 0x17d441587e910ae 0x10e442854116ae) (w 0x2f145808db91569 0x149c3f5858f0fb6 0x1e9c6dd81e515f6 0xf3c02182ef05ea)))))))) (q (q (q (q (q (q (q (w 0x534289854116ae 0x10e43e882b1102 0x166c26585771611 0x33ec240853114ba) (w 0x2e0c273414d921e 0x13cc4338481072e 0x2c241dc84cb197e 0x375c6ce858913ca)) (q (w 0x17b4444814d05ba 0x1ab44ef88871106 0xbbc18586af12ca 0x91c4d143cf90fa) (w 0x277c0a68dd70b12 0x1b26177830b0d5a 0x33b41e5838d10cd 0x13dc19583e707e2))) (q (q (w 0x120452b861706d2 0x7c4609860b0a5a 0xa0413f81db0a92 0xc2c35789651102) (w 0x221c13783cf05de 0x210c43e88110086 0x1d9230bc0791bae 0x28cc52f84ab008a)) (q (w 0x14b410f848114ae 0x21f42a481f11826 0x151c6f5861a843f 0x87c3f58b570bbe) (w 0xc2c35789650c2e 0x221c13783cf05de 0x20ac42188110086 0x166a10fc0791bae)))) (q (q (q (w 0x87c2bb86151306 0xc2c35689df1bae 0x10c443826f05de 0x87e421881100f2) (w 0x36a443d8db30f89 0x1e9c1d782e90b6e 0x222410f830113ca 0x269c37983cf0d92)) (q (w 0xbbc18586a90d2e 0x221c137887d1056 0x204442180790086 0x277c0a68888843f) (w 0x53618586ad0bda 0xbd43d38de313a9 0x20ac4408dd7029a 0x27520a6c88310fa))) (q (q (w 0x220c0a68589195e 0x536021888704de 0x1fac27984811825 0x187431085df0996) (w 0x7c463784aa875f 0x18443f585dd17fe 0x166c2988b570c16 0x219c1d785770b0e)) (q (w 0x329c4ef896507e2 0x21f444086ad0d5e 0xda429643cf9bae 0x151c0f88c130c2f) (w 0x18842ef8deb0fd6 0x12aa364c82b0c3a 0x17745ff81f10c2e 0x2d5c30586110fd6))))) (q (q (q (q (w 0x337230bcdd71102 0x1b242c386170a8e 0xf3c18582f50f4e 0x14b21e7c82b1102) (w 0x1844433833b0572 0x2974653848107e2 0x185e2a3826f0616 0x89c17283870971)) (q (w 0xcec29681e704ba 0xfdc27988670922 0x2404379896507e2 0x1e1c35486af194e) (w 0x21fc16482df061a 0x151c1a9826f1056 0xb9468b8572870f 0x2614379825d0442))) (q (q (w 0x14b4386870103ce 0x1844240836909e6 0x1e9c270887b070e 0x37ac2a3861705ea) (w 0xf3c2c486210996 0x20ac2ad821f029a 0x10c443826f10fa 0x536408884300f2)) (q (w 0x87e44184ff04d5 0xfc43d3814f0709 0x167c6ce85670af2 0x14c42a485b50b36) (w 0x87c28985390d6e 0x32c318862d0d9e 0x97417582e70042 0x1a5c3a88cc113be)))) (q (q (q (w 0x27f435486ad1202 0x1fa442b82ef0616 0x2214114826f0bea 0x138455f426b9056) (w 0x27542e887e31b5e 0x13fc10f82f50f4e 0x221c13788811106 0xeba10fc8850452)) (q (w 0x277c4b2859b0aee 0x14e435686af0a62 0x17d43f488570616 0x9ac415888504de) (w 0xebe2ef8594870f 0x36ec0f28afb0fd6 0x144c1c382f50f4e 0x10c443826b043e))) (q (q (w 0xe121c3c82b10fa 0x16d404b856702b2 0x18b435b86470d9e 0x15e41f883ff0c62) (w 0x166c2cf80210196 0x277c12e82eb05ce 0x240434b87511982 0x14e435486ad0a62)) (q (w 0x8a4137830b13fa 0x34c4b140978a26 0xf9c1e581b3071e 0x13dc5d180810eca) (w 0x2ff4255832b14be 0x18442ee848106d2 0x1aa418682c90c16 0x974346890112ca)))))) (q (q (q (q (q (w 0x14a429381e703ea 0x221c137887d1102 0x151c5d240818086 0x35f2040c8810102) (w 0x1cc4186859b0b32 0x1a3448089650d52 0x79c3828cdc879f 0x15dc2c983cf04ba)) (q (w 0x1e9c6dd81e50102 0x8d404b82f505e2 0x9ac10f8513070e 0x9bc0a688850452) (w 0x1e42fa8043110e 0x220443f88571022 0x210c43e882b0fd2 0x1e66f68ba48087))) (q (q (w 0xb7c2a384a70c21 0x10c0d087c48103 0x24ea021c84310fa 0x32459d4097812a) (w 0x87e1498428829b 0x166a135c3811441 0x281417543878a2a 0x33a21e7c2291286)) (q (w 0x17bc468442985ae 0xcb429645158bd6 0x16562a28d5a8a73 0x1666316865b02bd) (w 0x185e0c5892f04c5 0x241a316c3f90d7d 0x11a655284f308d2 0x11a42308465169d)))) (q (q (q (w 0x11a62408a5c88c3 0x257a323cd1505f9 0xea4195465b810e 0x954126829e8d93) (w 0x196e136865a8d9f 0x1dc2389c10b0fe5 0x1e1e650876307e2 0x12aa3f1c14b14e9)) (q (w 0x182c229837586ea 0x9ec2d647e98c1a 0x742408c40b0a9e 0x2540c5487f859e) (w 0x34ca483c101110b 0xb84306493f8026 0x174455f49538bbe 0x28162c38d9492c7))) (q (q (w 0xb8e02282e30279 0x1d12510c6370b35 0x232a519c27904f6 0x1f8a529c8cf0b02) (w 0x22e464447e389a2 0x9b404589fc94b3 0x29d6598866a8117 0x2bb22a8c5510b59)) (q (w 0x1c2465f4aab84de 0x1c245584aed9556 0x9bc6434709997e 0xfc40498cbe9657) (w 0x2cc61df84128127 0x24aa59dc4cb0305 0x2d3e65f896792ce 0x1afa5b0cda504a5))))) (q (q (q (q (w 0x94a5d2c4d509a6 0x5642304bdf8cde 0x21a40a787a488c3 0x3026172825e97f7) (w 0xc2c12dc25b05d5 0x1842644c6af0d3a 0xe6c0374ca18a82 0x2740fa8c96994f)) (q (w 0x60264bc0410216 0x546a84cb980f6 0x340b54cc1801e 0x339c3064cdd8016) (w 0x340603e817c99cf 0xe8265cc3011971 0x5f268ac3cb01a6 0x3cc09b4d1781ea))) (q (q (w 0x35461368d789a67 0x35f60b181610fcd 0x16b2504ca091195 0x179c43b4d838a8a) (w 0x301616d8c049b2b 0x36762c48301195d 0x207a2cac27b0b29 0x1cc05a4da1852e)) (q (w 0x345668a81809b47 0x36960d581b10ea9 0x222e28a8ddf1115 0x7226d9c1070da1) (w 0x12a26ddc4ff03ea 0x32a46e6858106e2 0xc0417f8c8a9b83 0x220c2f788c29ba3)))) (q (q (q (w 0x17a43e7488393aa 0x4ea6edc7d71baf 0x1f6a09dc4a501ea 0x543974ddf8b06) (w 0x1e926f5c013001e 0x21844884ded8356 0x1afa6f7c7fd1166 0x11c6d14df1899a)) (q (w 0x2ffc03b80b29be7 0x6543d04df5825a 0x28fe1148a3e9bef 0x1f6a6fcc4d10f41) (w 0x282c6ef4dfb8b1a 0x150430884a517fe 0x19444c64ddf85be 0x2a3e2688a8e9bfb))) (q (q (w 0x37fe1148723162d 0x85c700c245127d 0x6545ef86fa842f 0x35dc3b74a8f951e) (w 0x94a5efc8370fa2 0x1d52701c4d112de 0x3662702c195033e 0x2bc1e54e078e8a)) (q (w 0x250c43940af8162 0x8a446340b19052 0x4d43ab4e099072 0x2543de41359c0a) (w 0x17b445f4e059052 0x38360ca8a969c17 0x24a611085771251 0x21e2707c1910f55))))))) (q (q (q (q (q (q (w 0x2f7c44a4e118bd6 0x1e4c0d7884e97bf 0x6840cd87809c27 0x6840d787789c2b) (w 0x1dfc04b87789c2f 0x381a70cc7850f12 0x1fba703c0151a22 0x386e00a8013001e)) (q (w 0x1e5e2f581010f2d 0x21e26f5c8b51bd5 0x386a70ec785092e 0x193408c4e1b9122) (w 0x1dac66041198cde 0x95e12b80b69983 0x48a3f5c5eb0fd5 0xfc44764e1f807a))) (q (q (w 0x23b627984f51c3a 0x224a433ce1110cd 0x1e3a708c87b0be2 0x17ac43d4e1d8916) (w 0x17ac3d3487b9136 0x17ac4674e218f6a 0xe5c5a94e23910e 0x389e3a289a09c4b)) (q (w 0x243c4b985530955 0x1604635455399f6 0x193c1dd85aa9c53 0x279c23e4e2b8e16) (w 0x20d42f4883c9c5b 0x1d9c0ac875c9c5f 0x38c60c58187010e 0x722719c3250959)))) (q (q (q (w 0x230a71ac1110226 0x234271bc5e70bd2 0x179c3ba4e398bda 0x21dc1f987729c77) (w 0x20e449d88969c7b 0x2b7e04a8ade9c7f 0x38b61a28c571c59 0x2cbc5d88d8b0c9d)) (q (w 0x2bcc4f3891715de 0x33f4289834518ae 0x362e2898e2c99fb 0x38b671b8e391189) (w 0x233a71cc50d0a4d 0x365443c4e418bce 0x390e2f688c09b2b 0x391643885ed10ed))) (q (q (w 0xd14597844f1731 0x39261a2847c9c8f 0x28243da814905d5 0x3c6894e4b907a) (w 0x5644344d138026 0x62c0c380951c0a 0x11fc1b484ac9c9b 0xcfc5aa4e4f88f2)) (q (w 0x3296652882c9ca3 0x285650a85db0bc9 0xf52729c32d1631 0x296a72ac59f0a2e) (w 0x20b252dc03708e6 0x7da0a5c79f0296 0x23bc3d44e578072 0x7142ba4e59952e))))) (q (q (q (q (w 0x25364a6825e9cb7 0x36b63ba8dad119d 0x22b23e2c5ef0f89 0x122c4434e5d8bd2) (w 0x17c44434e5f8f26 0x17c43d34e619182 0x17a446547a78f5a 0x2e41b980489cc7)) (q (w 0x8746864e658166 0xdae286836a9a1b 0x343a59bc507166d 0x14242be4d0f83be) (w 0x196e0ce865a8afb 0x35ca6b4c19d1ad1 0x7346e54d738396 0x16460f085909b97))) (q (q (w 0x8e208cc1970231 0x33dc6da4197837a 0x164613c85908473 0x380a3f1c1950fc5) (w 0x4ac6fa4db5832a 0x380e1f983d29beb 0x1d5265bc321196d 0x24fa733c76709a2)) (q (w 0x1774255424b8496 0x17ac3ba4e698c22 0x1fac68247658eca 0x21c0c882528fd7) (w 0x1f543b988990f66 0x540e18c988323 0x20ba129c00f0026 0x1f22415c82b0912)))) (q (q (q (w 0x4d609a87691c1e 0x1db21c2c6d30709 0x2d5264cc8c104e2 0x14d44884b55865a) (w 0x109c19549118a6e 0x2cfc3ce4e0f95ca 0x1e7634b86f305d2 0x26ce4d9851d04c1)) (q (w 0x312c6c5821119f9 0x10bc2604cfd95e6 0x2d065a0832a9b17 0x7b26eec66f1bb9) (w 0x19c4348867f0006 0x14246634003837e 0xa6c0fd80030a0a 0x28fc1758263047a))) (q (q (w 0x1a2c001c2291286 0x199c33589751446 0x25143e841bf82b2 0x14161428a3e83f7) (w 0x22a233fc82b1079 0x27da348c8a10bd2 0x53c2688cbf12e2 0x352469b87c69057)) (q (w 0x2540df8096928b 0x172422a8e4e92e3 0x10cc56382930222 0x39b608889989cd7) (w 0x39be70a8e170f7d 0x2ec05b80730369 0x97459582629ce3 0x20940d7877e9657)))))) (q (q (q (q (q (w 0x39d604d8d069ce7 0x375a73bc16317d9 0xfc41e84dd78342 0x261c20483de9cf3) (w 0xe6426484c708ea 0xb4c6b44e7b8136 0x17a43c7876d0f9e 0x17f4472818a9cfb)) (q (w 0x17f613783f1012a 0x27ea311c5770c45 0x25e419549fb85de 0x43c6f049798672) (w 0x316662c830a9bc3 0x24aa73fc5e91095 0x224c16988ef11ce 0x38bc2f48ddb0f1e))) (q (q (w 0x39ec2fe88709d03 0x39f42f488ad0f9e 0x8c08a8e7f1d02 0x238a2fec0fb0022) (w 0x24aa2fec5fd021e 0xfec6f84e7d8d62 0x3f427b84f30c66 0x259448183f7092e)) (q (w 0xb4c07f892b0d5e 0x23a43c787cf1126 0x17a43fb885d1156 0x37c602680231d02) (w 0x29da586cb0d0b3d 0x2e8c65c4a778136 0x3a0605a8215008e 0x242c04d81b300e6)))) (q (q (q (w 0x39f2741c8ad07ce 0x13dc586870d0bf2 0x3a0c4384e7d84de 0x20543d68e7d07e2) (w 0xf3a742c02304de 0x270445f86f91912 0x242c7418a77096e 0xf3e41a83e709d2)) (q (w 0x17ec2cf86371255 0x21c2741c26f0bee 0x105c74183f1079e 0x1204244804308f2) (w 0x1f3c44981591d0a 0x9bc6f885e9106a 0xf3e2fe80231cfe 0x132c27089c114b9))) (q (q (w 0xe6456f88709d0b 0x9bc74284c706fa 0x21c41f88e8295bf 0x11e423e842512f2) (w 0x2b7c24084890086 0x39fc2f488ad0f9e 0xf3e01185fd079e 0x10145d18d170655)) (q (w 0x1cc04d8e810812 0x2b7e6eb8e7e8bfb 0x43c4cc43cf879e 0x3bc0d981369333) (w 0x39ac1498bd4826f 0x2f5649c8e370222 0x24e471b8481158d 0x224c5ea87ad102a))))) (q (q (q (q (w 0x38b25eac83504de 0x9bc74284c5086a 0x23a44cc80429a2f 0x2f5468b84810912) (w 0x39fc1e785e90dfe 0xbfc00a43cf8046 0x11c5d18cb902fe 0xf3a4ccc0ef008a)) (q (w 0x10a1e7ce7f1bae 0x2f56240848908f2 0x2ba68bcdf70f7d 0x8545d1832b04a2) (w 0xf7c19c80b9016a 0xfc448588710366 0x38dc73e80a307ce 0x20543d68df11272))) (q (q (w 0x174035826f1126 0x17a441a88ad00c6 0x2be01183cf1cfe 0x130449c842f1c6d) (w 0x1ac13780af1d0a 0x8c1e78e7f0bd2 0xfc45508870815f 0x17a40578e8307ce)) (q (w 0x2be1e78e7f0046 0x33b42c3838d0795 0x176427f832b1746 0xf9c4858a710bae) (w 0x1eb461885c90b9a 0x205449c8e371cfa 0x17a441a88ad04de 0x2bdc73542158046)))) (q (q (q (w 0x24e471b84791862 0x8544498e8513c6 0x37c06c80e117aa 0x9bc2f488ad0dfe) (w 0x2bc01183cf1cfe 0x8560d08dda815f 0x17f2057ce7f015e 0x17a446043cf8366)) (q (w 0x393a057c0af0bfb 0x108c082843f022e 0x18cc00486e50ca6 0x23bc49d801f0192) (w 0x2a9438684170cde 0x15b2064c15909e6 0x132c270878f1382 0x10bc6ae84c5021e))) (q (q (w 0x19143174423915a 0x9cc178801f0132 0x24ec65f827704ea 0x1c04186830911de) (w 0x1bec37986b10cde 0x167a04cc159096e 0x172213bc30d0bf2 0x37e44224645884e)) (q (w 0x6ac0d087988dcb 0x1f0a68bcd1715ef 0x13126ebc8410342 0x6843e74df189c2) (w 0x6843684df79096 0xbd42b64df98fc2 0xcac5638c029d03 0xbaa601c4fb11fe))))))))) (q (q (q (q (q (q (q (q (w 0x1a5c53b8e859412 0xfc4354877510f2 0x25ac18583e707fe 0x9bc17a84d1029e) (w 0x1bea743c83d1046 0x37fc25c851b18aa 0xce420483df06fa 0x3dc0c184cb1746)) (q (w 0x1dd40428073079e 0x13bc5608d791a9e 0x22f427f88cb1412 0x233c411826f118a) (w 0x38b4471801110a6 0x36b21e7c83d02b2 0x8844ef85730aee 0x1dd46bb8d570cd6))) (q (q (w 0x277c36c8e5498ab 0xfc404b80950cd6 0x23d45d18dc89b5b 0xe6c62a809b11c2) (w 0x1ed471688bd079e 0x20f46d688791d0e 0x2314411885304de 0x1cc65343cf919e)) (q (w 0x2143ba82211412 0x1a5c49d8d7705d6 0xbbc18586a911ca 0x5646d68879079e) (w 0x226c74387b50fae 0x233c411883d04de 0xf3e05788c510a6 0x1f5c1f880951aa9)))) (q (q (q (w 0xe641ce88791412 0x38b41e78a3b06fa 0x233c411826f11c6 0x39aa1e7c0af10a6) (w 0x226c40a87b501de 0x10cc6ae848101ca 0x38b40888ac70526 0x20f41e7873d11c6)) (q (w 0x233c45e882304de 0x23c21e7c0af10a6 0x13cc07d870d0cde 0x20f443288050192) (w 0x2b2a62ac7d71136 0x12dc19586f3071e 0x11f420b84270672 0x30945e54acb88f2))) (q (q (w 0x120456580fb14fa 0x56402688bd18aa 0x29f644d883d0fae 0x167c17982f11221) (w 0x1ac4488c9df0616 0x2b2e27b870d0e0e 0x2b9e19c838f15cd 0x3ec3798bb71861)) (q (w 0xfc465f8bcb0e02 0x1aa4488866a976f 0x9bc411491191ca 0x2ede5db8878984b) (w 0x1f5c5db845f14f9 0x226c2f68e2d00c6 0xf3c0a1885311c6 0x29f605788c5119e))))) (q (q (q (q (w 0x21e455088e11715 0x9bc6ab8dad0eea 0x231445e88231412 0x1f5c41e806300d6) (w 0x226c71684ff09de 0x233c42983cf11c6 0x12046a14b8b815e 0x2444565842711e2)) (q (w 0x23842c383e70656 0x219440285731542 0x18c03588bd1176 0x25a565c83d00d2) (w 0x2b2c43c83f11222 0x22ec432880504de 0x208c3eb889b107a 0x13342678e2d1716))) (q (q (w 0x238c462889b14fa 0x2bc4678853079e 0x392c1378a009223 0x20f43da82f51046) (w 0x280642987d7119e 0x284c70680fb14e1 0x38b4354842f11ca 0x233c45e826f0616)) (q (w 0x1f5c41187b505ea 0x20f4471891102c6 0xf3c057885300d6 0x13fc2e68e2c9223) (w 0x39ac5028c0294fb 0x29f45fc82311c5a 0x30c406f88bd1746 0x11e40b3847f06d2)))) (q (q (q (w 0x1cf447180d901c2 0x29f61e780af1222 0x30c41cb83691425 0x238c23c8a0108fe) (w 0x3640708a7d02c2 0x2bc45e89110e7a 0x6843eb43cf879e 0x2bc42983cf1223)) (q (w 0xc842258cf8879f 0x1b460b4a018876 0x28065008c3094fb 0x1df43dcc7b90655) (w 0x376c4b888711416 0x17a427788bf115a 0x8c471877d9c5e 0x13fc71685b1079e))) (q (q (w 0x3246ee870c9597 0x252c3dc4b8b89e6 0x16f45e48b19176f 0x1eb42eb8bf91c52) (w 0x22b426584d1123e 0x109c5e28bb69807 0x23a40878bd508fa 0x376c6018b8b0902)) (q (w 0x1fdc42e88ad0b02 0x38bc49c85e90bd6 0x2b2c71685b1009a 0x91c6874bb7879e) (w 0x2b2c2808e291422 0x7145084bd5879e 0x100c2ab4c038392 0x272447f84a10b06)))))) (q (q (q (q (q (w 0x44460bce6b1862 0x300c4718433158e 0x2edc1e78acb17aa 0xc9c1dd85569597) (w 0xc9e4f083dd063e 0x224a56cc37d15b1 0x2b2e5658bb78bd2 0x2f5650882471c51)) (q (w 0x4f262ac6191b4d 0x212a653c36906da 0x38b449c85e90846 0x282c1ee44239596) (w 0x23de47b870c9597 0xc0a653cca706a1 0x3842e64cf98552 0x1df41e74d4381be))) (q (q (w 0x8c47184ff0b62 0x376a3bece2d176e 0x13cc386866f030e 0x369c2f488e89b4f) (w 0x137452080fb021e 0x71c03584c10996 0x238c2178c351392 0x13fc3be8d430286)) (q (w 0x255a3bec4231c5a 0x108c601806b00d2 0x2b1a474c77d079e 0x23a406c80e1182e) (w 0x1df41e7842311c6 0x6bc3a944239c5a 0x27dc3e147538362 0x102c53b477d8fa2)))) (q (q (q (w 0x108e56f842291d3 0x21224abc44b0655 0x363a56fc7cd0342 0x8844db4c178816) (w 0x9b46bc894d1196 0x1f5c0ac81a1010e 0xf8457383e2936f 0x1dd4205809b11d2)) (q (w 0x20f444d88bd136e 0x9b41f989b291d3 0x33a4d9c0950342 0x12ec11e82690536) (w 0xe044a182eb147e 0x56445d88cb1412 0x33e4118095107a 0x14742b9837d0ffd))) (q (q (w 0x25412f82610442 0x2f1c5c08e0e8537 0x294c14d82651036 0x26cc3ba80cf0ab6) (w 0x19ac4ba89ab0d16 0x23a443c80970cce 0x226c471883d02b2 0x231445e83cf0b2e)) (q (w 0x1cf442987d70342 0x38b42d884231046 0x14740a487fe819f 0x2546f886170f6a) (w 0xe6407d8a0910f2 0x28ec6ae837d073a 0x208c45e88e3085e 0x38b4067883d118a))))) (q (q (q (q (w 0x1cf442987d70342 0x282c3dc40cf8846 0x2b1c0728a7108ae 0xf3c47184330222) (w 0x33c7168293117a 0x44461840e58846 0x38b407288e30866 0x4446ae40cf819e)) (q (w 0xe5c60d8a6a81cb 0x208e1148c448537 0x34620843b1495 0x14b410d82c691d3) (w 0x19124d9cc4b0b86 0x19c1f146458bae 0xa3e14785ca936f 0x17322e5c0f70305))) (q (q (w 0x1302529c2930866 0x143c2d34ae78726 0x4446194c318a1a 0xe6455084c69867) (w 0x24ac137897c988b 0x279e71c89e692fb 0x2ccc5f081c91895 0x2b9c5414b33868a)) (q (w 0x2f862b5852c95cf 0x369e2a18d8f867e 0x2cca6d6c0fb1539 0x372648c864f0736) (w 0x377632783b90e15 0x3836192842b1505 0x383e3b881ad0f25 0x234a71cc00b0749)))) (q (q (q (w 0x15045fe4c4f989e 0x2f5e1cb8bd69c97 0x3da72ac8b50655 0xaac07c4e6b81ae) (w 0xe7a07cc139027e 0xbc23e439f8772 0x56425b4e878066 0x21e42f488709d13)) (q (w 0x23bc37a8e889d17 0x3a3e1148d4e9d1b 0x21326ebcdd710d5 0x2112748c8a30342) (w 0x6c43b14e938342 0x1f1a74ac86b1082 0x3a443e84e939d26 0xe046a48d709d23))) (q (q (w 0x1f1c0c987a89d2f 0x30ee61d88449d33 0x375644b8dd50fa5 0x33d274bc2291d2d) (w 0x2cd425a4cf58a16 0xe041148bf10ace 0x2cd63a886f30d2e 0x1da274dc5d515fd)) (q (w 0x6b63a9878b035a 0x24ea3a9c6f513ed 0x1bec37c866f1912 0x36c237cc1591d12) (w 0x36c613280230452 0x2ada74ece931119 0x1d324b7c3f312de 0x8b4744474d877e))))))) (q (q (q (q (q (q (w 0x1bd404b422d82b2 0xf142ab4e9f93ee 0x27245a04ea1877e 0x39fe73f88529683) (w 0x2952050c0a100dd 0xf1c5704a559ada 0x147c2e24ea3877e 0x14142e345c58c12)) (q (w 0x37fc37d84f90c76 0x14160ac838113ee 0x11da6ffc0950045 0x3a4c52e45c58b8a) (w 0x1204265823904ca 0x8c42b94ea5908a 0x2e5e5cb87d09d4f 0x3aa643483f1112d))) (q (q (w 0x2c5a6eacdd5118d 0xbaa551c1a11546 0x68c1698229140e 0x1e943c2887305ea) (w 0x281e420887917f6 0x270417a85e90f69 0x281e5038022962f 0x35244fb80970fa1)) (q (w 0x21a474687c29d57 0x398e73188be9d5b 0x226a757c341126d 0xbd46b84bb7976e) (w 0x1eac69e8229029e 0x20ac4274eb19146 0x1be2415c84d0f42 0x43c0118479082e)))) (q (q (q (w 0x1f0c6eb82f5140e 0x8a503c8410f4a 0x5ca759c8471d62 0xbd41848e19023e) (w 0x328c358866f0cc6 0x352425b8aa50df6 0x184c1df85a6823f 0x17342e484e70a3e)) (q (w 0x11e423b82c10c8a 0x1efc4b8884c8cc7 0x8c3318417023e 0x281c75985130b62) (w 0x2b04661411f8996 0x99404b851f0f76 0x261433786d90b4e 0x1bdc1df83c50e9a))) (q (q (w 0x113425b84e70df6 0x198c011847d082e 0x3acc6a4811f021e 0x3acc68b84cb140e) (w 0x1134331411f8996 0x1d9c6d8881b09ce 0x6ac17a8d3712de 0x1ea444688950f8e)) (q (w 0x132c08f8869108a 0xc7c1df87b8823f 0x47c27f84ef09ce 0x17ec04c411f92fe) (w 0x13420b80c90df2 0x2b1c08787e708f2 0x15b4745878517ee 0x1f0c6eb887505ea))))) (q (q (q (q (w 0x1f9442088790f4a 0x117c435886d10aa 0x3a043c840998b62 0x1bcc4fb87af1196) (w 0xc22064c8ed0e02 0x1ec446782f50bf6 0x1bcc3588701197e 0x105c25b8aa50df6)) (q (w 0x20ac064810f08f2 0x1f22064cd491d66 0x345c42387ab0326 0x15b406480988adb) (w 0x32613780228133 0x223444b83f112d6 0x26443488450f52 0x3a2a04cc4cb023e))) (q (q (w 0x47e4378ba31b4e 0x198e6d38c311745 0x17a43c8c9710045 0x1eee45488a30f92) (w 0x19bc3798097172d 0xf9c27a870d0e02 0x132c5a08663082e 0x3a7a415c4e309ca)) (q (w 0x20ac6ed8e6302b2 0x16c426587bb0046 0x228208fc099023e 0x2e8c2f4840f0cc6) (w 0x33a3ddc89f1152 0xcfc1a0813902f2 0x43c5d1847d008e 0x31ec3dd8e6f15be)))) (q (q (q (w 0x47e04c811f031e 0xcfc0bcc56b14fd 0x2e8c2f488930cc6 0x26408f88911136) (w 0x2e8c7288d3e823f 0x227c43588a30f92 0x39445d146638996 0x1eee265886f1d5a)) (q (w 0x3952415ce89172d 0x23b465f810f177e 0x1eec41586f30e02 0x138c5a084170cc6) (w 0x2302331c4cb09ca 0x23742f488a111b6 0x1bdc23e86d9065a 0xe0469f89f701f6))) (q (q (w 0x3a2c6ed8e6302b2 0x1e2a331c4cb0cc6 0x2e8c0cc833f1776 0x1eee44f88470f92) (w 0x2b7c7378bbd1745 0x68434847bb8f76 0x1eec46ecddb1cfe 0x26608f80990cc6)) (q (w 0x1ac44ef80c904ed 0xfc465f870d0e0e 0x211444688971d26 0x47c04c88691136) (w 0x17f446740998996 0x3bc0848138823f 0x11f407d8e8c8bfb 0x2d0419f8663882e)))))) (q (q (q (q (q (w 0xf14277832b0686 0x132c5c984fd0a1e 0x1be637c80228687 0xd0c3ddc5e91141) (w 0x139a1a1c0991152 0x2e4c27e83c509de 0x8445608d4691db 0xcfc2c4870511fa)) (q (w 0x22324b7cb9309fa 0xc7c60f43438686 0x376c58b86f893ef 0x2b9420b8bb71cfe) (w 0x26426588ed13ee 0xcfc2b587048df3 0x2e4c27e850f1746 0x2d0672e88bc940f))) (q (q (w 0x16045e48bc50cc5 0x2e5e0898bc08cc7 0xf3c21186631135 0x376c5a08ba3172e) (w 0x26426586f9140e 0x23b434843438686 0x25bc3dd46638132 0x198c44f88a91746)) (q (w 0x345c1a146638132 0x2b7c5d146f98cc6 0x1d140238ce892df 0x39bc47e8211056a) (w 0x162430985c718f6 0x2e4c27e833f0a5e 0x39fa309c323031e 0x1be44b78613042a)))) (q (q (q (w 0x26604c83430cc6 0x2fdc75180a103a9 0x253c16f83c7036a 0x7ac1548303049a) (w 0x1714219844d09ce 0x1744304890f073e 0x1f42050c09902ce 0x34ec3e387c31d2e)) (q (w 0x8c126802918ee 0xbbc16f8303036a 0xa1415183bf078e 0x13bc2e384e703d6) (w 0x243c26580a109fe 0x2644fb85d114de 0xadc2e340a18ada 0x2e8c2a38c5f09fe))) (q (q (w 0x18246b6890f0142 0x2be2050c0990ba2 0xaa458842158ba2 0x17444fb81eb06ee) (w 0xa8e226890f1ada 0x317a1a1cb4f0045 0x332c1518ba30576 0x35b448780a1042a)) (q (w 0x26604c85d10c12 0x223443585050f91 0x352417440a19146 0x32145cf8af0842b) (w 0xe041e8815d02b6 0x1edc3e8877d0bd2 0xfc441583130fae 0x576758884682b7))))) (q (q (q (q (w 0x2e2a151cded1081 0x12e43f28d3900a6 0x19bc3798eab0efa 0x2a9438687010626) (w 0x5742b68d4909e6 0x8c24085b10996 0x3a820aec45f0132 0x3a921cfc9f711da)) (q (w 0x211444687a905ea 0x237c273839f02ba 0xf1e04c845312fe 0x2ed45be85bd0141) (w 0x2e8c2f488a10046 0xf1c265889f1152 0x24ec0298aa28143 0x1f9442087c31716))) (q (q (w 0x19bc2d8845f10aa 0x2df2029c4f30e1a 0x20ac6ed84b9882e 0x19bc3798053012e) (w 0x39bc279870d0e02 0x12042658ba311fe 0x1f32029c02309ca 0x144443788b10a0a)) (q (w 0x132c050802300a6 0x2e02029c3c70132 0x1d4466340a199ea 0x8c27c85770a0b) (w 0x13cc5da8a2b0e02 0x2e8c47f8c3b176e 0x2244446889511be 0xf1c27280a100a6)))) (q (q (q (w 0x14e04c84810996 0x1ebc463826f1029 0x24c442740a1909a 0x167c2fc87b4878f) (w 0x8c137896b060e 0x1c3438386b113be 0x3a2c58b83f109e2 0x23b43488e7f023e)) (q (w 0x14c24084cb02ba 0x3245c8415d8132 0x211444687a9112e 0x26424084cb02ba) (w 0x6644b8415d80a6 0x228c2f480230f92 0x22a43c5886b0b62 0xc1c66487ba860f))) (q (q (w 0x22a44238ba311fe 0x5742728099113e 0x13cc4b38022860f 0x21d43c281af05a6) (w 0x37522e2c84110f2 0x269c379809702b6 0x13cc38687010cde 0x56e265845f1c2e)) (q (w 0x213c1c08c87150d 0x1714011815b109a 0x120426584ad06a6 0x11bc4f3415b88a6) (w 0x23fc28589c91682 0x1394029809902b6 0x376a0adc30702ba 0x1c0420b86f31d12)))))))) (q (q (q (q (q (q (w 0xfc408984f11482 0x332408f8e8b079e 0x120426584ad0646 0x2e4c5a044ad88a6) (w 0x56c25688ff0a1e 0x13940298099060e 0xb4c1a1415b82ba 0x23fc61d8789060f)) (q (w 0x226c422888d112e 0x13940ad889110d2 0x264265805302ba 0x56e114802280a7) (w 0x1eac69e814f1ae2 0x93411c415d9146 0x13fc4d082a50606 0xefc2e881eb0fb6))) (q (q (w 0x14c22984e7078a 0x2fec17543438132 0x1c34380863b166a 0xfc470944ad8452) (w 0xa8e27984f10546 0x12da050c4ad0141 0x18ec6a48215167e 0x85638086f30e1a)) (q (w 0xd0c15180a10045 0xbbc0ae84a30902 0x14c2e8845303d6 0x1e72050c4cb0132) (w 0xefc11c415d829e 0x69452e826509ce 0x223426584810f52 0x174422981eb05de)))) (q (q (q (w 0x26402984a30f12 0x32444b4343908a 0xd0e4228a5d0686 0x7ac17784810996) (w 0x1ea40d285d108a6 0x28444684a30f12 0x1bea050c09900a6 0xbbc25a88491af6)) (q (w 0x263c20b82c90702 0x27244ec88b10f1a 0x2e8c44f889110de 0x127c25184cb0142) (w 0x1a72050c09900a6 0xa9417585c9199e 0x15cc4f28d470442 0xbbc2e889550a9e))) (q (q (w 0x14d41b244ad829e 0x47435f83ef065e 0x229418583091842 0x5cc07480eb095a) (w 0x68c3ce86a90cbe 0x1eac4508847029e 0x216c3f8886b0f16 0x128c2e88481113a)) (q (w 0x8b40d340e985de 0x88415285c9082e 0x15bc2b989e51a22 0xbbc2e889550a9e) (w 0x3ac10a82a281d7 0x128c2e8848101d2 0x12041a140e985de 0x1e243d481a505de))))) (q (q (q (q (w 0xee4074888d0946 0x139c1d483bf078a 0x23b42e8845303d6 0x26402984cb0142) (w 0x139467a8ba281d3 0x14c24f80a101d2 0x1d4c0c440538132 0x9e413d8c8a8133)) (q (w 0xe041f888c68143 0x24a074c3d707aa 0x114c572409384de 0x381454740eb889a) (w 0x1c2208ec8290f7a 0x184c47e88390a62 0x332419f8bc30aee 0x2e8c41484cb1726))) (q (q (w 0x21320a7c0531066 0x1aaa0b9c7a116c2 0x14cc04941a58cae 0x85648888a88127) (w 0x389a116c5a30fa1 0x47401142a39a22 0x20dc416879f105e 0x369c211411d80a6)) (q (w 0x12e4569432f972e 0x12042508e731c5e 0xcbe417883d065e 0x13d419f8bbb1ce5) (w 0x2e1c5cb87010846 0xc1a1a1c3f1107a 0xd0c250877f1ce6 0x209441e832f1072)))) (q (q (q (w 0x2e8c41b8381105e 0x20cc4168829023a 0x20e2183c0530996 0x3ac273839f0126) (w 0x27dc47681ab106a 0xc1c2658023105e 0x209441e88291066 0x38ba049c0530f3e)) (q (w 0xc1c049882f029e 0xadc4d0409380a6 0x18242a38c5f09fe 0x13945d18bf3121e) (w 0x20cc04985d1023a 0x8844fe411d80a6 0x1d342b982651c0a 0x9bc234414f8772))) (q (q (w 0x18640a7883914aa 0x3ac0f584e705de 0x20bc4fb88ed0356 0x20942e884cb0f3e) (w 0x24c08e802300a6 0x29b42768c8a829f 0x13946ce8ba317e6 0x4740a788330ba2)) (q (w 0x309a029c09300a6 0x24e0298ae501d6 0x280a075c58f053d 0xe0438f411d8fea) (w 0x16146ec85aa829f 0x20dc5b0879e83d7 0x352a183c82d1052 0x2cda197c18711de)))))) (q (q (q (q (q (w 0xd0e2cf859d0486 0x2cca1b2c0870315 0x193c202809b17e6 0x2d541ea439f947a) (w 0x12b6039817c88d3 0x1afa25cc5dd15fd 0x3552276c491092a 0x3992278c3810452)) (q (w 0xa7a299c26500ba 0x357c01145a38b1a 0x11b420c83888b8b 0x1afc2cd84850abe) (w 0xf5c1f783eb0a7e 0x7b4000833307aa 0x18bc369871b0cfa 0x1b6412f82370c6a))) (q (q (w 0xa7437489df0d16 0x2714334866b03fa 0x4044838d6512be 0x2622000c26f012a) (w 0xc3412181fd053a 0x1aa42cd82610616 0x19ac47289df0d16 0xb3c31a433384de)) (q (w 0x257c4e2829d05f6 0x1ffc02c894c85f7 0x11f40a38633065a 0xbec07d80ff01fa) (w 0x239c0c44059812a 0xbee0a48c3d028f 0xf8a1f7c96d07a9 0x11a40c544198136)))) (q (q (q (w 0x622234c8e5134e 0x1aa4472869704b6 0x1ecc4e181490612 0x1f54410883b10a2) (w 0x2544d6887684b7 0x27442794485810a 0x1aa438085ff0612 0x229c33488e50e8e)) (q (w 0x10941dd832a8abf 0x3ec44c8a4d17da 0x6240c5893b0286 0x1e5424b855f0bf3) (w 0x229c45c825b0366 0x1f5441d8851031e 0x331c6e688c88abf 0x5240c486671446))) (q (q (w 0x6cc35987b30382 0xb4c16687951012 0x144c1a684850abe 0x200445b8e2d11a2) (w 0x15dc3ea883b031e 0x23342d685310b56 0x157e428882104de 0x160c52c8bf319cd)) (q (w 0x88411488c91902 0xa5c07145ff9172 0x22640f482c7149a 0x50c062815501f6) (w 0x6240c5893b03ce 0x1a74345863904c6 0xc142ff8c230d36 0x218c45b88b90592))))) (q (q (q (q (w 0x99c13487d51076 0x2144410826f119a 0xc1645c85f883d3 0xc2417788190d8d) (w 0x96c18288e50d52 0x1f5441d88b903d2 0x2144410826f119a 0xb6414682c683d3)) (q (w 0x1ec3878a590222 0x6cc48980b71ce2 0x43c2ed860c860b 0xcac18281b505be) (w 0x2e9c1dd86cb17e6 0x25443b83e307c2 0x140446181e9010a 0x157c2a0854d0a9e))) (q (q (w 0x9bc46685ab0b5a 0x22e442888210faa 0x95c52c4305831e 0x183416c82df1516) (w 0x95e23c847d089e 0x21422afc58f14b1 0x1ec0da45db84de 0x1a642cf45f9816e)) (q (w 0x17fe0c3866b13be 0xf844f483990e1d 0xed41058b588c27 0x16742cf80ab09ea) (w 0x23944ef86490e02 0xffc0cf818b0cd6 0x67c0438022833f 0x218c45b877311ae)))) (q (q (q (w 0xb7c65088cd114e 0x37fc43b420b9106 0x289422c89be8c33 0x1014204832b0c1a) (w 0x116644188b90c26 0x5642ed84e90bfd 0x20ec41081a108c2 0x233423288a710a2)) (q (w 0x220c66682df1942 0x226428a848108be 0xb7c64b870f08b2 0x120c232820b1106) (w 0x229c2438515199a 0x1f5422f85f10bd6 0x684428420b8902 0xfdc1a14459914e))) (q (q (w 0x24ac1008007053a 0x20842ed89cb0666 0x23944ef86a90b8a 0x200445b818b0cd6) (w 0x116416f8ca1119a 0x1862199c8a710a2 0x120419980850416 0x121c2f585f10faa)) (w 0x119445384830916 0x1454666845f1106 0x417 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10962522410937311685190587548499393725944396242969),(1,4036862325767564787853464871448045751810342926),(3,36271648864107700828045351),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(14,16174653470),(17,46),(20,515043509127709532471063355532),(26,116009685147786),(31,1188999232510689289),(33,1753174),(37,5050852365374812762992500056113287),(40,3367548648892260790728930442054176270729756678),(41,1094496220117393614),(44,306069867539759920400868604651767334808515882357334041),(60,72846488535441069550313617),(64,136904701452441),(65,544755278406032920444406988938),(69,23878683284360327426474001),(73,69521389070625237620080840),(75,86441553765684210439553055),(76,264946977058585738679398121486),(80,1085466478122246202),(81,1094492921246490777),(87,9150666050923337293921),(88,91282533384915406173888526),(97,111610900471954),(100,7583834161),(103,1117019161760940129),(105,8117414157133615882380),(113,133055068405939),(114,8966144560948835467411),(116,827016490425324027076103684110),(117,1121528813869990061),(118,132505111339181),(120,73751411801025943633633427),(124,534854175943384603354314457224),(140,1072082975572320985181528924174),(142,9187573055922724569288),(143,136355549855856),(153,53199119357155448965939336),(154,10470162465),(155,55616380669045303061651592),(157,75263491412736369298186390),(163,1445673074652561422),(165,981870484566302747),(166,2312407645893552182416986398081030),(167,267427390608980068933149515790),(173,7181131819),(174,1022612225890252600466699935773),(179,14631010459),(180,7822338331537795268742),(185,4746470112355399432226868566417422),(186,212523165492200682788326650029407069528578917757329434),(188,8523368657784852259014),(200,86447125308448151752818735),(203,24846642993039092099235815724867576661325478240270),(207,10962522410937311888027064798834579180206770233358),(210,2629913),(211,136905372303390),(212,7674777890846378377350),(214,83572547919905),(223,5821333838919515698717910129434638),(224,194621209362531),(225,91819019944070),(226,94018043199622),(227,98416089710726),(228,124804368777350),(232,14905419600110310195234),(233,92918531571846),(234,95117554827398),(235,99515601338502),(242,16242262243),(244,2776772209931205781627056866169536616144830478),(245,1085496716772851885),(246,1324114368224616454),(251,126455112851590),(253,1360215733547810830),(259,132506923532469),(261,1089951381823627351),(263,1121523315976634537),(266,136347495440417),(267,1049464069583937707),(268,8412701704141745504456),(269,131957033476281),(271,133605831172243),(277,75264192600716640591208646),(278,1053962164874338334),(280,11544125578),(281,15704875146),(284,1085489020795486384),(287,1094503917571096746),(293,1067478468093370536),(297,571997215260455925765106925736),(299,22747317943754776228126317235387019288720910172274),(301,8928926755893214060576),(309,109411771653779054783848495),(315,911220587444230069240163860512),(320,16107577488),(321,2744635),(325,1378164161628233746),(327,1094498968560877749),(328,8966104026902922125513),(330,133052988022930),(333,71032804604059206840533146),(335,1121528814205984944),(337,9187573048773214306472),(351,1085487371528036553),(369,75263602025642968384438417),(380,9187564043225576104141),(381,160950038533970314825782403086),(386,599227966451566596087325016113),(387,4746623651377054813670966399590414),(396,130306826453197),(398,14794739153262386675778),(403,614091105900292572028834799814),(407,10552240221733660123158),(409,186346028528336880961815457186350074122614645081686030),(410,12027736546106405347334),(411,12027736550504451858438),(417,500915584819723041118006952914951292125218),(422,1085494517279621265),(426,63169953139549035506647062),(434,10551749296938616537105),(437,1094502817254269082),(442,1049458024551973016),(443,1026942225236975816),(445,65289669010057027776749704),(449,9187573053174482428104),(450,15052948530999511834634),(451,13577312604388663779376),(452,12175328519691929477130),(463,616563963442885807079053992070),(464,119860391796882),(471,9187559541273404022956),(473,71032915230475503820652686),(483,1080949679992578107),(487,1117024664419352673),(488,12322906976431257542726),(493,544759813907237043329574289551),(503,1364634672860545038),(506,927820695659610193),(524,936862535235281035),(527,2028466291749516060052333485178886),(528,134155251327164),(529,1117019160418656353),(532,7969808679346547925128),(545,70124486732194071539032209),(547,8412683685340961161351),(560,29319845736439718850330655),(563,34155991763780352531103776),(564,1022603762376443580140264611854),(573,1094504467595583690),(578,599232802413243560978932817935),(582,136353804386393),(596,1062974870412394684),(598,66496823744058005491163275),(600,136905574113449),(604,1121528813870317781),(607,9187577556774378307793),(609,68916852369334729495330955),(619,247616118703174372530829410332),(621,1026942225773822109),(629,72846340947973834312122568),(630,123314123386405014953541657),(631,133605831139541),(632,264946674421302480245042307086),(637,118211795427475),(639,15705358563),(640,16242229475),(641,1090000867430719627),(642,15237497052474294886447),(650,16644980823),(665,3407841001077535926276414782881841),(668,127558852329543),(669,1040445877024596103),(671,13282196222757367775272),(677,12684976266),(680,1085481872895901865),(681,75264598406561664846864536),(682,1080992019110232232),(683,74962293209726508034818248),(684,1117024664621220008),(686,101166211055667),(687,8929309629489828135026),(693,118761685827751),(694,1277985),(702,32947139713123221101887532),(703,1639371844329504812),(709,1058466322915647630),(712,1121528812594897041),(714,1085494517682217105),(716,1825580289944514897476308764278790),(721,1121528813870227632),(727,136905037152437),(733,10883876259756947619846),(738,1441214007528095776),(741,4462655056206179551408873255616652),(743,75264192600716640591208649),(749,1089933789570146351),(753,1103507266723184821),(754,1117027414004367540),(761,1751966233396035670),(764,515036255462079850657849917576),(766,65289927079803932852248712),(767,41376602824875984868061863964475342870),(770,9187505488183344824504),(777,599232802560817564702544609394),(779,14206428078128464511811598),(785,134155184078957),(787,14351864145614343323654),(788,8486466158039661658246),(789,14499438098204019736582),(790,1010189298781407367250458460177),(791,14315123789751604543522),(792,14942159955973048975366),(793,15089733908562725388294),(794,15089887040847405711394),(795,3023169),(796,3514655),(797,3547451),(800,3318025),(801,3350797),(802,133605092925618),(803,247606446115881701997610811420),(804,3481873),(805,3514641),(806,3547409),(807,1040449725382910154),(808,3186967),(811,3449113),(812,3547417),(813,2398346971400487747601),(816,3416349),(818,3023135),(822,1121528812326559913),(823,3547423),(824,14499591230488700059682),(825,14647165183078376472610),(826,14794739135668052885538),(827,14499591248083033849922),(828,2434171433598455653919885563068482),(829,1445681871819456526),(830,3186983),(831,136353803870266),(833,3350823),(834,1040450275608486041),(835,2629935),(837,3481903),(839,34155991687194967395319822),(843,3383611),(844,136903694680169),(847,129207784136843),(850,3350845),(851,80273610948675),(856,3547457),(857,3187043),(858,2028448957264014187361744988487686),(859,1819520227806593110),(860,14647165200672710262850),(861,1837534626316075094),(862,14942313105852063088706),(863,15052993570294320398402),(864,3187015),(865,9187573048775831920855),(866,3318087),(868,125358554284109),(870,3318091),(871,1121528813870096557),(872,80273610948638),(874,1044962121573015718),(876,3481935),(877,3514703),(880,1085494517682217095),(881,9187564037178396377293),(882,981870487184056384),(883,3383639),(884,3449175),(889,3383643),(890,2842911),(894,1085496717980950733),(895,1035908187906162790),(897,8892393620597372199057),(898,127008761258150),(901,70730683825120790760251596),(903,1089951383434608754),(904,127558852591785),(905,689133765914607712),(910,129207784661197),(911,32644945066125572801159182),(913,1562807901146923050),(919,1080944184179867760),(921,16376365117),(922,702641815480746012),(925,134156593365165),(926,1116972981198831736),(927,1053922586415644778),(928,3579064710499651502097),(929,1117024664621359281),(930,1026919683100868776),(932,11806208973589243494429),(933,16376365229),(935,34156139261156903793066016),(936,3383659),(940,282270278151781429998077952006),(946,136353804320784),(957,684627416971264024),(963,1080977169931051089),(968,282282671486287056044931940383),(971,1116976276310319127),(973,8486488679886492393677),(974,8377239354492949303023205873852442),(979,126458199769116),(988,74962293182703809685225672),(994,14362239006),(1004,1445708812606111776),(1005,1121528814205984976),(1007,80273610948666),(1008,80273610948672),(1009,3579078226246335963158),(1011,927821796849270862),(1012,9187577548526832779416),(1013,1117010367413059752),(1015,981864992377716826),(1017,80273610948704),(1018,1876188),(1020,133605831123122),(1021,24181431311140196295327758),(1023,23879015370781403396653070),(1025,972895730904776839),(1027,123615100291544634567647238),(1028,117269494144196338226946082),(1032,1121528812259319953),(1033,122407096840658888262115334),(1034,29319808829428677921341469),(1035,11806208973589042167833),(1037,132504909906065),(1038,2974049),(1039,122105197422654854925770786),(1041,2170378777931900061016850704842769),(1075,136353804828750),(1085,136354073329754),(1087,1000285777286411091199117246489),(1089,16242229462),(1090,10551893420373096783894),(1093,16644980950),(1129,1094495120471548102),(1130,1639370194860736556),(1132,9664602161),(1133,12322934001327489499206),(1134,16644882465),(1135,125359158403281),(1136,113813011112078),(1137,16644882646),(1138,3383583),(1139,2629919),(1140,8929206034605582499975),(1141,101716705247376),(1143,10551947470165694996502),(1144,86447346669357241903620118),(1145,94017909022854),(1146,1058459725644046478),(1147,1589867979603378208),(1148,1292568830941724704),(1149,52782665293851),(1151,1026940026482163865),(1152,3383599),(1153,12986944725439260139551),(1154,1035947767907999771),(1156,13023757126250176700438),(1157,8855473062466563088465),(1158,1080943081916342302),(1159,136905506881720),(1161,1121515067826962569),(1162,1058466873409683663),(1163,74962256293719262832951494),(1164,972895730972352647),(1165,1026940026280878283),(1166,8412692696942356586638),(1167,134156593750236),(1168,1026937277300465809),(1169,8412670174545636294795),(1170,111526358554691710335696904),(1171,8966203116540420317386),(1172,71635164107590728847581198),(1173,11806425149669892284448),(1174,8855419025868775497821),(1175,2482463),(1177,114363101986887),(1178,792347517355601883927392223264),(1179,8412683683694915035271),(1180,15436791929),(1181,10551947470165694996494),(1182,86441775180659589822799886),(1183,1026919682631098536),(1184,1080956830509564006),(1185,11142315338119512449038),(1186,119857236893723),(1187,9664208929),(1188,118211527385238),(1189,72846267160992591470190726),(1190,14508844018487257410519054),(1192,1445688469694529562),(1193,136903694655641),(1194,132506923630800),(1195,1026940026213728456),(1196,8523422700980246069390),(1197,1121523864993988761),(1198,136905506832562),(1199,19647258394216945615552526),(1200,1121530463808848073),(1201,9187573047676253159636),(1202,3514721),(1204,1445708812874547232),(1205,29319845686888028321480733),(1206,2744623),(1208,2312459644815663563120083462258719),(1209,133605831155925),(1210,3416379),(1211,2580767),(1212,68916852360328629752225946),(1213,136905574121529),(1214,34154552733070276633559054),(1216,1094503917571219669),(1217,136905573728361),(1218,3547439),(1219,125359158419656),(1221,16644751456),(1222,14315123807345938333762),(1223,1876156),(1224,16644751418),(1225,16644751390),(1226,16309330098),(1227,1589797059895279630),(1228,564549020739889268130908872841),(1229,132506722107597),(1230,16644980800),(1231,16242098240),(1232,136905506963634),(1233,1094504467595583658),(1234,19647258394225192422604814),(1235,3383631),(1236,2892111),(1237,3416411),(1239,136905507012824),(1240,2744607),(1241,40380168722265586348964992461672071318),(1242,981904030141407378),(1243,936862535571259531),(1244,111610095067270),(1245,936862535235272838),(1246,16644874454),(1247,990912328639307915),(1248,1035913683047817277),(1249,1089956879381569597),(1250,19647110820264355939139598),(1251,8892393620048891740359),(1253,14508844000472858901004302),(1254,923333041904107668),(1255,596757225119548087985425981574),(1257,132505111175335),(1258,16242098279),(1259,126454307012635),(1260,16711983288),(1261,132505715417264),(1262,8855414550312466382990),(1263,3481969),(1264,8634058125577939419334),(1265,120960977551507),(1266,129206173802669),(1267,9150666051479267909830),(1268,1040445877024571527),(1269,11806208971939372072977),(1270,19647110820272602746191886),(1271,34156139369243293977493518),(1272,109416679050661412314103857),(1273,15839494205),(1274,9187568547372878684306),(1276,11142315338119445266446),(1277,1855586954687938592),(1278,19647258394225192691040270),(1279,936862532081139847),(1280,599232500292500697545736077446),(1282,129206509478058),(1284,136355146301483),(1285,1085492868750647503),(1286,1058466322848465038),(1287,129207784038539),(1288,132506923581610),(1289,1026941125658230984),(1290,9150688575523980214422),(1291,14765433011),(1292,11806461196059701379097),(1293,3481963),(1294,32644945066126123295170586),(1295,15839494325),(1296,1445717610041507888),(1297,3416427),(1299,1085481323139809415),(1300,14765490285),(1302,9150688575525389566132),(1303,1058466323049865370),(1304,136903963353276),(1305,8892357563211104788625),(1306,131951059542065),(1307,1080943079768596527),(1308,1040445877025054862),(1309,1094495120404332698),(1310,1040449725315760270),(1311,94904624852840169098043423),(1312,8412710711340798935190),(1313,8412710711340798976150),(1314,1085485721589465289),(1315,125358889902268),(1316,103915929870492),(1317,968389382498336903),(1318,8412701704141543784598),(1319,1026940026280837319),(1320,58828167438379),(1321,133605831139475),(1322,9187577558973267247304),(1323,15839469781),(1324,1089970077414260850),(1325,119310837670039),(1326,29319845722916825407553568),(1327,12987016787981636993041),(1328,932353984919879819),(1329,134155184021661),(1330,1094495120471548054),(1331,129207314784410),(1332,1099010266179010764),(1333,1058466322915647686),(1335,136905573990569),(1336,118211594494102),(1337,11806979177636813996064),(1338,1292595222710714416),(1339,1058460275534078091),(1340,120410617782426),(1341,10551929440923711389721),(1342,114363102224523),(1343,127007620407462),(1344,1099011915513651410),(1345,8634067138824709456076),(1346,1585388571379564576),(1348,70730204160228680669446282),(1350,1121528813870252208),(1352,1292586425275514912),(1353,29319698112917294823981070),(1354,9187573055923462799573),(1355,10551803340134145040406),(1356,1121531012893655225),(1357,564565645462391544464620978314),(1358,1040449725517127830),(1359,936862535235461264),(1360,114363102093451),(1361,240188176272918688670088126495),(1362,29319845736440270149648410),(1363,1121528814138753193),(1364,129207784562893),(1365,111225344855148633803726895),(1366,29319698112943136233275424),(1367,29319698112917294823981078),(1368,13577312604388730871887),(1369,132506655146153),(1370,1099008064873668765),(1371,10551893412126692425745),(1372,12987052816778052313120),(1373,75264598474123358187970760),(1374,126455716831366),(1375,9003105606939157643476),(1376,16309305525),(1377,118761685926067),(1378,62871706699349633019265160),(1379,133605160050835),(1380,127008023134343),(1381,8892357580805170086086),(1382,1026942225639629000),(1383,9187577559523492823249),(1384,1589821252104241226),(1386,133606502260949),(1387,118761685926023),(1388,113812741693515),(1389,114363102478471),(1390,968389382498762887),(1391,15368724513),(1392,70427603630808318149271692),(1393,9187573055923731357912),(1394,8486475169637500305608),(1395,8634067138824709456011),(1396,240187873930747283524966146070),(1397,14765400237),(1398,279807093454708262015361998880),(1399,1117024664621293736),(1401,1044962122311327951),(1402,1058460275534569670),(1403,85768417058849),(1405,136904701657257),(1406,136905506963637),(1407,1121530463808970968),(1408,8560329705974331457736),(1409,127008761307271),(1410,936862535235461255),(1411,136905506963666),(1412,136905507045596),(1413,9187573055373639614631),(1414,34155991763778153507848224),(1415,129758143275051),(1417,136905506832565),(1418,9187455947488468992185),(1420,9150553451042149302470),(1421,1508759207657734176),(1422,29319845686895725909377038),(1423,8486479672687237652682),(1424,1058466323519676623),(1425,1121530461929537689),(1426,9187568539678377894089),(1427,8707921672962785788108),(1428,1089990971155439762),(1429,11142761224169368928294),(1430,8966158070098450620623),(1431,1040450275608510671),(1432,995410430440046736),(1433,8523368657784717525126),(1435,297137347494716228791800496162),(1436,136905372663977),(1437,6936682921528617173085),(1438,134156593750204),(1440,16644882661),(1441,8892371096002165842064),(1442,1121529913046376658),(1443,1117025764334338265),(1444,601709892008019875145216278732),(1445,8929215044004330725581),(1446,8670996651920655474888),(1447,279803768724178326555694850080),(1448,9187564043226314367183),(1449,129207784521866),(1451,16712007861),(1453,8892389113699881304268),(1454,16711876789),(1455,1121515066015154206),(1457,1121523315976560841),(1458,8523422699330979070151),(1459,75264487762133718606119112),(1460,120960977551387),(1461,120960976511003),(1462,9187541523578440220872),(1463,136903694917813),(1464,129757137445021),(1465,34155991687204313848217632),(1466,1085492868750647441),(1467,1117025764334338260),(1468,544757697290793403921059741836),(1469,118211594018951),(1470,1085494518219423945),(1471,69823878784447326914666650),(1472,1085496718115152076),(1473,1121528264047395029),(1474,932356186828841099),(1476,1062978719844114637),(1478,1103507267192979656),(1479,901329760518984575619112189995),(1480,29319845722916825340444701),(1481,73450951463264434129682638),(1482,1094495670428213395),(1483,118761685852295),(1484,8929206035155875692742),(1485,8892389114799460065487),(1486,127558852665479),(1488,7933036814230610911367),(1489,125359158263965),(1490,123314123386407213708361757),(1491,968388282986668167),(1492,1040450275608019079),(1493,1026941125658214554),(1494,1121531012692148424),(1495,120960038035644),(1496,8929264583050610270409),(1497,1085494518957547718),(1498,1085494518957662409),(1499,136354878668890),(1500,1121523315976626377),(1501,118761685827737),(1503,1040450275608436886),(1506,132506990485703),(1507,132506990485680),(1508,1085496717242679497),(1509,29319845686869884500394006),(1510,127008761372807),(1511,132506923507913),(1512,11584848044703789326362),(1513,1040449725315375251),(1514,132506923581629),(1515,73148683047312037466767567),(1516,7896134288640320413774),(1517,1089990971021205705),(1518,599233709292125307270466224332),(1519,86446830160536372779540512),(1520,1044962121640239302),(1521,134156593627341),(1522,1067478470241165512),(1523,1121523315238314134),(1524,1085496717980852429),(1525,1121523866068074712),(1526,8412701696994047139994),(1527,8671005660219488985293),(1528,11585037196439035723823),(1529,1121521666105204940),(1530,9187577554575086510284),(1531,127008090284167),(1532,129207381631133),(1534,8560329705974532849870),(1535,1121521666105114777),(1536,240186967199489069562191888409),(1537,1085496712611577990),(1538,7969754636150751019153),(1539,129207381868717),(1540,91276150149420264703877134),(1541,941365585442832528),(1542,932356186828923019),(1543,1121528813870399704),(1544,14362140702),(1545,136904701575337),(1546,19647258443765338347929626),(1547,1085487920612253835),(1548,98416425255046),(1549,8412701700842472407194),(1550,8486470663288824971407),(1552,123616834470152191827386402),(1554,1116958685869383729),(1556,684613670324084766),(1557,1121530462130725015),(1558,1117025764669882573),(1559,1121523315305160857),(1560,16175112400),(1561,8486488680436113498246),(1562,1094498968963571890),(1563,1094498968963571893),(1564,16616688737389691836617105506075492358),(1567,65288783381671362860073107),(1568,968391031765778567),(1569,7711671320714378879023),(1570,990912328505090187),(1571,121510732496924),(1572,1040450824424702118),(1573,1040455773166624934),(1574,8412701699742960402574),(1575,601708682971479263127449272524),(1576,15369437304),(1577,8855432564711244300430),(1578,8892357585753777610928),(1579,125908511481958),(1580,19647258394225192691089440),(1581,1630414672719790122),(1582,1044962121573064870),(1583,128107534688406),(1584,8966144560947828834443),(1585,16443400371),(1586,1657454970637525040),(1587,120410080518298),(1588,1089992620221554834),(1589,129758144512172),(1590,1121528813870399654),(1591,1040450824827379878),(1592,1035947225669755014),(1593,1121528814205796553),(1594,129207784546474),(1595,113259361722383),(1596,13577312602188029632529),(1597,1179681),(1598,113260167282715),(1599,131951865233435),(1600,1085496717980573866),(1601,7674638245172531699743),(1602,12322934001327489499150),(1603,113253993013263),(1604,1059696320886729280101571313679),(1605,98967590600762),(1606,15839232093),(1607,133055739748507),(1608,98967590600734),(1609,98967590600768),(1610,75264044968212307621019794),(1611,1040445323644903559),(1612,8855473062466562695215),(1613,1094503917571063974),(1614,1094503917638443174),(1615,995415378779332754),(1616,1121528813870317752),(1618,119857237172282),(1619,569517102945257196904988704902),(1620,132506923630768),(1621,12322906976431257542670),(1622,73450730012249808406995078),(1623,136905507045564),(1624,1040457423172321486),(1625,134156258074829),(1626,1058466873409249419),(1627,117112015798416),(1628,8117346603139205382289),(1629,117660160565278),(1630,932325396946477086),(1631,12987016787981905813536),(1632,810742502202146832),(1633,1085466478122246174),(1634,65289410570967669760229521),(1635,13355929156955920621615),(1636,1094503917571219657),(1637,8597218685024632193230),(1638,1089954680358510679),(1640,129208119345182),(1641,15771574302),(1642,8634058125027780444298),(1643,136904567341208),(1644,133605428207773),(1645,129207381893308),(1646,14631002247),(1647,1855536378965327904),(1648,129758144315435),(1649,120960306487484),(1650,66797320966296613190762528),(1653,75263159357832243644145800),(1654,112712022630541),(1655,1121528814205788361),(1656,10470252679),(1657,1932097572630626336),(1659,16175112368),(1660,103916265373852),(1661,136905507012792),(1662,74962330121229603585056975),(1663,1035890043547951183),(1664,66498483964537087903039633),(1665,1121523863249158325),(1666,1116991675178483832),(1667,8671005660219421343883),(1668,12765628834200420999194),(1669,13355924648408021327914),(1670,128103306305670),(1671,1117025764669620397),(1672,124806650757288),(1673,1026919682631073959),(1674,4787193425973211725245748555784332),(1676,1099011914909573335),(1677,1094495120471548039),(1678,1012654900665982928595003260938),(1679,1914091971019407408),(1680,1044962121572728967),(1681,136903225057464),(1682,1657454962584387632),(1683,118207633670168),(1684,127001244287006),(1685,136904432885932),(1686,1094495120404078731),(1687,10551929462364255281166),(1688,1053941280395296874),(1689,55617266144289887205113992),(1690,927840490828922958),(1691,981870484633411611),(1692,86446239585456102966550542),(1694,981897975645864011),(1696,9187564044323275612333),(1697,133605830647955),(1698,8043483057952845250653),(1699,98967590600800),(1702,117657945194519),(1703,225322920576877649162462814222),(1704,264946673867810079443064709137),(1705,1035926881885814886),(1707,225322920576877649162462814225),(1708,4908922523547625601238539262361647),(1709,1085495067438088337),(1710,8966144560948835467414),(1711,11806425149670160719904),(1712,1621361843598065703),(1713,927794302950825999),(1715,262473514905463726972644950026),(1716,2398328957001978265617),(1717,75264155693717694021492940),(1718,16711983320),(1719,131951059410991),(1721,299613830707999702000601530415),(1722,6936696433977169379421),(1723,86441553675605619815735313),(1724,264946673646399610962649014289),(1726,8080601732130087682126),(1727,91284746525813397331984424),(1728,1058466873409659027),(1729,1085494517749383337),(1730,50180425894263872336332128754988285986),(1731,12987485162342346924063),(1732,8670996655769147531464),(1733,1094495670428688586),(1734,1022604971449958754996294475818),(1735,1044962121640239305),(1736,117570471193471488694116358),(1737,1121530463808970936),(1738,136355683876942),(1739,1085496716705767594),(1740,8966135553199758000274),(1741,18136064199188363872485390),(1742,1121529913650028701),(1743,1085496718316142761),(1744,122108185952827929656680482),(1745,62870046285209169762017416),(1746,702640713217089569),(1747,1085494518286573769),(1748,12765583798204147130397),(1749,11584825526706189361181),(1750,1040449725517127703),(1751,136905506914492),(1753,689133765377703966),(1754,3579078221848289452046),(1755,16616688732437931716369072554770653190),(1756,9187582063122516156623),(1757,1053967118582825098),(1758,1085497268072161446),(1759,1360184397399375886),(1760,1085496718114914480),(1761,1099003668102447292),(1762,122406174417886809864421391),(1763,133605428469948),(1764,8671010164919097753807),(1765,111234457600773039487164461),(1766,132506923434160),(1767,1292559484488859662),(1768,103915124400186),(1769,71032804635591001771688075),(1771,13825064993),(1773,16644882462),(1774,70730683838633239379574991),(1775,75264524660127115456929945),(1776,689133765377704022),(1777,9187573048773751275677),(1778,9187559539074112331944),(1779,136901546549337),(1780,133606435250357),(1781,1080962878159519856),(1783,594245071879327059109264850984),(1784,120410617389210),(1785,515043810768819082324989821067),(1786,5050884557557899726109563908374667),(1787,126450683093025),(1788,657601420891791393),(1789,1121528813870252237),(1790,10293733599277256081474),(1791,5301854223),(1792,1026919682966642856),(1793,12322861933837510909966),(1794,113253590360079),(1795,73450656238788712510881960),(1796,1080992560945946667),(1797,128658296430698),(1798,8966171583096624423118),(1799,8855121781696299016225),(1800,126458468679770),(1802,83569393541151),(1805,981883686357368922),(1806,8486186877131357364311),(1807,381160117260342301880228378392609048100870),(1808,136353804419100),(1809,136355549724784),(1810,1058470171944542346),(1812,132506923581612),(1813,596757829619378413292138127536),(1814,16644980966),(1815,16644882490),(1816,86446239531406310368337942),(1817,1117012018358452376),(1818,124808999395466),(1819,16242229369),(1820,1053962173263995015),(1821,136349106462736),(1822,8929151952371149709393),(1823,86447051521447660141928462),(1824,136355548913776),(1825,131956831314032),(1826,133056343687246),(1827,74055635715979087561023695),(1828,1040450275608486038),(1829,75264524642109967430238414),(1830,86446239810629487265308694),(1831,9150553451042148909206),(1833,9150553451042149302343),(1834,1080980472493310064),(1835,126457193234599),(1836,86446239585456102966550550),(1837,8670987639219748421766),(1839,8855401009271242760281),(1840,131956832125040),(1841,136355147202666),(1842,435805674616520401644369838214),(1843,8043483056850581823504),(1844,75264672220559558523158680),(1845,954879131560116373),(1846,120411020517523),(1847,10201341985),(1848,62870636558501530330816648),(1850,8671005660219421368459),(1851,8412701696994047139979),(1852,100949475383920686996774982),(1853,564566854535789587791818662027),(1854,299615645240530850851462701088),(1855,16644882496),(1857,36574175408367542557073440),(1858,94909827478717237681414170),(1859,118761685377159),(1860,12765561280206010277919),(1861,136354878570574),(1863,264946673646399610962649014286),(1864,15704342561),(1866,113259361976353),(1868,981870486714064929),(1869,9187573055923462799541),(1870,14630469665),(1875,1062978718233100426),(1876,8855419053355559501905),(1879,8412683683695116361863)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc427a83b50b39 0x30fa22cc3f70e02 0x239454b87b30366 0x234313898d08b2) (w 0x218c45b83330122 0x176c41d80bf1002 0x21440d08ca1119a 0x229c16f81071042)) (q (w 0x1dcc043819e8667 0x82c41085db0666 0x220c16f8ca1119a 0x3334245848308ca) (w 0x17c42f584870a2a 0x229c43188b708be 0x4120cfc7d50902 0x9840c48025018a))) (q (q (w 0xb8c2aa420b8316 0xcac22784510c1e 0x2543b988770672 0x2394480820b010e) (w 0xc7428983a908b2 0x1bbc37886510be6 0x43c24c847908fa 0x22dc45c811705be)) (q (w 0x67c444848110c6 0x229c3ea88510342 0x200a171c5f50b2e 0x3f40c343338226) (w 0xea44c686271b22 0x20ec52a844f0656 0x11e44ac847d0672 0x200443188b71172)))) (q (q (q (w 0x1e5445388510342 0x21dc0468091010a 0x13a647287d5012a 0x23bc28ace7b1131) (w 0x21dc04387731172 0x61c0a18889012a 0x229c42881a101f6 0x13a4088870f1076)) (q (w 0x21dc199859711ca 0x13a644487d5012a 0x74412186990b35 0x1af416482cb059e) (w 0x1cc422c892b1abe 0x200443188b70d52 0x347a22cc8a710a2 0x26343568d6107ee))) (q (q (w 0x154313830d0e2a 0x97c07e80ff0236 0x13a40c582610312 0x1e5422c88e51202) (w 0x218c45b85f505c6 0x6840cf84811002 0xb8e45387d510a2 0xfc43ca868510ed)) (q (w 0x38b44688e83092e 0x67c444848105c6 0x229c3ea88510342 0x11a41d58dfc85c7) (w 0x21dc04a83d70416 0x24044d3832d068a 0x43c354847d11ca 0x125c2fd8795061a))))) (q (q (q (q (w 0x218c45b8e2d11a2 0x6840cf88890902 0x82e45387d510a2 0x1bc422786c90639) (w 0x126430684790a9a 0x45c16f810f12b6 0x2e3218ec5f50902 0x1166308860d0a9a)) (q (w 0x133c25a83ab09e9 0x2541f484688757 0x1094195833910ee 0x1bcc4b283ab1132) (w 0xb2418686a90d5e 0x68445c83a908b2 0x105c23e88a710a2 0x2541ea43ab88f2))) (q (q (w 0x282c2658c448933 0x1c3c45c8479084a 0x183e44c8e6d0666 0x13d404381190e19) (w 0x1c3c60b860f0ee6 0x21440d088991cda 0x22e418e8795114e 0x22dc3ea82e3119a)) (q (w 0x2224199820b10c6 0x20ea307c481033e 0x177c07146199d12 0x273a071c60d058e) (w 0xc04312844f0c06 0x38c16c8a590b1e 0x186426584d10f66 0xccc0fb83390c1e)))) (q (q (q (w 0x269c379849910ee 0x11e420b8b39114e 0x1adc289847d065a 0xb8c46683ab0d7a) (w 0x22dc24087d51112 0x82c2fa819f10c6 0x177c11a8a5881c7 0xb2c167860d0c6a)) (q (w 0x200445b830d0592 0x183463182c68c1f 0x180c2c785a68c33 0x261c3a5465187ce) (w 0x16420080a70322 0x22e42c78ab50f66 0x23944008863116e 0x68459c860f0d52))) (q (q (w 0x153445388510faa 0x296432888cd0c12 0x38c72b861905b2 0x1b7c289860f0d52) (w 0x1af433b86bf0d6e 0x68423c847d0756 0x17d445387d510a2 0xc743ca84811672)) (q (w 0x222417188cd0416 0x22e445b8863033e 0xcac2f08a5880b3 0xf84738838f04f2) (w 0x21404a88770816 0x39c2071c7d51172 0x102c04d8a5904f2 0x11641958ccb0bc2)))))) (q (q (q (q (q (w 0x1aa430786bf0752 0x22e4071818b11ca 0x21440d08863116e 0x1e5459c88a70faa) (w 0x18442a6860d1942 0x2ac307862c8323 0x19ac47286490d52 0x21c6b4818b0242)) (q (w 0x184468681910ee6 0x44c088870f0576 0x21440d0805901f6 0x120459c88a70faa) (w 0x2334105831d0f2a 0x218c0cf888905c6 0x13d202cc8b9116e 0x2eb2090c3e9099e))) (q (q (w 0x44438741918752 0xb8e268896a8417 0x2ba2105c1130415 0x387a18ec89907ce) (w 0x317c2aa43ab8182 0x15560a481888803 0x27122f0c0fd0c65 0x3ec08787d51cde)) (q (w 0x62a307c851114e 0x1946043862d9b9e 0x6c24b82d3024d 0x16a42c68bf28037) (w 0x167a32fc54f1672 0x1c0439b84e90a6a 0x20842ed85f112ca 0x13dc24a805889d3)))) (q (q (q (w 0x176c21f84e989d2 0x101423988cd0656 0x23841f283e70816 0x43c036879514fa) (w 0x230c4418e2d0416 0x21c3b988a71172 0x1f54410809510ee 0x82c0368a3c8a6b)) (q (w 0x23346fa8ca08cc7 0x99413685db0ee6 0x220c41088511172 0x29f443b46859116) (w 0x14c458683e707e2 0x229c6508611119a 0x29e418e80b48d23 0x2ffc096812b0872))) (q (q (w 0x19443b98691094a 0x19402f80690d0a 0x22e4083810b038a 0x88407d8821114e) (w 0x220c3ea883b0576 0x4ae444819f1116 0x4b600580110229 0x1f8c2308b3b0f65)) (q (w 0x34406c8a2f1132 0x20ec07d88a701ba 0xeca068c19f0faa 0x3440e2802f0692) (w 0x3ac466800110ee 0x8c41228249048e 0x4ac3ca812d0466 0x2754441888b0bd6))))) (q (q (q (q (w 0x200443188b71112 0x1f54162882110a2 0x177417785ca8003 0x1ecc6cd8ba30bbe) (w 0x11cc6da81590c1a 0xf9c71685351132 0x198c62688e107ca 0x3ec45388b914fa)) (q (w 0x1f5441d82bb0442 0x17c032810f0222 0x4105806d00d2 0x39941f3830480db) (w 0x38b428e865f0932 0x9943ea88b91186 0x2334428826d0ee6 0x7b2068c8210bb6))) (q (q (w 0x34428985f30036 0x205c13488090cfa 0x1a2c36c86a904be 0x19a433588e50cae) (w 0x21dc04a88850c2e 0x19402f879500da 0x117c1058113021e 0x22dc41d87d50002)) (q (w 0x208442888a71002 0x1f52000c22101f6 0x2144453801b8342 0x13da000c00100bf) (w 0x356c1f388771212 0x3ec41088a70b5a 0x2962036c7d500be 0x1b413c827b16ae)))) (q (q (q (w 0x67c44588830a82 0xfc4548406d9112 0x33423640d1910a 0xd0c0e883571b8a) (w 0x2c342ce82090486 0x106c23640eb853a 0x1b1435e8dc5066a 0x107c236412b8122)) (q (w 0xf8c309832d1132 0x7441678795020e 0xfdc09587191b96 0x24404680eb07f6) (w 0x61c0c5829d010a 0x1b9c4ef830d0616 0x1c0438386b10cde 0x200443188b70e1a))) (q (q (w 0x21dc2ed85eb10a2 0x17c3ea819f01a2 0x8ce453882101f6 0x33622080cd0d69) (w 0x2262124c93310ed 0x2fe05f81530c26 0xb940a9c1fd04b9 0x1c5c6e582fd03a2)) (q (w 0x243158dc50d42 0xc2c14e8171017e 0x1ac44c289df061a 0x92423686ed0dd6) (w 0x214048808d019a 0x218c45b81870316 0x176c2f588511002 0x208407d80d110ee))))))) (q (q (q (q (q (q (w 0x13dc1fb83fb09e6 0x17c3ea819f0466 0x1f8c17e40bf914e 0x235430982291132) (w 0x1e542cd825d020e 0x744167820903fa 0x1a8c38c872b1b96 0x218c45b80850256)) (q (w 0x34443b85eb1002 0x13dc1fb83fb01f6 0x229c3ea819f0466 0x1a2c4ef86690dd2) (w 0xc2c186829d0cd6 0x176c05f88e50d52 0x336428805f1042 0x2e9446a822905f9))) (q (q (w 0x18d435087290b36 0x8dc33a8673166e 0x3344e5862d03fa 0x1aa4186830b053a) (w 0x2fc33588e513be 0x13dc27983fb07ee 0x200443188b70466 0x17c07d8851114e)) (q (w 0x176c3ea819f0bd6 0x3ac0c540bf9042 0x1b9c4ef830d0616 0x1c0438386b10cde) (w 0xf9c27b8aaf0e1a 0x1b446685db017e 0x275444185eb033e 0x200443188b71112)))) (q (q (q (w 0x3ec4108851114e 0x17fa036c7d500be 0x2fcc15e86b71026 0x79467e8c4b0bea) (w 0x28f41cc839b1132 0x200443188b90a26 0x82c22f805f01f6 0x25443b8091010a)) (q (w 0x208446685db0faa 0x38b45f984e8817f 0x176c21f80bf1186 0x102420288cd0656) (w 0x229c45c83e70816 0x1b4087879500be 0x1f54410809510ee 0x12542488058817f))) (q (q (w 0x191a066c821114e 0x14411b82e5028a 0xc34185825d053a 0x146429b86b1130a) (w 0x13dc5578b0d0e1a 0x19041d58dc480a3 0xbcc41d40eb8122 0xb3c07581d10257)) (q (w 0xc341858187053a 0x22dc358866f0cb2 0x2084428880110c6 0x334053805f01f6) (w 0x1f54036810f0f2a 0x15ec1c3856281d7 0x204c28a4145844a 0x50c40088631172))))) (q (q (q (q (w 0x112406086b482e3 0x24ac0d281248183 0x694165887e834b 0x218c45b81710182) (w 0x13407d88511002 0x25443b80910416 0x334075870d09e6 0x43c3ca88210bb6)) (q (w 0x17c45387d500da 0xf407381228183 0x7443208dc50d7a 0x1aa418682cb059e) (w 0x61c33488e50cae 0x1c9c39c81450182 0x1441fd83f701d6 0x218c45b85db019a))) (q (q (w 0x3ec42888a71002 0x43c3ca80a700be 0x2fc53b88c90122 0x25443b806d0416) (w 0x1832028c7d51042 0x11cc07180a78576 0x20441f18b250092 0x38b402888cd182e)) (q (w 0x43c089820b1186 0x208404a8877010a 0x121405f806d0faa 0x1b43ea8821017e) (w 0x23342ed80cc8093 0xf8c1f3840b09ee 0x2084453809b068a 0x1b408787950416)))) (q (q (q (w 0x1240c588e50e02 0x1463ea805f01f6 0x125405fc4910cf1 0x13dc27a83ad092e) (w 0x125c05f40c187a6 0x494150881e817f 0xb4c50c860f01c7 0x208442888010d6e)) (q (w 0x2fc35486690cae 0x1c0406083ed07d2 0x62c33586d911ca 0x17c02487d501f6) (w 0x1e54289805110ee 0x229c036845f021e 0x3282073c8b710c6 0xb4c4688df108e2))) (q (q (w 0x1ecc09281630592 0x133426984491132 0x2fc27980e70d7a 0xfc41f683e9119a) (w 0x144c02888770182 0x21444538863116e 0x43c3ca820b08be 0x1b64334865700da)) (q (w 0x62c47287010cd6 0x1f5402f80fb0092 0x34422c88cc80a3 0x131c23888770726) (w 0x58c6f882c91cf6 0x112444c87b3024a 0x208445c84cd09a6 0x1b408787950416)))))) (q (q (q (q (q (w 0x14471686690cae 0x239438084f30996 0x1f5407d80490316 0x18b205fc05f114e) (w 0x207c0e8895f046e 0xc22060c2cb059e 0x22dc060860f01c6 0x1e5441088511002)) (q (w 0x19a432b806d021e 0x1240c588e50d52 0x3463ea805f01f6 0x10641c784730c09) (w 0x49c04d82c907c2 0xd4c1f6835f10ee 0xec405f80d10d7a 0x22e427b84f307ce))) (q (q (w 0x82c4538863116e 0x195c036810f0f2a 0x62c47287010cd2 0x1f5402f80fb0092) (w 0x64205fc0511c5a 0x184430686bd0a9a 0x22dc45c82c90182 0x3ec024880110c6)) (q (w 0x124424a848100be 0x176c4668851114e 0x43c3ca80bf019a 0x38b441087d500da) (w 0x343473840c180a2 0xfa443b809b0b5a 0x21da068c8a707ce 0xeb444c83d3182e)))) (q (q (q (w 0x229c06884f5099e 0x19ac36c81130416 0x1240c588e50e02 0x2334132805f01f6) (w 0x1e5405f80cd0bb6 0x20843ea806d021e 0x163c03a825881a3 0x13b431a829714b2)) (q (w 0x30418482ef01a2 0x9a413388cd1672 0x120406682650bb6 0x1aa40288e2d017e) (w 0x1e54024818b11ca 0x22dc036820b021e 0x2144453880110c6 0x402f80fb1042))) (q (q (w 0x25e444c40018faa 0x26ec550843f099a 0xf9c71e83fd0d7e 0x1e5406684f709e6) (w 0x22e41058113021e 0xa7431a88a710c6 0x20046b489cb03fa 0x196c1368651046e)) (q (w 0x239438088b710a2 0x43b980870316 0x1f5402f80fb1042 0x38f419d84aa8093) (w 0x13dc2968455022e 0x15046508d9305aa 0x220c44585eb033e 0xb2445380491112))))) (q (q (q (q (w 0x62c472870103ce 0x7f414e86710d2a 0x8dc6b480871396 0x196c02f826d0ca2) (w 0x21443ea80010ee6 0x22dc400882101f6 0xffc06681968093 0x194445388b714be)) (q (w 0x272c0fe865b053a 0x19244288d6904da 0x62c47287010cd6 0x20840008773010e) (w 0x1463ea805f01f6 0xc6c1fc805909ed 0x1444668049062e 0x21c0c588e50e02))) (q (q (w 0x1f54000877304da 0x214445380fb00be 0x7f461c40019042 0x97c0628055004a) (w 0x26140c5818904c2 0x38da024c29d0cde 0x3f444482d512b2 0x19c431386950206)) (q (w 0x218c45b88b90c5e 0x2142028c0011002 0x377c280405f8256 0x22e411488c91422) (w 0x234441d82211042 0x7f4168879504ba 0xc344c28821059e 0x20ea036c8510d62)))) (q (q (q (w 0x18bc55780bf9b22 0x21dc02f806d00a2 0x2140488095011a 0xc34185829d0092) (w 0x21444008863116e 0x13dc38686b11042 0x15046ad40c1914e 0x38e4ac80d19116)) (q (w 0xcac6868bff04ad 0x16ac19c80bb0776 0xf841f183051ab6 0x220c7168ba71022) (w 0x99400088b901c6 0x208413687730816 0x8e41ed40e390a2 0x39e44184311cda))) (q (q (w 0x344075c4311539 0x1c3c0a1889901ce 0x27404d8189127a 0x102c41d80e3010a) (w 0x1dcc1328001114e 0x346428882104da 0xa8409483590079 0x194c08282cb0612)) (q (w 0x189c004863d1012 0x314697802700ae 0x221424c83d30312 0x9a40688877012a) (w 0x19644d380c104da 0x1c3438086b10cde 0x200443188b709ee 0x9e4108851114e)))))))) (q (q (q (q (q (q (q (w 0x16aa01ece570c31 0x230c280805783d2 0x15341328a8d1106 0x21dc04a80c18a9e) (w 0x39e13285ad1042 0x10fc52c86bd1b41 0x163c2c6832b0a8a 0x38b42d5834d0b5a)) (q (w 0x218c45b88b901ce 0xf9c41088511002 0x21dc1f483ed1c7a 0x39e13288a7004e) (w 0x29645f98b6f0655 0x153445c858f0b1a 0x2dac4a641058a9e 0x191c44c82290e3e))) (q (q (w 0x18d435f8ba5099a 0xc2c14e84cb114e 0x20044108851061a 0x254a091c8b710c6) (w 0x29643ca88d117fe 0x22e40fc82cf05a2 0x131c44c412990a2 0x15940a1837d0702)) (q (w 0x4a40918237129a 0xc3418580490e4e 0x21444008863116e 0x4a62658821012a) (w 0x1afc5d284cd02bd 0x15400486330cba 0x97c4a180c5004a 0x2404442818904c2)))) (q (q (q (w 0x232409486a911ca 0x22dc2c0858f0b1a 0x254453880110c6 0x18ca004c5771042) (w 0x97c062802500aa 0x2404442818904c2 0x22094c09511ca 0x9c43b83e907da)) (q (w 0x2142004c0e7114e 0x1402095c4cb14e6 0x23245bb8a110fb6 0x10fc26685991286) (w 0x314012822100aa 0x98412f86bf174a 0x240409488850312 0x2409586a911ca))) (q (q (w 0x200443188b70996 0xfb4410809507ce 0x229c013887707d2 0x124186400981ce) (w 0x13cc52e870d0d62 0x21dc04a80e70012 0x229c4008863116e 0x61a004c82110a2)) (q (w 0x1b4028862f017e 0x17c0428091011a 0x2974186829d0092 0x1c34358866f01a2) (w 0x200443188b709e6 0x244108851114e 0x16340f28d6a80a3 0x364c65084550b02))))) (q (q (q (q (w 0xc3416488b90fb6 0x2ebc47f405590a2 0xd14169847d0f2a 0x15444588d10c9e) (w 0x9c1f380011172 0x1f5402884cb0012 0x214418582ef061a 0x16345f9861080ab)) (q (w 0x220c45c8621020a 0xbbc02a805f9c5a 0x2144186830b0592 0x1563ea80510996) (w 0xf841be814d0975 0x5640428091011a 0x2394266893d11de 0xb742af406d8de6))) (q (q (w 0x38b402f862105b2 0x153c50f8a5880bf 0x2fd205fc0ed0b4e 0x2fc082858d0c2a) (w 0x22e44418e2d00be 0x2bec52c405f8996 0x16042c78b5703ca 0xcaa05fc7db0a82)) (q (w 0x312c63781e51b2e 0x11f40f382210896 0x2a741a2826104be 0x441088b9090a) (w 0x34405f888a81a3 0x154354890100be 0x144004802707ce 0x373471540518faa)))) (q (q (q (w 0x4546888b01d6 0x3042d640558e1e 0x26c04e80551c5a 0x9b40718773010a) (w 0xf9c004805104ca 0x1f544108851004e 0x2141ec80568013 0x1e54066826501c6)) (q (w 0x2ce40fb861905be 0xd1428088c31c5a 0xccc23e84790672 0x67c44484810002) (w 0x17e405d40278012 0x1562a685ac80a3 0x244c0288e87069e 0x186416c82df14b2))) (q (q (w 0x423e84791cae 0x1dcc1328e2d1672 0x2224428882104da 0x242408027033e) (w 0x11f401e847880af 0x15c066879505be 0x12040008e2d1672 0xf6004819f1112)) (q (w 0x2344249848f00b1 0x15e41088a7017e 0x7c42a282db0885 0x10944b8889880bf) (w 0x1634464832b1076 0x1f5445c8dcd0b56 0x11e4289802710ee 0x1204000847d067e)))))) (q (q (q (q (q (w 0x994410819f1112 0xf601e800900ae 0x16450a8ab504b5 0x23442fd8493091e) (w 0x4453829f178e 0x2084004819f1112 0x1b7202bc58f03be 0x1264186830b0092)) (q (w 0x11f4234832d0d52 0x21444008863116e 0x67c44484810002 0x1663ea8821012a) (w 0x226440f81210d79 0x29642128701052e 0x1e5402f847908d2 0x12e446884970926))) (q (q (w 0x200443188b700ae 0x22242408001114e 0x9943ea8095033e 0x9b43b98b75087e) (w 0x9c43b83e700b2 0xf442888210012 0x36d43d940579172 0x2db452c8899156a)) (q (w 0x17743068acf05b2 0x2ce41f388a71172 0x10345ba80571c5a 0x1641368773081e) (w 0x21dc04a803d07ce 0x1f540048481004e 0x2641088511172 0x9e3ed82511519)))) (q (q (q (w 0x235201ec7d913d5 0x3a0c73e40578452 0x15dc734861c817f 0x1a5422f82d5022e) (w 0x18bc33883530be6 0x82417782430686 0xc2c2ce82c9053a 0x1c1c35889df061a)) (q (w 0x2c3427b85310e1a 0x21444538801116e 0x208400488cd0bb6 0x82459b40c191a2) (w 0x38e514859a81a3 0x2404354830d01a2 0x23342ed88511002 0x39e28988210012))) (q (q (w 0x29642cd81f9166d 0x187c31085df0aee 0x144c41085db1002 0x804071410591a2) (w 0x23241148d8504ba 0x200445b810517f2 0x20ec28988210bb6 0x3041fd80e701c7)) (q (w 0x2446688a70a26 0xbc417989c305de 0x39e26588511076 0x304a082c1531b09) (w 0x296419581f118de 0x18842ef85dd0b0e 0x8a44648bf90c3e 0x1ac44c2830d020a))))) (q (q (q (q (w 0x22e426580e70e72 0x20842ed8801116e 0x144c06083f110ee 0xbbc00488cd114e) (w 0x20ec17882f31386 0x19ca073c8d110a2 0x2043948795059e 0x38c2cd8ba300ae)) (q (w 0x277c18680d1020a 0x1c3438386b1130a 0xbcc17880e709e6 0x22e4177883b1386) (w 0x176c4288801116e 0xfdc1fd88d11042 0x233445385130182 0xe5c44c40e38012))) (q (q (w 0x218c2be8573099a 0x88445385771192 0x2962073c8210452 0x20543d98b5717f2) (w 0x984042858b1132 0x14c459b820103f2 0x8a446480e70b36 0x20842ed88511002)) (q (w 0x21dc1fd83e711a2 0x233445380c107e2 0x1d6208bc4cb0012 0x27f402780cb0042) (w 0x45c17582e718b2 0x229c52e880110c6 0x1aa434b89010bb6 0x21446af86ad13be)))) (q (q (q (w 0x45e4108009119a 0x13c06580210b75 0xb9c62c89fd1afe 0x2f5c44c402185d6) (w 0x19dc22f843f099a 0x14fc38a87170be6 0x8a407388c90b36 0x22dc08b81cf0042)) (q (w 0xfdc1fd880110c6 0x132c06083f110ee 0x24042ed88a714ba 0x1ab44ef86a90d2e) (w 0x2446688511abe 0x88c010404f9042 0x2004431804f039a 0x1aa434b89010bb6))) (q (q (w 0x2446688511abe 0x144c071883b1042 0xb4c0f389ec8043 0x112c195879518de) (w 0x7940428af511fe 0x256454e83451c92 0xf9c1f8887719fa 0x842fa8e7d1116)) (q (w 0x442888a71172 0x208400488cd0bb6 0x229c1f880588043 0x208400488cd0bb6) (w 0x67c444404f8042 0x120402788771c92 0x1002010c0010042 0x11e430886190422))))))) (q (q (q (q (q (q (w 0xb7c0668794809f 0x176c0008481009e 0x38b44108009119a 0xf2a02cc0211106) (w 0x22642c9807f0716 0x1f54227806d0656 0x132c3b98a551076 0x13dc2798a5f07ce)) (q (w 0x296435486af12ca 0xb2416c82dd1256 0x11f423c8339009e 0x229c40088631172) (w 0x2334000882110a2 0x230c2f88e2d0012 0x1fe02c80211106 0xe2c1148d4f1131))) (q (q (w 0x176c57a83dd1192 0x20ec4108009119a 0x14644cb40c18faa 0x3041f38b0d09ee) (w 0x229c237891d010a 0x208400488cd0bb6 0x22e45f980591186 0x3060108e2d1106)) (q (w 0x13042b78d591131 0x237c48d84050782 0x2446685db114e 0x22e45f985011042) (w 0x8471688830936 0xc2a065c0c11076 0x126358830d0092 0x188446485770245)))) (q (q (q (w 0xc2c17782f319b6 0x2446685db10a2 0x1f5441d83a91042 0x245446440e38996) (w 0x240403689431132 0x132c01088c30be2 0x176c024870d09e6 0x21444108009119a)) (q (w 0x16445b88631002 0xb3c07140e7914e 0xfec07386a9061a 0x12438684f709e6) (w 0x229c4008863116e 0x2446685db10a2 0x2fcc3ca80591042 0x8471688831172))) (q (q (w 0x32c06087d51076 0x27ec31040c180fe 0xe2c44c8aa300da 0xf841be83bb0772) (w 0x1f5406580c1010a 0x229c40088631076 0x2446685db10a2 0x16446185f11042)) (q (w 0x220c45c807f17e6 0x13a02cc0211c5a 0x164027c4a305be 0x38b444180090002) (w 0x1c3427b40598042 0x1f5406680950092 0x21444008863116e 0x21dc1f888210bb6))))) (q (q (q (q (w 0x1e5446688a700b2 0x844418e2d009e 0x214400d80010012 0xf042b94009914e) (w 0x8604d8da28037 0x1f40be812f0179 0x1b6337818a80b3 0xf5203fc0950ffd)) (q (w 0x188a060c4f71352 0x277c1858aab05de 0x13dc38687070d62 0x13ca065c3f104de) (w 0x147c1ee40cd892e 0xdbc1b48a6a81c7 0x45e0ac882481cf 0x1f22091c6f50975))) (q (q (w 0x4ae3b488a31af2 0x282c19587db17dd 0xa14176414599de 0x38e458f414d8452) (w 0x54e4f08bf318e2 0x57e121823b05d5 0x2bfc0b8cccb0c11 0xf4c4d88ab68323)) (q (w 0xdf40a187fa832f 0x186a0cfc4c11756 0x177456741a5959e 0xdf40a187fe839b) (w 0x2dc20e7c4c11756 0x2a9c0f241e98b1e 0x7e62a789af041e 0x8060ac81231275)))) (q (q (q (w 0x1abc4b28c8d09e9 0x21ac74a880f13d6 0x164436783e70ec6 0x210469a858f004e) (w 0x2bfc2ef81f90972 0x5a2105cca10592 0x4c007858d16c6 0x9c3ed8d11002a)) (q (w 0x14442ef820b1416 0x7e657f84b903f2 0x177c52c85ed1aa5 0x1844304858f0cda) (w 0x2962105c9af0b4e 0x1d146a989a10bda 0x30c42c782119a22 0x842119c20b0a9e))) (q (q (w 0x846105854f1862 0x17b43e789c112bd 0xa5416380fb0002 0x31ec550806f010a) (w 0xcac1c783cb1746 0x665785dd0c06 0x9940008d410c19 0x91455e824f04f2)) (q (w 0x84407681d50b56 0x30c4105854d0466 0x8de2f688508003 0x3b465780011096) (w 0x6a2000c2330422 0x18842ee832b0772 0x442a68c310c3a 0x3b410582790002)))))) (q (q (q (q (q (w 0x611985ab0422 0xcac0d4c3b915b5 0x30c430e86210bba 0x3b4000820b0a9a) (w 0x65ae82330422 0x2076c97705d5 0x1e7411b400183f2 0x45c27a88250e02)) (q (w 0x212c42287a1108e 0x82e1778c7b0f7e 0x20bc0ae85ed114d 0x13d444688a10f56) (w 0xc2435486af12ca 0x17741778c7b0416 0xf9c6b68a0b16da 0x42058403080e))) (q (q (w 0x1854304415d83f2 0x25a4184420b8b42 0x5741808c931a8e 0x31ec10582ef07ce) (w 0x18320aec0010816 0x33dc105ca0b0bba 0x31ec649830b04ca 0x82a108c2ef0816)) (q (w 0x1c34358821103c2 0x102c63d83e709ea 0x84444f820a8423 0x576000815d0592) (w 0x263c25481cd1415 0x576000815d080e 0x77450585dd14dd 0x20b20aec00102ba)))) (q (q (q (w 0x5720e6ce59065e 0x14446dc415d96ba 0x57426581a50417 0x1604254415d8002) (w 0x15bc1db8b26834b 0x186c2a689868423 0x13cc5ec80930c12 0x21ac18486af12ca)) (q (w 0x1cec30d82ef0996 0x2ad43c287a50346 0x18342a682c905be 0x34d42c7886f0c12) (w 0x39120d1cb3916ba 0x7e442081a30ba2 0x132c27a41a382ba 0x8ce1378b7283f3))) (q (q (w 0x8de58083670a4d 0x4e2124c19914f5 0x103405e4257805e 0x3bc0be425980fa) (w 0xa5e1648b4e84b7 0x340a15ecca5060d 0x2ffc3f442c58552 0x25433d42d5921e)) (q (w 0x243a172c26f1256 0xe2c5b2430597fe 0xc1e49083e107c6 0x17745b38b210c19) (w 0xc5e26c83250642 0x13da18dc4091471 0x77c1d7431d87e2 0xcd61dc83dc865f))))) (q (q (q (q (w 0x1afa1a1c9351089 0x65a1abc483090e 0xda456641978112 0x13121acc3e107c6) (w 0x65a061c4c10186 0x231c43a87870702 0x64c3a443878ee2 0x444089872e8757)) (q (w 0xd0c74c8844875f 0x56441c4343905a 0x211a1d9c8970763 0x16c468743d99c2a) (w 0xfe6137825c87b7 0x217a1fecb810345 0x103618883150ac2 0x51220dc5ed0011))) (q (q (w 0x18dc55541458b06 0x18841238570883f 0x51e0a3830a848f 0x21c1ff8a750311) (w 0x110e1cb8dd28883 0x357a224c3b71589 0x6cc662441f883e 0x104648f841088ab)) (q (w 0x3aba234c39711c1 0x42c6f04473863e 0x12161328d9e8907 0x1842247c3e713d1) (w 0x124e30585dd149e 0x272a1ebc09507ad 0x6741b244a5810e 0x8e646f823886cb)))) (q (q (q (w 0x13a61288c730501 0x1e2c3e4819907b1 0x17bc00443d99cde 0x14d61db801a8a2b) (w 0x14de5f98bff0229 0x10ea2a7ce5f1149 0x26c41eb455f889e 0x2b7c44f4565910a)) (q (w 0x1e1c1fa88a48b33 0x28f41cd81e487eb 0x196c3b645bb9896 0x39922e5c84b0f9e) (w 0x335a03ac00b00ea 0xf522edc9d905be 0xe043fd446388c6 0x22322fcc8a30be7))) (q (q (w 0x1fc01145ff8256 0xd761ae80d080ff 0x364a036c08500d9 0xf8a2eac2d90baa) (w 0x1292301c3e5076e 0x18163ae87bd1a9a 0x7de0fb8e571609 0xd14219811108fd)) (q (w 0x184e2f588528c1f 0x30b230ac4dd1695 0xe2c1ef461789ba 0xc842ee8dc28c3b) (w 0xc842128baa8c47 0xcac5f98b968c67 0xf345f9815c8c6f 0x190604e8a268c7b))))))))) (q (q (q (q (q (q (q (q (w 0x26ea125c50f0495 0x13842b646538832 0x9841378e088caf 0x37c42b6465984c6) (w 0x197e0858db28cbb 0x17a331c00d1865 0xca4311405f84f6 0x19b64df8ae68c47)) (q (w 0x8e2000c3cd0001 0x76403a423999ee 0x766194863280eb 0x12a22abcc310aad) (w 0x64c17d44a9931e 0x18ce005865285f7 0x162329c58d0c41 0x26cc54e40598366))) (q (q (w 0x15e11d80568ce3 0x67a220c2710881 0x17d4211419f930e 0xc8e19184728847) (w 0x2ba239c2d91bc9 0xd1433840af8bea 0x13e087804e8ce3 0x51a001c1590005)) (q (w 0x19420a3c08704da 0x152427f465184da 0x187c1e28cae8ceb 0x19ee4908ba68cf3) (w 0x19f64708be507c1 0x1a162a289d30a59 0x16e625d85b91a15 0x143c45c80530c35)))) (q (q (q (w 0x4043c446918a22 0x12d40a18d748d2b 0x5640cb46998976 0x65e1e6888d1a7a) (w 0x1da2350cc110f9d 0x19c60d4197832e 0xadc2e446a380c6 0x1efc64382008d57)) (q (w 0x75235ac845104a 0x5ca35bc1130222 0x211442388410dca 0x1f2406687d682e7) (w 0x1b1650b8744819b 0x12de25b86f50311 0x8442d582170b4d 0x2d6c108cc750b06))) (q (q (w 0x59c02e8184842f 0x56441446c782d6 0x3422364c7c310d2 0x52c0c446cb82b2) (w 0x1a7c0b546df9a72 0x1bae031816a8dcf 0x21ac4518197105d 0xb4c3c541978f92)) (q (w 0x2c2412a87448ddb 0x15b2377c9a11b5e 0x214a378c18f0302 0x199455546f5842a) (w 0x17e44354665812e 0x104a2fcc7c9111a 0x16b42c68b7506ce 0xb9445246f98b52))))) (q (q (q (q (w 0x2532172c7c910d6 0x2c22384cc771ade 0x17f2387cdaf04aa 0x8844a6471591fe) (w 0x1c6e6b187c88e33 0x1c7e3e9809510e9 0x60a395c4970f01 0x5fa39bc05b0dd6)) (q (w 0x31a4264417f8d8e 0xa4c4ae46c7898e 0x92c2ba473b8866 0xe6473b424b8ade) (w 0x152e2a585728e8f 0x13ae22988df09d5 0x21023a6c4ff160d 0x32ba3a9c84f07e2))) (q (q (w 0x20e23acc58913ca 0x2c84255477387e2 0x7242e6477d81ce 0x11e42628c1901b2) (w 0x362c2178ad7073a 0x285c4ab85c88f0f 0x1fe40b445d98bb2 0x1d140078d11002a)) (q (w 0x1f5a0b4c5d90026 0x5d22ecc77905a6 0x26dc522417586b6 0xcaa1adc3391416) (w 0x1732329cba30ca6 0xa4c219860f09fe 0x11e429186188b9b 0x148e08782df08fa)))) (q (q (q (w 0xaae09f82ab0271 0x29ba0a5cd370295 0xbd442047958ba2 0x3540be479d8f4a) (w 0xa8a06ac29501be 0x67402447b38f2a 0x22cc4308d6f0ee2 0x238a3ddc84f0ffa)) (q (w 0x64c3d847d59566 0x9bc2ce41938fa6 0x93c05a82808fb3 0xf8c0338b32849f) (w 0x1e82140c9190c9e 0xce45a6480185a6 0x37241f183e11706 0x13ca401c3cd0346))) (q (q (w 0xc2c18484f502ea 0x239433086a90e02 0x32b20bac2f50cce 0x20043bb4661801a) (w 0x13e4282875a8eef 0x1dbc2798abf0e02 0x26bc6ce848117e6 0x151c3b48cc1035a)) (q (w 0x13845d182dd05be 0x15dc26583c509c6 0x17446578daf1bc6 0x1d7c3b582f50eaa) (w 0x91a0d6c75d05de 0xc940a242478b12 0xcac5058054828b 0xf162fb8d6080ab)))))) (q (q (q (q (q (w 0xd841b189250b3d 0x211c17d882e86c7 0x34217dc7ab0f92 0xaa415145058a32) (w 0x36bc48787951ada 0x17de61288528553 0x28244d18c651939 0x1244a687390442)) (q (w 0x222c4718023012a 0x201442988651176 0x350a3aac0430bd6 0x8543aa475b89fa) (w 0x214c0a188cf0bee 0x14bc4c9834910ce 0x13f434f873d03ea 0x856471888b0eb6))) (q (q (w 0x8841eb828305d9 0x92c640837d0046 0x1fe414782850e8a 0x1f5437e832b0856) (w 0x219c4c986e7042a 0x14bc19683491322 0x1d6c39e81f50e0a 0x222c47184fd0d3e)) (q (w 0xeaa10ac143137a 0x11e2141c2f512a2 0x371a147c427093a 0x1bf410842ed89c6) (w 0x1c3c1818dae8423 0x39c19543ab9582 0x17c442545f79642 0x210a3aac8430dcf)))) (q (q (q (w 0x326c425476b8be2 0x1dae01880330ed6 0x1f561ec84a31cfd 0x2a4c1be89270ea5) (w 0x20940ac87d50d6a 0x21143df808500a6 0x105c017847d0902 0x326c423876b16f6)) (q (w 0x1ad601180310066 0x5641008ad91525 0x27463d88250fab 0x120420b88470d6a) (w 0x21143b5847d16f6 0xcc3df802f010a 0x1dae2178b7a8d6b 0xcc64d86b50eaa))) (q (q (w 0x28bc05246b58062 0x283c3f084350eb6 0x1ad42f8884b09fa 0x36c3ad8d5c9003) (w 0x13f45078c350fc2 0x200442186b51092 0x19c33187e081b7 0x10bc35a8a3b145e)) (q (w 0x203e06d88011086 0x299460e80e71b11 0x203c03187e101b2 0x210c21786b51092) (w 0x39fa06dc0db1002 0x1cee35a87e10e76 0x211442781170881 0x16043af802301b6))))) (q (q (q (q (w 0x15cc2bb884718f6 0x1ad404f88f300ce 0x26c39d44418f7e 0x1c3c15444418882) (w 0x16045c48b5a8553 0xb562e882d48d6b 0x15d62b789290ae9 0x1cee4c08cc90655)) (q (w 0x1cc42b38ad90b3d 0x250c34489011446 0x8c46c80870452 0x2134298875f104a) (w 0x7d429784f91936 0x2e742a0884f0692 0x17ac42985f11096 0x122c40e84f69003))) (q (q (w 0x8a442383d90ace 0x209401183e706fa 0x14bc27c853b07ca 0x1e0404e834903ea) (w 0x21343df8801192e 0x212c0fa83491936 0x1f84421899f0be2 0x20060ac84ba8f03)) (q (w 0x203e13680870091 0x203a362c7f50d89 0x1db442e87f71156 0x285c2108bfe901f) (w 0xa964a982a7054a 0x6a2153c5d10cf1 0xeec56d442191be 0x1744210861b0782)))) (q (q (q (w 0xa9414a8305121e 0x20ba152c9d9001a 0xe345a944218256 0x6a61df81a88cf3) (w 0xb7c08582a5058d 0x183422d832a854b 0x176c5ff813d1a46 0xb7c08581f70c06)) (q (w 0xe40f781f50062 0x1e4a015c2a50056 0xc63e983b30492 0x1f4c40b8db714f5) (w 0x218445987fd1072 0x15045ce40398f26 0x276c51884aa827b 0xac1e6815d0472))) (q (q (w 0x9a413382ef0072 0x24ac186830904ca 0x2c00687810032 0xe601580230086) (w 0x2e74298848f1619 0x2c006878104de 0x277c69241f78046 0x132c33585310c36)) (q (w 0x118447785d119f6 0xdd211cc5151c22 0x8e44878cfb062e 0x165c13781f7115a) (w 0x1454005800d0f02 0x122c011802b0be2 0x1d320fbc0430202 0xf340ae8abb0efa))))))) (q (q (q (q (q (q (w 0x32241778dae8473 0x118431c81bf0996 0x2294011803107b2 0x2c00687810056) (w 0x231c41c85f10bde 0x14540fa83491936 0x4f41d988970086 0x1722018c13d0fa6)) (q (w 0x180c195842b0ba6 0x151c1a4802f0582 0x1e4a152cb9d0a1a 0xb063e988a51802) (w 0x174c2e482b3062d 0x180c1bac32b0856 0xd245ce850d0a8e 0x153c160445b827a))) (q (q (w 0xf6416382c916e6 0xf9c0a185c30056 0xe2c56d84c70982 0x1e0402183750352) (w 0x116c04e876b1ade 0x340058023054a 0x14c409e85471606 0x6a65ce81f50a1a)) (q (w 0x4f45358b4b0829 0xa6c67884db013a 0x14342a38349141a 0x2c0c0d481e5173a) (w 0x8c40ef80d4854b 0x6e429a83c3058e 0x2ea4195821b0946 0x136c48a82a5084a)))) (q (q (q (w 0x29ac04e802f19e2 0x6a40f28a0d0536 0x2c0c1a481f50016 0x2e74286813d0a8e) (w 0x2ea433888e881ab 0x2c0c0fa800b1c6a 0x105404e83e48353 0x12ac19283a513c2)) (q (w 0x151c1a4800b0056 0x4f406a81a9173a 0x77e1a481f51936 0xb245b9421b921e) (w 0xf645ce85310436 0x343c0826f0056 0x3540d480230016 0x16fc163421b827a))) (q (q (w 0x7d44f4860d005e 0x1c3a0efc1df1606 0x326c1ef83a50772 0x2c0c695834903ea) (w 0x2c10d83e703be 0x8a46a642a581aa 0x97c0fd818b17be 0x24041528085013a)) (q (w 0xb2449586a911ca 0x9bc10d83e703be 0x326c005800d0f02 0xf64011834903ea) (w 0x4f406a81a90056 0x4f406a81a90062 0x3540d480430a2a 0x154c4fa4031827a))))) (q (q (q (q (w 0xbc13e88eb058e 0x289c32084e9153e 0xcac02a833d0a9a 0x1e6c0158c31001a) (w 0xc456d839709fe 0x30c411c888280ab 0x15419080310056 0x35601789fe80ab)) (q (w 0x12ac19283fd02a5 0x30c41e6815d057e 0x156018802b00aa 0xe2c1dd8b091651) (w 0x2fcc24f813d86ee 0xccc0898a4b15b6 0x1560068c3100aa 0xf6427b82c911ed))) (q (q (w 0x212444f89d919ee 0xccc2408bf30946 0x54e02a840307ce 0xe20d4c5f11141) (w 0xf6438686b10cde 0x1e3a01cc1530056 0xe427b848b0be2 0x1541f380310352)) (q (w 0x54c01583d90086 0x182c2d08b088073 0xb2428a85d30fd2 0xac66b8a0b0072) (w 0xe602a81530086 0x13dc386880f0f9d 0x15601880391216 0xccc021802b1c39)))) (q (q (q (w 0x1540a9c0310902 0x98428c8b0c80ab 0x13dc38689850f76 0x6a404289dc8353) (w 0x378c3cc41a98902 0xbbc3e687bd05ea 0xc3418582c90352 0x28d427b870d0d62)) (q (w 0xccc24083470072 0x15420d85f10086 0x20c1e48b088353 0x12c04286df02fa) (w 0x259427984cb0572 0x3dc35486af11ca 0x2c16482d9061a 0xd1c01c8a35001a))) (q (q (w 0x128c0dc84811882 0x292c2178cdd0666 0xeec584404b8226 0x127c4ec8bf306ee) (w 0xf9c486804b15b6 0xccc0898a4b0352 0xe42f8841b0086 0x248430e404b80aa)) (q (w 0x23a420d88ad17e6 0xccc08983471882 0x220c025809d0062 0x132c38740558062) (w 0x354c0a9896509e6 0x10c49585f10d5e 0xb6401880391cc2 0x20e164805505ba)))))) (q (q (q (q (q (w 0x44c22382b31329 0x12c04e80550106 0x274089844680ab 0x20d40fb87ce8107) (w 0x398402185f10f1e 0xe401880830056 0x12c02a89d9013a 0x248409e8ba08097)) (q (w 0x44c6208a4b001a 0x227c1998bf3093e 0x223202ac0230096 0x12c452826f0842) (w 0x20e02a80230072 0x2bd41c682210035 0x20bc44680831aae 0x1da43e4841b085e))) (q (q (w 0xd1c5258bf300aa 0x228444f83330226 0x12c452826f0062 0x21f200dc0230072) (w 0x12c450801b0be2 0x1efa00dc0310046 0x212422380850faa 0x21145258417068e)) (q (w 0x211c20d842f104a 0xccc24080311096 0x6c3c081131496 0xcca00dc00b001a) (w 0x6c1ec802b0946 0xae16b8d328037 0x213a018ca0b064d 0xe6423875f14be)))) (q (q (q (w 0x292a025c26f1619 0x29f42b940558226 0xdbc0bc40838736 0xd1432780630536) (w 0x1ba07bc397147a 0x2a841c7807714fa 0x8742ac406f8136 0xaa4004413d86f2)) (q (w 0x344c6888c6c82a7 0x6a6301832a82f3 0xa046ee8cc91599 0x77e029834507ba) (w 0x77c50588df1659 0x1aac30641df80a6 0x86e3a6800883ef 0x109c2e981f708f1))) (q (q (w 0xe340f5823083ef 0x2b9210ec4031b2e 0x8e6190849b084e 0x6a61a28c570351) (w 0x18fa152cb2f084e 0x110c71242a98c56 0xb4c24b803c8583 0x132c58e403d835e)) (q (w 0xc9e26484c506fa 0xdf438081f90981 0x50c0c487fb11ca 0xb8415841f9864e) (w 0x9c2a082368563 0xcf62f084ec864f 0x6360df81590319 0xa021adc32106b5))))) (q (q (q (q (w 0x1bf45a44281868a 0x326c004437589fa 0x1334267898c86ef 0xa9e153800886f3) (w 0xf265f981f70655 0x21aa20dcc350011 0x2c1a210c7c31526 0xba222dccfb0cea)) (q (w 0x22143c2f7050e 0x257400442f79726 0x123e0298b088917 0x149c1f185a515dd) (w 0x1456330800889d3 0x154e0138e9b02f1 0x156647184fd1115 0xe6419088ad0431))) (q (q (w 0xe6404d800b0c52 0x86449083e08433 0x21c404d8399115a 0x16864d180088433) (w 0x222d2cc290fad 0x16c414a442f885e 0x16fe2e38008852b 0x222e1c5c90011)) (q (w 0x16c42f244fd89fa 0x7962d881e48b8f 0x10ea2dec5bd0011 0x1744004443b8b62) (w 0x17462eb80088b93 0x22213c4270011 0x10b4004442b8856 0x10e62d88438885b)))) (q (q (q (w 0x2221ec5b10879 0x10cc0044435886a 0x17062e080088867 0x222e9c5d30011) (w 0x16c44cf42938526 0x176e2d8899c8baf 0x22281c5b10a05 0x16c428045e19476)) (q (w 0x179658480088a03 0x2dda30ecb130011 0x16c45cc46298b62 0x18fe54a80088c57) (w 0x22277c4ef0011 0x1fe400440a38146 0x198656a80088c83 0x22338cae30011))) (q (q (w 0x16c45d8447b88f6 0x1aae46980088ceb 0x223a6c5b117b9 0x16c45ed46c38d86) (w 0x1e6e55f80088efb 0x2d1a3ddcac70011 0x25cc00447cd8b62 0xa4614880088fab)) (q (w 0x223f4c5b11649 0x2e5400447f99302 0x204e61b8008901f 0x323a40cc5b11459) (w 0x2684004481d8b62 0x20ae68d80089043 0x2241dcd190011 0x32bc004484398c2)))))))) (q (q (q (q (q (q (w 0x214667d80089093 0x22431cd2d0011 0xdac00443838706 0x21de6ae800886d7) (w 0x2243ecdaf0011 0x378c004487f921e 0x22666f480089113 0x22453cac10011)) (q (w 0x366400448b795fa 0x8fe11f80089173 0x220a445c5b11115 0x16c471648838b62) (w 0x23262d88cfc9187 0x3652466c5b11c89 0x2a0400448d18b62 0x235e2d88e4691a7))) (q (q (w 0x2246ccb0b0011 0x87c00448e994a6 0x19163228008843f 0x280230bc5b10c2d) (w 0x39400448ed8b62 0x23de6a1800881cb 0x22029c0530011 0x362c00448fd9c1a)) (q (w 0x24266ce8008920f 0x22487cc4f0011 0x258c00449119c0e 0x246658380089227) (w 0x22492c9af0011 0xc14004411d823a 0x249e64e8008860b 0x18522eac5d50011)))) (q (q (q (w 0x16c459446158b62 0x16ee2d885ba9253 0x157a498c9950011 0x183c004455f8b62) (w 0x24ce5a280088c1f 0x222d8c5b10d8d 0x1d6400446c78e1e 0xa8e15180088e1f)) (q (w 0x223acc7b30011 0x336400447878f0e 0x1bbe37780088f67 0x220d6c1ad0011) (w 0x173400447958f2a 0x5a60b480088b9b 0x220efc1df0011 0xb5400442ed85da))) (q (q (w 0x1d6e3ad800885ab 0x2239dc73b0011 0xa9400440db81b6 0x7de0fb8008854b) (w 0x2249aca650011 0xeac004428f851e 0x8e611c80088757 0x22220c4410011)) (q (w 0xdd4004476b8ed6 0xf261e4800886eb 0x2222dc45b0011 0x154c004448f891e) (w 0x154e1e388388013 0x1efc4128a3f1099 0x148c4ad494f908a 0xb7c02784a30a47))))) (q (q (q (q (w 0x16e61c085b892a3 0x188430f858d0bc5 0x13fc45b45e383c6 0x5ac0c049538baa) (w 0x36a43da40d381a6 0xd742cd41819152 0x76c239435d8b3a 0x255e2c98ab488e7)) (q (w 0x2d24aec31f1c65 0x93462a412f825e 0x163c0f086c71092 0x103e207870292c7) (w 0x2e8c0f447038a9a 0x1c0e2c781e10e06 0x21fa4b3cbc51765 0x100c2d549698592))) (q (q (w 0x17bc021496f8b1a 0x25fe2f586f492e7 0x11c38a804319d6 0x16641ec8c7b1746) (w 0x2f24c0c18f09ca 0x15424c4c27900f6 0x26044c4801504f6 0xf645d18b75008e)) (q (w 0x138c0c78c7b0b32 0x12843aa45518ada 0x1cc6fc802f08aa 0xd3464180bb02f6) (w 0x11c2b68551031e 0xd360d08c7b07b2 0x12843aac5eb0085 0x33ac37a842907b2)))) (q (q (q (w 0x6841a6827b1926 0xf64023898909ca 0xd360c7856d18f6 0x262413d84291a8d) (w 0x26060c7856d008e 0x1cc09c802f0fe5 0x260464180bb02f6 0xd341ec8047031e)) (q (w 0x15441958c7b16ea 0x26062b684e309ca 0x260425384a11315 0xf641958b75069a) (w 0x15b427284e318f6 0x69c2508992869b 0xcac1ec80471312 0x31ec2718b7509ca))) (q (q (w 0x129e1a6818f0ada 0x1cc65e82570149 0x29605e80bb02f6 0x129c05284291985) (w 0x31ec1ec8b75008e 0xd341958551031e 0x16642b684e309ca 0x5ee1b48c48814b)) (q (w 0x95e6af826f1441 0x160433089670655 0x25821a6c4fd0dfa 0x16041c185c9179e) (w 0x82414e864686d3 0x24ac6af804b0486 0x1c3435883f11556 0x82618e870713be)))))) (q (q (w 0x32c2214c1431525 0x34ac12944a78a16 0x94e25382dd05b2 0x316216cc4e10605) (w 0x14a43c681e7035e 0x22f462888ad05be 0x33dc13285e70bda 0x8c71488b10452)) (w 0x774649850d0a16 0x6be44f81e103c6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1121528812863619279),(1,492781045625923436017268661065435272437774),(3,36271648864107700828045351),(4,616566985868173859837609050226),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(13,16711803015),(14,16174653470),(16,62871780292669494613074056),(17,46),(19,1121528813870252205),(20,515043509127709532471063355532),(21,6678442016945168629896),(24,5030634339535196795101708847538374),(26,116009685147786),(28,12987588770972836560928),(30,36573585072016539659739153),(31,1188999232510689289),(33,1753174),(36,71946493676246668789299004826024402958),(37,279805884528870633537433624608),(39,1121528264047386777),(40,62870636653080970997645448),(41,995415378846400626),(42,118211594543239),(43,13429720619805338624043),(44,4462667441652123926058495919726737),(47,1085494515131949201),(54,1950137255880548374),(55,936862535705043083),(58,53199119357152700186869899),(60,72846488535441069550313617),(63,2914918868503589281818),(64,136904701452441),(65,1062978718636040331),(69,23878683284360327426474001),(73,69521389070625237620080840),(75,86441553765684210439553055),(76,264946977058585738679398121486),(80,1085466478122246202),(81,968391028410359922),(82,16175046689),(83,136905573990551),(87,1080990363399692385),(88,91282533384915406173888526),(95,36574175444396339576037408),(96,29319698112943135964528654),(97,990912328638890130),(100,7583834161),(101,4949452671064026619587861047271456),(102,12987624771178794827801),(103,1117019161760940129),(104,297137347494716231541116469282),(105,66498963705985443386458250),(106,114363102060679),(109,1058466318552809536),(113,8597223194671103729866),(114,8412701704137785630834),(115,1058466323519627465),(116,827016490425324027076103684110),(117,8523382168583599734931),(118,1292566082363932698),(120,73751411801025943633633427),(123,71032915325062643820650635),(124,534854175943384603354314457224),(130,50180425894265383641185104880162127906),(139,50032074285083),(140,1072082975572320985181528924174),(142,9187564037178060767346),(143,136355549855856),(144,12986944727088460570656),(145,1292583126337929242),(148,8377647825138995449960361045000223),(149,579399463257248817460218814496),(150,117657945956491),(151,537328847096122236276697055372),(153,53199119357155448965939336),(154,10470162465),(155,55616380669045303061651592),(157,75263491412736369298186390),(158,136355549880457),(162,75264524660125465249964237),(163,19647258389713345988214801),(165,119857236664347),(166,11585361481450729627674),(167,267427390608980068933149515790),(169,136903963377778),(173,7181131819),(174,1121528812863610958),(175,1414190210337841178),(179,14631010459),(180,564567156841017982235245346930),(184,75264635318065312367788238),(185,579421832443488121039536513038),(186,390660774542806199975480254115423709274138),(188,75264524642111064458494120),(189,127008157278374),(191,66498963705985443386523794),(192,104581233684353502224728123),(198,2312459644815663473041492771258382),(200,75264635367604908268863694),(201,1080949679992610849),(203,70730204155692638603444256),(207,4624931670845772440949297649016846),(209,136905372663886),(210,8892389114798788903100),(211,136905372303390),(212,69823399137573463825432678),(214,75264155477499825353105424),(215,1085493411995680827),(223,5821333838919515698717910129434638),(224,194621209362531),(225,91819019944070),(226,94018043199622),(227,98416089710726),(228,124804368777350),(230,10552519480644684996630),(231,37887460552264118936831550390198853646),(232,14905419600110310195234),(233,92918531571846),(234,95117554827398),(235,99515601338502),(236,120410953392282),(239,72846304054485687295729778),(242,15705333875),(244,132505916514461),(245,1085496716772851885),(246,1324114368224616454),(251,1121515068901204082),(252,542281209391555010140188172302),(253,1360215733547810830),(256,27506087995559712257204238),(259,132506923532469),(260,153824247165823129813666153551805991354396),(261,1121531013564604623),(263,1121523315976634537),(264,72846451628441024945823924),(266,1117021914566713464),(267,72846451628441025751138484),(268,8486488641948709863502),(269,1121524965512462450),(270,1085496716705767562),(271,124259511984242),(277,75264192600716640591208646),(278,1053962164874338334),(280,11544125578),(281,34155991687204313848209440),(283,8560329705974331482318),(284,9187514494833447780466),(287,1058472919582457970),(291,129207784669357),(292,10551929459065653248025),(293,1058470170803470504),(295,72543223819644666194804872),(297,9187518997882849403052),(299,34156139369243294849949728),(300,72845344589573134576918664),(301,66496823744058005826723980),(309,109411771653779054783848495),(315,911220587444230069240163860512),(320,1040450275608494287),(321,19647221536763092773609498),(323,11585073224685896048666),(325,1378164161628233746),(327,968391028141899890),(328,8080646800015688802418),(329,12013690994),(330,98968060182643),(331,458071970269077539887304269856),(333,71032804604059206840533146),(335,1121528814205984944),(337,9187505468389987778674),(338,571993588077137183757495582822),(339,136902956515442),(340,9777071615334374522886),(341,7969808679346279465096),(344,75264635128894884081246356),(350,579421832443488117741001629710),(351,1085487371528036553),(352,1058471271926030543),(354,136904768463029),(362,75264044981721456765763698),(364,995415926857171116),(369,29319808793399880902377501),(370,594273482078760312271570026528),(374,117110606110834),(379,71335294367430789385797746),(380,9187564043225576104141),(381,702614321649295374),(386,9187505481584932495474),(387,69823878784447326914224270),(395,75264487735107172569833656),(396,130306826453197),(397,1040445326866129038),(398,12987016787981637378080),(401,118210990121095),(403,75264524642109967228846253),(407,1121528264315601077),(409,118761685901447),(410,995409880751382726),(411,12027736550504451858438),(414,136129065463146919049809389030130734678022),(417,1441271737995706424),(422,8892389116449331568754),(426,63169953139549035506647062),(427,123314123386405015691821122),(428,8412710712440176369806),(429,8892357582454437519499),(430,61146921975065661993044060364001869858),(433,279801350429790208583092281358),(434,10551830369978246414353),(436,9187564045425471873138),(437,1049459124130234482),(442,4888642616122395485350566311870578),(443,1058472919313989746),(444,117269494288334069109948482),(445,65289669010057027776749704),(449,9187541523578440188018),(450,15052948530999511834634),(451,39881586467469552325583787078661169178),(452,12175328519691929477130),(463,616563963442885807079053992070),(464,119860391796882),(469,1121520566794420338),(471,1080982118203474032),(472,1080925489327235099),(473,1080983764852793371),(482,1621353596187115559),(483,1080949679992578107),(484,9187505487633589010546),(487,1117024664419352673),(488,12322906976431257542726),(491,12322780866295170981919),(492,1245217),(493,1117025211356913779),(503,1364634672860545038),(506,131955220938833),(508,11142342363015744405542),(510,9187564045425471750222),(512,8855486620552029077654),(518,199027308986435),(519,8892393620596902437009),(520,73753145957113853959045320),(524,936862535235281035),(525,1017933926738837618),(527,279807093454649707523289243680),(528,62262926697441228669272078),(529,126452830773345),(531,118211795902578),(532,46849454574777929994330126),(533,120410819158130),(534,117112149532786),(535,120410953375858),(537,118211661160562),(538,120410684416114),(540,963886882650996851),(541,981901281160478835),(542,981902380672106611),(544,71032878373021099343364160),(545,8670996659618042208395),(547,8412683685340961161351),(548,7564079388915934544008),(554,65289410557456870878118033),(556,75264524628593670587252920),(557,9187532506481231732850),(560,29319845736439718850330655),(561,12322825909438941618190),(563,34155991763780352531103776),(564,1058466322848489614),(569,136905305669813),(573,1062978720179503218),(577,84122774093910),(578,1085496718316085297),(581,136903291977842),(582,136353804386393),(583,9187541518080613662834),(585,9187523509178924064952),(588,12322785372643577421855),(594,14508844000472858901004305),(596,129756399468732),(598,66496823744058005491163275),(600,136905574113449),(603,27808651527870649867649038),(604,1121528813870317781),(607,9187577556774378307793),(609,68916852369334729495330955),(619,247616118703174372530829410332),(621,1026942225773822109),(628,614088083290492036487918715022),(629,8892375604000712237256),(630,123314123386405014953541657),(631,124259244089458),(632,264946674421302480245042307086),(637,118211795427475),(638,129208120270962),(639,15705358563),(640,15436898419),(641,1062974317032202355),(642,297137346387844030374816833570),(650,8486470661086043594866),(657,9187518998982965002393),(665,3407841001077535926276414782881841),(666,129206643695786),(667,75264044963701557141061766),(668,127558852329543),(669,1040445877024596103),(671,13282196222757367775272),(677,1062978718233239690),(679,1080981568514555993),(681,131951865233469),(682,10551803340134145040398),(683,9150670557827942711496),(684,136355214287062),(686,101166211055667),(687,1103501769634365555),(690,23879015370789649801011222),(693,118761685827751),(694,1277985),(698,581900130225930512271197724686),(702,32947139713123221101887532),(703,1639371844329504812),(709,1058466322915647630),(712,1121528812594897041),(714,1085494517682217105),(720,1062978720179241074),(721,1121528813870227632),(722,1116976276981882910),(727,136905037152437),(728,8080637785666051260531),(732,7343088965789655503642497999257626),(733,69823399115032921807872115),(734,134705409843314),(735,134155586650226),(736,134704335839346),(737,134154512908402),(738,1441214007528095776),(739,1117027411990839411),(740,16712114290),(741,8486150848331855028246),(742,1053960524197421170),(743,75264192600716640591208649),(744,16443416690),(745,136905641074802),(746,1121528813870030962),(747,14362239040),(748,1116976274834137118),(749,16643940416),(752,986406529451376754),(753,1085488469898657973),(754,136905037152370),(761,264946674421302465400494309390),(763,8670996655769617293516),(764,579421832443217913857987264526),(766,65289927079803932852248712),(767,579421830155821637174204686368),(769,113813212414094),(770,529884281308211641963635851296),(775,1040449725315309682),(777,16643711040),(778,986405980031524979),(779,1117025213437550707),(780,9187451442237694853270),(782,136903292002418),(785,136903896244412),(787,14351864145614343323654),(788,1117022464725647475),(789,8043753311868605218931),(790,14508844018487257410486286),(791,14315123789751604543522),(792,14942159955973048975366),(793,114363102445707),(794,15089887040847405711394),(795,9187505487634125914247),(796,3514655),(797,3547451),(798,9187564041576308662476),(799,9187564043225643262066),(800,124259109585010),(801,3350797),(802,118211795632242),(803,247606446115881701997610811420),(804,3481873),(805,3514641),(806,3547409),(807,1040449725382910154),(808,19646778751849431402987537),(809,8892357580804700209309),(811,14832853025),(812,91282754871937933362118670),(813,2398346971400487747601),(814,120410617364513),(815,84122774093854),(817,1035948325248549011),(818,18777536180887004683810397234389057567),(822,1053963273782313099),(823,3547423),(824,9187564045425673175154),(825,14647165183078376472610),(826,8523377665534265466995),(827,14499591248083033849922),(828,1058470171139219594),(829,8412683688093565460615),(830,8744783628215493673102),(831,136353803870266),(833,3350823),(834,1085494517749563561),(835,2629935),(837,3481903),(839,34155991687194967395319822),(840,1031444175865364594),(842,8043465012764586795031),(843,3383611),(844,856711332602670283501880361034),(847,129207784136843),(848,15436791838),(849,8412701700842337722507),(850,3350845),(851,80273610948675),(853,986407080079966322),(856,3547457),(857,3187043),(858,8892389113700082729166),(859,118209111056522),(860,14647165200672710262850),(861,1837534626316075094),(862,14942313105852063088706),(863,15052993570294320398402),(864,3187015),(865,9187505489833484804210),(866,120958292951208),(867,136903963025522),(868,119860592492571),(869,104576031409769848825667615),(870,3318091),(871,1121528813870096557),(872,80273610948638),(874,1044962121573015718),(876,3481935),(877,3514703),(879,10552519480644684996622),(880,1085494517682217095),(881,9187564037178396377293),(882,981870487184056384),(883,15435751488),(884,3449175),(885,119857170497679),(886,684613670256779321),(887,75264045004242751826755698),(888,990895282450432033),(889,3383643),(890,16643981345),(892,72846340947968886107070640),(895,1035908187906162790),(897,1121528809977520273),(898,127008761258150),(900,594273483849566670856806195226),(901,70730683825120790760251596),(903,1121525513388925042),(904,127558852591785),(905,689133765914607712),(906,564565645203929936007949082760),(908,51683349887643250088689678),(909,113256140496911),(910,129207784661197),(911,1080977167783157775),(913,1562807901146923050),(917,684613670324084800),(919,1080944184179867760),(921,16376365117),(922,702641815480746012),(923,544759510679419236475584241803),(925,8671010171516301705330),(926,1116972981198831736),(927,1053922586415644778),(928,3579064710499651502097),(929,1117024664621359281),(930,1026919683100868776),(931,8412701699742826209419),(932,11806208973589243494429),(933,16376365229),(934,579422437386274564424498511987),(935,34156139261156903793066016),(936,3383659),(937,1080977166776803392),(938,1753209),(940,9187505488181733982322),(941,1058472916428152946),(946,136353804320784),(949,986406525491798130),(953,1080917242319331386),(955,702645112874147868),(957,684627416971264024),(958,981902930294153331),(960,963884129509785664),(963,8670960626972531286130),(968,282282671486287056044931940383),(970,136903694557298),(971,1116976276310319127),(973,9003029041347177382002),(974,927827290380279867),(979,126458199769116),(985,120958427046002),(988,74962293182703809685225672),(989,118761685409906),(994,14362239006),(998,1117022464725688435),(1002,124259378307186),(1004,13577312604387119996975),(1005,1121528814205984976),(1007,80273610948666),(1008,80273610948672),(1009,3579078226246335963158),(1011,927821796849270862),(1012,9187460451637516640371),(1013,1117010367413059752),(1015,981864992377716826),(1017,80273610948704),(1018,1876188),(1020,1058472920589443186),(1021,24181431311140196295327758),(1023,23879015370781403396653070),(1024,12765556771658043711519),(1025,616565172368709929706305740942),(1027,123615100291544634567647238),(1028,117269494144196338226946082),(1031,990912325082046578),(1032,1121528812259319953),(1033,1017933926738862194),(1034,29319808829428677921341469),(1035,11806208973589042167833),(1036,9150688572223633391731),(1037,132504909906065),(1038,121510196109427),(1039,122105197422654854925770786),(1040,136904365719666),(1041,2170378777931900061016850704842769),(1045,986407080079450226),(1053,1099002568590942322),(1057,8412701695891448356978),(1060,136905036890226),(1064,136904768422002),(1073,986406527370879090),(1075,136353804828750),(1083,8412701704137785655410),(1085,136354073329754),(1086,136903963148402),(1087,136903694680178),(1089,15436791923),(1090,10551893420373096783894),(1092,9187505472788839506034),(1093,16644751475),(1100,129208119894130),(1107,15168086130),(1115,136904365744242),(1116,8338910223695174844530),(1121,16644882547),(1124,74962256293718162583183475),(1126,126457662562382),(1128,136353267212366),(1129,1099007517198532722),(1130,1639370194860736556),(1131,74055229829061571216269427),(1132,9187559539074112217202),(1133,12322934001327489499206),(1134,16644882465),(1135,125359158403281),(1136,113813011112078),(1137,16644882646),(1138,3383583),(1139,2629919),(1140,124259243548786),(1141,101716705247376),(1142,569518312461471699435135221875),(1143,10551947470165694996502),(1144,86447346669357241903620118),(1145,94017909022854),(1146,1058459725644046478),(1147,124255217016946),(1148,1292568830941724704),(1149,52782665293851),(1150,8634067138824910782578),(1151,1026940026482163865),(1152,3383599),(1153,12986944725439260139551),(1154,1035947767907999771),(1155,990912328974811250),(1156,1121525511442636914),(1157,8855473062466563088465),(1158,1080943081916342302),(1159,571997215002210520882378014834),(1160,68916815462319288170643570),(1161,9187496482084272898162),(1162,1058466873409683663),(1163,74962256293719262832951494),(1164,136904365981810),(1165,1026940026280878283),(1166,8412692696942356586638),(1167,134156593750236),(1168,1026937277300465809),(1169,8412670174545636294795),(1170,136904768684146),(1171,1058473471284396146),(1172,981904029939548275),(1173,11806425149669892284448),(1174,8855419025868775497821),(1175,2482463),(1176,15369388146),(1177,1121520566325100658),(1178,986407080079573106),(1179,8412683683694915035271),(1180,15436791929),(1181,10551947470165694996494),(1182,86441775180659589822799886),(1183,1026919682631098536),(1184,1080956830509564006),(1185,11142315338119512449038),(1186,119857236893723),(1187,9664208929),(1188,118211527385238),(1189,72846267160992591470190726),(1190,14508844018487257410519054),(1191,11585609240453465915439),(1192,136905305546905),(1193,1121528814071357554),(1194,132506923630800),(1195,1098991022443438237),(1196,8523422700980246069390),(1197,1121523864993988761),(1198,136354006147224),(1199,19647258394216945615552526),(1201,1121528813064659058),(1202,3514721),(1203,1085497268072366281),(1204,136903694106681),(1205,29319845686888028321480733),(1206,2744623),(1207,132505044361392),(1208,2312459644815663563120083462258719),(1209,1753203),(1210,3416379),(1211,2580767),(1212,68916852360328629752225946),(1213,136905574121529),(1214,34154552733070276633559054),(1215,16643711009),(1217,136905573728361),(1218,3547439),(1219,125359158419656),(1220,72845455256526777952116872),(1221,16644751456),(1222,14315123807345938333762),(1223,1876156),(1224,16644751418),(1225,16644751390),(1228,564549020739889268130908872841),(1229,132506722107597),(1234,19647258394225192422604814),(1235,3383631),(1237,3416411),(1242,981904030141407378),(1244,111610095067270),(1247,990912328639307915),(1248,1035913683047817277),(1250,19647110820264355939139598),(1251,8892393620048891740359),(1253,14508844000472858901004302),(1254,923333041904107668),(1257,132505111175335),(1259,126454307012635),(1262,8855414550312466382990),(1263,3481969),(1264,8634058125577939419334),(1265,120960977551507),(1267,9150666051479267909830),(1268,1040445877024571527),(1269,11806208971939372072977),(1271,34156139369243293977493518),(1272,109416679050661412314103857),(1273,15839494205),(1276,11142315338119445266446),(1278,19647258394225192691040270),(1282,129206509478058),(1284,136355146301483),(1285,1085492868750647503),(1286,1058466322848465038),(1288,132506923581610),(1289,1026941125658230984),(1292,11806461196059701379097),(1293,3481963),(1294,32644945066126123295170586),(1295,15839494325),(1297,3416427),(1303,1058466323049865370),(1305,8892357563211104788625),(1306,131951059542065),(1307,1080943079768596527),(1310,1040449725315760270),(1311,94904624852840169098043423),(1312,8412710711340798935190),(1313,8412710711340798976150),(1315,125358889902268),(1316,103915929870492),(1318,8412701704141543784598),(1320,58828167438379),(1323,15839469781),(1325,119310837670039),(1326,29319845722916825407553568),(1327,12987016787981636993041),(1328,932353984919879819),(1329,134155184021661),(1331,129207314784410),(1332,1099010266179010764),(1336,118211594494102),(1340,120410617782426),(1342,114363102224523),(1343,127007620407462),(1345,8634067138824709456076),(1346,1585388571379564576),(1348,70730204160228680669446282),(1350,1121528813870252208),(1353,29319698112917294823981070),(1356,1121531012893655225),(1357,564565645462391544464620978314),(1358,1040449725517127830),(1360,114363102093451),(1362,29319845736440270149648410),(1364,129207784562893),(1365,111225344855148633803726895),(1366,29319698112943136233275424),(1367,29319698112917294823981078),(1368,13577312604388730871887),(1369,132506655146153),(1372,12987052816778052313120),(1377,118761685926067),(1380,127008023134343),(1381,8892357580805170086086),(1384,1589821252104241226),(1387,118761685926023),(1390,968389382498762887),(1392,70427603630808318149271692),(1397,14765400237),(1398,279807093454708262015361998880),(1401,1044962122311327951),(1402,1058460275534569670),(1403,85768417058849),(1405,136904701657257),(1407,1121530463808970968),(1409,127008761307271),(1414,34155991763778153507848224),(1415,129758143275051),(1418,9187455947488468992185),(1420,9150553451042149302470),(1421,1508759207657734176),(1425,1121530461929537689),(1427,8707921672962785788108),(1429,11142761224169368928294),(1431,1040450275608510671),(1432,995410430440046736),(1433,8523368657784717525126),(1436,136905372663977),(1438,134156593750204),(1440,16644882661),(1441,8892371096002165842064),(1448,9187564043226314367183),(1451,16712007861),(1454,16711876789),(1455,1121515066015154206),(1457,1121523315976560841),(1459,75264487762133718606119112),(1460,120960977551387),(1462,9187541523578440220872),(1465,34155991687204313848217632),(1466,1085492868750647441),(1468,544757697290793403921059741836),(1469,118211594018951),(1470,1085494518219423945),(1471,69823878784447326914666650),(1472,1085496718115152076),(1473,1121528264047395029),(1474,932356186828841099),(1479,901329760518984575619112189995),(1480,29319845722916825340444701),(1485,8892389114799460065487),(1486,127558852665479),(1489,125359158263965),(1490,123314123386407213708361757),(1498,1085494518957662409),(1499,136354878668890),(1500,1121523315976626377),(1501,118761685827737),(1503,1040450275608436886),(1508,1085496717242679497),(1509,29319845686869884500394006),(1510,127008761372807),(1512,11584848044703789326362),(1513,1040449725315375251),(1514,132506923581629),(1520,1044962121640239302),(1521,134156593627341),(1523,1121523315238314134),(1524,1085496717980852429),(1525,1121523866068074712),(1526,8412701696994047139994),(1527,8671005660219488985293),(1528,11585037196439035723823),(1529,1121521666105204940),(1531,127008090284167),(1532,129207381631133),(1534,8560329705974532849870),(1535,1121521666105114777),(1537,1085496712611577990),(1538,7969754636150751019153),(1539,129207381868717),(1540,91276150149420264703877134),(1541,941365585442832528),(1542,932356186828923019),(1543,1121528813870399704),(1545,136904701575337),(1546,19647258443765338347929626),(1547,1085487920612253835),(1548,98416425255046),(1549,8412701700842472407194),(1552,123616834470152191827386402),(1557,1121530462130725015),(1559,1121523315305160857),(1569,7711671320714378879023),(1570,990912328505090187),(1571,121510732496924),(1573,1040455773166624934),(1574,8412701699742960402574),(1577,8855432564711244300430),(1579,125908511481958),(1580,19647258394225192691089440),(1581,1630414672719790122),(1582,1044962121573064870),(1583,128107534688406),(1587,120410080518298),(1589,129758144512172),(1590,1121528813870399654),(1592,1035947225669755014),(1594,129207784546474),(1595,113259361722383),(1596,13577312602188029632529),(1597,1179681),(1598,113260167282715),(1599,131951865233435),(1602,12322934001327489499150),(1603,113253993013263),(1604,1059696320886729280101571313679),(1605,98967590600762),(1608,98967590600734),(1609,98967590600768),(1610,75264044968212307621019794),(1612,8855473062466562695215),(1615,995415378779332754),(1616,1121528813870317752),(1618,119857237172282),(1619,569517102945257196904988704902),(1620,132506923630768),(1621,12322906976431257542670),(1625,134156258074829),(1626,1058466873409249419),(1627,117112015798416),(1628,8117346603139205382289),(1629,117660160565278),(1631,12987016787981905813536),(1633,1085466478122246174),(1635,13355929156955920621615),(1640,129208119345182),(1641,15771574302),(1642,8634058125027780444298),(1645,129207381893308),(1647,1855536378965327904),(1648,129758144315435),(1649,120960306487484),(1650,66797320966296613190762528),(1654,112712022630541),(1657,1932097572630626336),(1660,103916265373852),(1663,1035890043547951183),(1664,66498483964537087903039633),(1666,1116991675178483832),(1667,8671005660219421343883),(1669,13355924648408021327914),(1670,128103306305670),(1672,124806650757288),(1673,1026919682631073959),(1674,4787193425973211725245748555784332),(1678,1012654900665982928595003260938),(1680,1044962121572728967),(1683,118207633670168),(1684,127001244287006),(1685,136904432885932),(1688,1053941280395296874),(1690,927840490828922958),(1698,8043483057952845250653),(1699,98967590600800),(1702,117657945194519),(1703,225322920576877649162462814222),(1704,264946673867810079443064709137),(1705,1035926881885814886),(1711,11806425149670160719904),(1715,262473514905463726972644950026),(1716,2398328957001978265617),(1719,131951059410991),(1721,299613830707999702000601530415),(1723,86441553675605619815735313),(1726,8080601732130087682126),(1727,91284746525813397331984424),(1728,1058466873409659027),(1729,1085494517749383337),(1731,12987485162342346924063),(1734,1022604971449958754996294475818),(1735,1044962121640239305),(1737,1121530463808970936),(1746,702640713217089569),(1747,1085494518286573769),(1749,11584825526706189361181),(1750,1040449725517127703),(1754,3579078221848289452046),(1757,1053967118582825098),(1758,1085497268072161446),(1759,1360184397399375886),(1760,1085496718114914480),(1761,1099003668102447292),(1762,122406174417886809864421391),(1766,132506923434160),(1768,103915124400186),(1771,13825064993),(1773,16644882462),(1774,70730683838633239379574991),(1779,136901546549337),(1781,1080962878159519856),(1783,594245071879327059109264850984),(1784,120410617389210),(1785,515043810768819082324989821067),(1786,5050884557557899726109563908374667),(1787,126450683093025),(1788,657601420891791393),(1789,1121528813870252237),(1791,5301854223),(1792,1026919682966642856),(1793,12322861933837510909966),(1794,113253590360079),(1796,1080992560945946667),(1797,128658296430698),(1799,8855121781696299016225),(1800,126458468679770),(1805,981883686357368922),(1808,136353804419100),(1809,136355549724784),(1810,1058470171944542346),(1812,132506923581612),(1813,596757829619378413292138127536),(1815,16644882490),(1816,86446239531406310368337942),(1818,124808999395466),(1821,136349106462736),(1823,86447051521447660141928462),(1824,136355548913776),(1825,131956831314032),(1828,1040450275608486038),(1829,75264524642109967430238414),(1830,86446239810629487265308694),(1831,9150553451042148909206),(1833,9150553451042149302343),(1834,1080980472493310064),(1837,8670987639219748421766),(1840,131956832125040),(1841,136355147202666),(1842,435805674616520401644369838214),(1843,8043483056850581823504),(1845,954879131560116373),(1846,120411020517523),(1850,8671005660219421368459),(1852,100949475383920686996774982),(1855,16644882496),(1858,94909827478717237681414170),(1859,118761685377159),(1860,12765561280206010277919),(1861,136354878570574),(1863,264946673646399610962649014286),(1864,15704342561),(1870,14630469665),(1875,1062978718233100426),(1876,8855419053355559501905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6be0d782ef131d 0x2d04253c2b310a1 0x13843cd869115e6 0x24c430d898f0606) (w 0x144428581e3035e 0x143c286832903c2 0x39e444841af9066 0x1b6c579883b10de)) (q (w 0xfe4428868d0fd6 0x149c0f382b5065a 0x1434288850b0a52 0x7746498931113e) (w 0x6bc45a81e103c6 0x24c428684a6856b 0x22c411482b51682 0x20cc287850b18d6))) (q (q (w 0x1fd215ac1e10046 0x7840f1898f05b2 0xca62658cbe85b3 0xfc41fc896d07a1) (w 0x149c43781e7065a 0x17b44568c570a52 0x324c286850b1122 0x227c0f081e303ba)) (q (w 0x8c11481af116a 0x22c416c85ef1102 0x784287850b18d6 0x256a0d7c2b51066) (w 0x37e43f941dd85be 0x78e63d809b03c3 0x339215ac5ed085d 0x243449281530a62)))) (q (q (q (w 0x17b42138acb0fa6 0x1b44033847108ea 0x1d5c0d8802304da 0x108c3eb87cf0f7e) (w 0x1a840d7802f01ba 0xbd4444879885b3 0x1ef411489fd05de 0x1f144c98cbb1a52)) (q (w 0x1efc3ab81b104da 0x3740428115035e 0x18321fcc023005e 0x6bc07b82bb11ae) (w 0x1d5c693803d0fae 0x1b44033864f07ce 0xfe423880230f7e 0x3de06e82d9005e))) (q (q (w 0x79c3e985310d1d 0x129e6258b5115e6 0x1f5c25380f703c9 0x193c1f38d27007a) (w 0xbc1fc86d100ce 0x1d5c3df826d05b2 0x3de04280dd0046 0x1f5c07b82bb10fd)) (q (w 0x193c69383e7007a 0x1efc16c83f908e2 0x8c36880670eae 0x264a01ec0dd005e) (w 0x26d464f843d02a6 0x6c4c940f781ba 0xf216cc0dd022a 0x1f2431983e51242))))) (q (q (q (q (w 0x10ac32f839907f3 0x6bc3e282d901ee 0x31340a18c14894f 0xe643ab803d04da) (w 0x2bdc69480230452 0x1d1c3cc82f50f92 0x1f1435084a70676 0x197c3de87bf01ee)) (q (w 0xc1a01ec1af05b2 0x3dc215803d0136 0x1f1416c865f0d42 0x30ac2dd403d835e) (w 0xa0457f84150136 0x17b42f387cf0fae 0xc841928427089e 0x11c406e83330da2))) (q (q (w 0x2b4427a40f7807a 0xd6c4918aca85b3 0xadc41044a7835e 0xade1e784ff10fe) (w 0x129c19989210502 0x2fc3eb44e3835e 0xa041b88023124a 0x10ec271890d056e)) (q (w 0xe3c1cc839b0656 0x43c1ec87c90f7e 0x1b4407b84a70fa6 0x11d406e84710666) (w 0xf7a253c1af007a 0xfe2271c09b1242 0x11d436880f7094e 0x37401e84710666)))) (q (q (q (w 0xa8c39e403d835e 0x75c37f85ed0bd2 0x26c0e986b71666 0x11c419980dd07ca) (w 0xf9c2ce40f7835e 0x398c2b983dd0aee 0xb2443f8e2f1286 0x277c51b892b11e6)) (q (w 0x2394354866b0d16 0xada1fcc0850316 0xf641fc88470882 0x2b2c087833301f6) (w 0x47a15bc023035e 0x213c70789c512d2 0x21408780fb056e 0x6bc56580231ade))) (q (q (w 0x3174298859e856f 0x19ac0f38e0913be 0xf9c0c589cb0c5a 0xadc140823f07b2) (w 0x23cc042810f01f6 0x8c6b784710666 0x6bc565803d01ee 0xa0453f8c1a856f)) (q (w 0x8a47054281835e 0x14042f688350582 0x79c14083f9835e 0x18ac63d89cb0c5a) (w 0x27c6b782b700c6 0xccc07d8acb0046 0x21401e80f708e2 0x36d43d04281835e)))))) (q (q (q (q (q (w 0x230a15bc845108e 0xb240f284591896 0x5f415b89c5123e 0x43c1f381b9082a) (w 0x16c4e581e7084e 0x1144227844d00c6 0xa041908325084a 0x8c07d847101ee)) (q (w 0xf740d78085007a 0x63c0be8134882b 0x9b473384f4826b 0xf9c0be82b71886) (w 0x239438083dd0372 0x8c09a818b082a 0x43c07d806300b6 0x1094042803d01ee))) (q (q (w 0x27c140844d08a2 0xf9407b84710666 0x3de0ac812280b7 0x48e3b3875d1c62) (w 0x4d61be80170732 0x382c2f689431069 0x167c13b85048503 0xcac50583531c12)) (q (w 0x6f41f38281084e 0x8043f74281835e 0xa041cd83970fbe 0xdf420b8651094a) (w 0x1a2c4ef8d69053a 0x2a412088e50d52 0x21c1b2866b0c92 0x4d432d826d07ce)))) (q (q (q (w 0x8044124135882e 0x1d7c1cc8087108a 0xdf420b81350fc2 0x16ec53f82a4826b) (w 0x4d4599856b0a26 0x16c30183e318f6 0x37401e84710666 0x3dc477413581f6)) (q (w 0x26e409a802281ef 0x4d602d84710666 0x90642280f71049 0x29a2140c5ed1069) (w 0x2484205844f089a 0xe3c09a809b07c6 0x4d60d7805b0736 0x1f7c07b82b50fdd))) (q (q (w 0x2ccc3bd86ff0332 0x16c1be81350fc2 0x3ec2388333021e 0x16e01e80dd082e) (w 0x37408a801b11c5 0x17c437f413580b6 0x37409a810b0906 0x29fc215832a826b)) (q (w 0x283406a860303ca 0x3560d7802f0a5e 0x1c0424684f71315 0x23bc1ef88e507ce) (w 0xddc43d8991074a 0x35421b843d064a 0x72400d802f0216 0x37407d81350a5e))))) (q (q (q (q (w 0xbe01a805b007a 0xbc0d0871307b1 0x16c01e80dd0f02 0xe640f183e4805f) (w 0x29840be40d58016 0x2c0f18c7b00e6 0x5f209ac56d031e 0x4d20ccc06100d6)) (q (w 0x35464f843708a2 0x1ea41148bd081ab 0x12ec4228895105a 0x52c33389751356) (w 0x196c1204135839a 0x60c0d982ef0246 0x1ac01181350332 0x3ec1be839b00c2))) (q (q (w 0xf409680d5082e 0xbc21b8451193e 0x191a091c0dd00b6 0x194414e81fd044a) (w 0x196c1368d69094a 0x209441b8b850eba 0x4d601188310fba 0x19442f8818d1089)) (q (w 0x63601180870452 0x213432d82ef05d9 0x1db20fec023031a 0x1d9417782b1035a) (w 0x28fc17582850be2 0x1dbc3b3822902b2 0x38c4333897503fa 0x5b409a80230086)))) (q (q (q (w 0x17c42e54135970a 0x23cc39b823f05de 0x2c5c2813507ca 0x172a09ac0230086) (w 0x26420b6c84b1382 0x54c0c0c89b0302 0x26ac02185eb082e 0x48c09a81cd0cce)) (q (w 0x10dc21e8451089e 0x35407d89b5193e 0xf402d802f025a 0xbec3b4412381ba) (w 0xf941f3808509ea 0x2b2c0118d6f0c66 0x6bc271412d835e 0x1c3403683e4826b))) (q (q (w 0x303426384cb025a 0x319a036c399026a 0x10ac036812d82c6 0x37401e80d501f6) (w 0xbc091839900b6 0xbe02d80430bde 0x214c11f8a090ca1 0x10c2f588e30eca)) (q (w 0x1b616f887e80b7 0x1ba4236848100b6 0x1940c580230cd2 0xcb420b80850136) (w 0xe6462680430732 0x31ea091c1af097a 0x1d1c1b3836d0042 0x6bc091818f0ada))))))) (q (q (q (q (q (q (w 0x5b610c816c8247 0xc1c33e85e500b5 0x8c2b685f102da 0x131c031806902c6) (w 0xe641e6842b0246 0x10c2f781af0086 0xdc08a803d01f6 0x16e017847501ba)) (q (w 0x734091c1b30959 0x26420b6c1870286 0xbbc03681ad9d0a 0x59c11f81b302fe) (w 0x17ac0a1806b00d2 0x48c036818080d7 0x1bd2035c5eb00d6 0x105c035412380da))) (q (q (w 0xc841a8804308a2 0x26d464f843d086e 0x48e091816c80d7 0x17ac03586fb0cde) (w 0x10dc0218451136a 0x48a035cc9f087a 0x17ac035869d0c72 0x114464f89b50086)) (q (w 0x359a035c437087a 0x22ec07b818d090e 0x21ec3b2898b1d12 0x1ba4236867f0bd6) (w 0x38c433386691356 0x105c1e680430046 0x31ec21f804d065a 0x10dc21e806b00da)))) (q (q (q (w 0xf407d805b136a 0x11d406e8037022a 0x10f4488405b805e 0x75c0ea847503a6) (w 0x374017803700b6 0x74c3f5406b835e 0x10e2036c1d703aa 0x7540e982a3062e)) (q (w 0x2091c1af03ae 0x48c636840b18e2 0x1cfc1148651002e 0xb7c3ef8e250046) (w 0x1e043f981a100da 0x16c01a806b0392 0xbc23a8037022a 0x606e80fb007a))) (q (q (w 0x15b200bc8f110a5 0x14a017c18f0332 0xd619284df0876 0xde5f481af0421) (w 0x252a01ec1af0655 0x6bc48d405b835e 0x1b60d788fe80d7 0x261a08ac1af1485)) (q (w 0x6bc49b4123835e 0x5b60d78a9a82cf 0x520bfc1af122d 0x6bc0094015835e) (w 0x3e0d7800e8027 0x2fca0c0c1af16d9 0x6bc5b3418d835e 0x7360d78b808333))))) (q (q (q (q (w 0x237a0eac1af0d85 0x6bc26d41d7835e 0x8460d784be83fb 0x2932112c1af17fd) (w 0x6bc5d14241835e 0xac60d784c2854b 0x256215ac1af088d 0x6bc6264317835e)) (q (w 0xd460d787448657 0x24721a9c1af1425 0x6bc5bf4365835e 0x10560d78a0a874b) (w 0x210a21bc1af1929 0x6bc5234439835e 0x10fe0d78a40887b 0x21da1c1c1af0705))) (q (q (w 0x6bc4444447835e 0x1e60d78078889b 0x37d2227c1af127d 0x6bc5f64451835e) (w 0x11c60d787b888b3 0x392241c1af1595 0x6bc14d40e5835e 0x121e0d789788537)) (q (w 0x243a252c1af1465 0x6bc5ba44a7835e 0x12ee0d78dc2895b 0x73a1cfc1af073d) (w 0x6bc48841cf835e 0x6960d781a4897f 0xc120cfc1af033d 0x6bc1ac4305835e)))) (q (q (q (w 0x130e0d78e0086b3 0xc1a26dc1af1241 0x6bc5cd4307835e 0x110e0d7844289c7) (w 0x19ea1fec1af07f9 0x6bc6894505835e 0x124e0d784928a17 0x14da286c1af0d45)) (q (w 0x6bc31e450f835e 0x14de0d7867c8a23 0xa8a2a8c1af0c6d 0x6bc3ac42a3835e) (w 0x16660d786ee8ad7 0x13aa2ddc1af0ca5 0x6bc37c44eb835e 0x18de0d787468b97))) (q (q (w 0x200a0a2c1af0289 0x6bc0b4463d835e 0x85e0d7821682d3 0xb520efc1af03bd) (w 0x6bc39d42d5835e 0x5e60d781788c8f 0xb02018c1af0061 0x6bc2fb42c1835e)) (q (w 0xf260d783c88bef 0x22324c1af1b81 0x6bc1ba4009835e 0xd6e0d7835a86eb) (w 0x1c52328c1af1331 0x6bc1a64653835e 0x6be0d78368869b 0xda61cc838f086d)))))) (q (q (q (q (q (w 0x1c21c7c46f18e1 0x18e4054818902de 0xf1413040718c96 0x190c38b80710d1a) (w 0x15ec2bc86bf0cee 0x11142ce859f0a12 0xfa038c27106c6 0x6ec01280c50552)) (q (w 0x9840c581890156 0x2614337864d0232 0x297c27a80710e72 0x14640f6403f84e2) (w 0x3140ff86310d02 0x2ac2cf81bb004a 0x277c130818b0312 0x1c1c4c2866f0c9a))) (q (q (w 0x96138803f0e1a 0x159c01fc229104d 0xc5418886891446 0x1c44a1882680e3) (w 0x2cbc0008e4880e3 0x2ae0d0885a8153 0xbe4062c18d0151 0x13f45f486468233)) (q (w 0xc4c188880082df 0x45407d8bca83db 0x9c605587c083ff 0x20fa154c5c91305) (w 0x236c42d427184e2 0x13f416042f98db2 0xd4c073829086c7 0x2c6a148c42f072e)))) (q (q (q (w 0x1e8c46d83f10356 0xc3c26584e110b6 0xbd460a41ab8622 0x15b441387a30452) (w 0x217c41f814302c6 0x87c22181c4878b 0x10de27e8397047e 0xc94221c4d90331)) (q (w 0x21c3b083070636 0x20341378071010a 0x6c21b885f0f82 0x17ac432883f10aa) (w 0x215c43085f110ba 0x15dc0d585e48637 0x288c41f83150ac2 0xc4442d88db0dae))) (q (q (w 0x10ac4994437861e 0x1a9c0fa8705007a 0x22dc1258391073a 0x217c27e821f15f6) (w 0x219442e831b086e 0x218442b85eb0be2 0x7540d581528637 0x10de430831b107e)) (q (w 0x1a9c3e08d870f75 0xfc441f81ab0cda 0x217456489a70e02 0x236c21b88650bd2) (w 0x2184187831110b6 0x8fa0d5c31b085e 0x87c3538863073a 0x217456481ab09fa))))) (q (q (q (q (w 0x10bc21b88650bd2 0xf9c0ff41ab8636 0x120466f41ff8996 0x1a9c0c487bb11ca) (w 0x7fc2c58aa1010a 0x132c0a187c10342 0xe5c48a8a2f15ba 0xc6c217885b107e)) (q (w 0xf1221bc1ab10aa 0xe642f0880d04de 0x10dc2e680550d4e 0xc6c21781ab10aa) (w 0x1f020d5c83f10c2 0x36940a18aa103fe 0xe644df86370bc2 0x216c41f835b182e))) (q (q (w 0x20320ffc42f0356 0xc3c0a187ff012a 0x20fc3e081a10622 0x1594406431b90b6) (w 0x68418d844701f6 0x20fc188830f0f82 0x7fe0ff885510b6 0x6ac3c383910399)) (q (w 0x129405b431b920e 0xb41db83bd0ec2 0xe8c20d88130e82 0x13fc240847f10aa) (w 0x2b24415811300aa 0x1f040ff885b0ed6 0x13140a189070356 0x271a016c31b085e)))) (q (q (q (w 0xe8c23f8319076e 0x1734088821f0cc6 0x241c18d802d0d4e 0xb60ff842f0356) (w 0x111c21f84df02c9 0x7fc21786a70226 0x137421f40b7805a 0x10bc01680b70222)) (q (w 0x2de2f58856805b 0x5bc1ba41ff805a 0x10d418c431b8ce2 0x1e0c3ed86a7044a) (w 0x132c08083e7188a 0x1204279846d1206 0x216c41f81a10626 0x6c4b287210dd2))) (q (q (w 0x1c9436d83d710aa 0x217c41382290ace 0x215c2f8885d0636 0x203418a81ab005a) (w 0x21943e08311061e 0x1054004431983fe 0x215418c863f1672 0x159c39286db07ae)) (q (w 0x217418d885f0452 0x219440688270be2 0xb442b87c103fe 0xc54188830f0356) (w 0xb62a089248013 0x6ae189831105b1 0x7a425f8d1109dd 0x132c26887a30f66)))))))) (q (q (q (q (q (q (q (w 0x1f020ffc00910b2 0x20fc0ff81ab0342 0x20320d5c00910b2 0x1b5c5118567007e) (w 0xc54188830f07a2 0x2da01fc00910b2 0x226410b41ff8152 0xc6600482d989fa)) (q (w 0x20343e080ab12e1 0x144c0048859107e 0x2154413831910be 0xb6016886503fe) (w 0x226450884c31b99 0x2da055c4fd1566 0xfc2968855068a 0x6ac42f854503e2))) (q (q (w 0x216c1f3802d0ff2 0x1d840d88aac807f 0xfc20a84ad10aa 0x20fc188830f10ca) (w 0x216c01683e70902 0x214469587d4807f 0xfc2a0811d0d8e 0xb601681d706de)) (q (w 0x1f04114872303d9 0xc541888827007f 0x203405bc00910b2 0xb4055885f0357) (w 0x21742f88856805b 0x2f8c0c641b1805a 0x13ca0ffc5c902a6 0x68c3808481014a)))) (q (q (q (w 0x14c25a83cd0de6 0x17a443281ff0996 0x2442c83130622 0x216c0d8802d10ba) (w 0x1f041388200805b 0x8040ce87608363 0xa4c320419d8f82 0xe6c1c686a7007a)) (q (w 0x22dc5b18afb0496 0x203405b885f09fa 0x219400d85f110ba 0x2de42a88570bd6) (w 0x14dc26d8c530bc9 0xc6642a802d07c2 0xc4c18880850361 0x6c6413800910b2))) (q (q (w 0x1f0413880fb01ed 0xc44213849b08f2 0x2442c88270626 0xa4c219848a84e3) (w 0x1a9c0c687ba8637 0x6c418c839b071a 0x2dc13888550036 0x9c401f885e84e3)) (q (w 0x216441383150622 0x217201fc80d0012 0x217c1cd8a3d0bd2 0x219405b88550356) (w 0x26c0ce41ab807e 0xc4c18881ab010a 0x209c0048859107e 0x38d44f3419d90aa))))) (q (q (q (q (w 0x21740548345062e 0x21940ce81b10bd2 0xb442a80b7007e 0x7b417c86f6807f) (w 0x2442c8311061e 0xb4430803f104e 0xbd46d540098f82 0x242f6885c805b)) (q (w 0x2de2f78856807f 0x80407d8085062e 0x24189831101ee 0x216c41f87c10342) (w 0x1434353419d807e 0x28f4075864f01ce 0x219442b801b0152 0xfc00485e70bde))) (q (q (w 0x39e0ce8859072e 0x17bc1f3864f10ad 0x24540a184cb1796 0x39c07d8001145e) (w 0x20fc3e081a10012 0x21641cb803f10b6 0x1312073c827033a 0x7f41ce839102da)) (q (w 0x21643d18be708b2 0x219442b81430292 0x17bc07d87ff0402 0x21542b280950bce) (w 0xc44187882701ce 0x1f040d080090626 0x39e01f885b107e 0x209a0cec5ef0011)))) (q (q (q (w 0x1a9c158885901ee 0x215c08880a9068a 0xc4407d8001033a 0x20fc3e081a10626) (w 0x79401f8b0310b6 0x1c207bc00901ce 0x2192038c83f04de 0x1c44308b510bce)) (q (w 0xfc42f8317010a 0x3dc05b800903ca 0xa7a05bc0e70012 0x31b42bb81e71b7e) (w 0x26145118861081a 0x1b7436b807110ca 0x21541eb80950bce 0x39c42f81e5016e))) (q (q (w 0x1f040048311061e 0x2712004c80d007e 0xb7c1ec878b0202 0x62201fc7c90592) (w 0x3472038c08f02ae 0x7fa047c00901fa 0x17c402180b780a6 0x2d746098c9281cf)) (q (w 0x3de2c48587031a 0xa6014824d04fd 0x4060c388e70611 0x18820abc8f90311) (w 0x79c1778dbd0246 0xf20cec2610616 0x5ec21284590722 0x6ae5fb8ac903ea)))))) (q (q (q (q (q (w 0x5920d8c4250079 0x14520b2c4c713c6 0x7b6219847f0672 0x1de20ffc2a50c41) (w 0x3b40c340cd819a 0xa7e16e885084e3 0x244a158c15904e1 0x44407542f98faa)) (q (w 0xf43238bbe861f 0xd2c0fa83768623 0xe5447481c48627 0xc4463a858708f6) (w 0x71618984fd09de 0x81a188c0fb062d 0xcb455642078d6a 0xc6624484f6862b))) (q (q (w 0xdd663f87410ee1 0xdde36e846309ed 0x71a103c207042d 0x17b4021841b11d2) (w 0x317c36a42178be2 0xe8e5448a3c872b 0x148a1dec34513cd 0x177401e43c585be)) (q (w 0x10de3228e4e881b 0x10fe08f8e410eb5 0x29c40c6839106a5 0x38406c843f08f2) (w 0x39842f7875a887f 0x85a21fc43f110e 0x4400688c109fe 0xd4c1be807e88db)))) (q (q (q (w 0x1ec40ca80e10286 0x2f4c43a87d302c2 0x11fc538832d08da 0x229421f80e101b2) (w 0x2141f2871e80ff 0x159c2aa852506fa 0xb2450d8639058e 0xbac141869b0d3a)) (q (w 0x23dc4638e0909f2 0x37c06c81430eb6 0x154c3d888390fa6 0x8c0b0884f0326) (w 0x17bc03f888681b3 0x10fc27f407f81b2 0x36646085ed043e 0x37e0f6839706a5))) (q (q (w 0x388a03fc07f01b1 0xa4c07285c30b92 0x90206cc07f086a 0x17bc4438431075e) (w 0x1fe03f801101b2 0x122a06cc26513f9 0xbbc17340e5886a 0xe045c78d0a8327)) (q (w 0x21d44b888c6832b 0x1fc44b860f038a 0x22943e9884f0342 0x20e40118e230a26) (w 0x41c452800d079e 0x2084290885083db 0xb9e16388d90483 0x7b4083829305be))))) (q (q (q (q (w 0x44418d843683db 0xc6e0f682930866 0x208406e8d2b05cd 0x132c711848b0d8e) (w 0x924472870109e6 0x1e4c18d88870a9e 0xa4c42781a103da 0xa9206ec8a50fa6)) (q (w 0x2431841ed808e 0xc6e00484d68493 0x1af21f2c0090d71 0x244c644358012) (w 0x10fe00486be886f 0x189a236c0090ced 0x24403447b8012 0x12960048d728913))) (q (q (w 0x15f225ac0091b89 0x245d244c38012 0x126004804889af 0x4a226cc00909d9) (w 0x241ab41298012 0x5d6004817486af 0xcf21bcc00906f1 0x24012433d8012)) (q (w 0x962cb80ae8013 0x2be05489291539 0x51c3b884db1541 0x50c42787d30aa6) (w 0x208c45f44ed8046 0x341c64c89c10eda 0x20d442587ad0432 0x18c0b18143079a)))) (q (q (q (w 0x17940d642198046 0x8c6af86a90d2e 0x14264f980430bd6 0x1efc42380870011) (w 0x1424004c75f109a 0xf8429b830707ce 0x1342f88219047e 0x1a40a180430732)) (q (w 0x15b427684bd00c6 0x10bc011842b02c6 0x1a420a83e080d3 0x1a6215839900c6) (w 0x1d944c88149028d 0x120a043ce211326 0xe64264842b074a 0x51c2f8876c8433))) (q (q (w 0x20d2183c14905ea 0x1e9c18383a58be2 0x15b437386a10086 0xc2a183c0230086) (w 0x138418344839812 0x131c2f08c170432 0xffc00442198732 0xcac04d80db0ebe)) (q (w 0xe6402688471016 0x2d206dc219109e 0x136c31b807306da 0x31ec2b680d503c6) (w 0x4400580db031e 0xe64264842b0bc2 0x78c26d8df281ab 0x15b431b894707b2))))))) (q (q (q (q (q (q (w 0x36e008800b031e 0x319a1b6c3ff0eb9 0x1ddc3da44bd8732 0x26941e382f512fa) (w 0x249407c81e70c0a 0x75c1b8837314fe 0xc1c51a833b07ba 0x3e600880850046)) (q (w 0x3e2183c3990655 0x12f4183809b036e 0x36c10c80010bc2 0x131c264842b01aa) (w 0x238204dc4390732 0x35604d80630732 0x1f443b781471099 0x1a406a835281b7))) (q (q (w 0x7ea034c3990136 0x8c3df875704da 0x1da40a387c88137 0x28f41fc40d5908e) (w 0x1efc3de8c150f8a 0x18c0a180690732 0x17bc51e804281f3 0x51c3ae8c1507f2)) (q (w 0x18c0a180690732 0xf7207ccd6f01f2 0x409184871292 0x16c426484c703b2) (w 0x6de03483990022 0xce41f1836f08ed 0x213a10cc81d0246 0x12a417780f90012)))) (q (q (q (w 0x14dc1f3841509b6 0x10942b68aa111c2 0x140416082190982 0x1a41cc804d147a) (w 0x6dc03181630046 0x396a004c06912e6 0x240e480091b02 0x10bc262406993c6)) (q (w 0x6de020844881f3 0x87210cc4170401 0x20e20185830106 0x269c130851d07a9) (w 0x87639c8731130a 0x146428b83ef04c1 0xad210ec21d0b3e 0x15fc66342b58226))) (q (q (w 0x23941d98186860f 0xcae257819b0caa 0x37ba1b8c3b10fa5 0x8f410284cf099a) (w 0x1aa4380830d09e6 0x4041af88e50542 0x4941b88aaf030e 0x1f4c0cd832b024e)) (q (w 0x1002080c84f092e 0x2132092c9250f2a 0xc3412e812794a2 0x182c35889850592) (w 0x13dc29885190e1a 0x11ec3174187961a 0x20940d087bc8337 0x1ec1808184840b))))) (q (q (q (q (w 0x976688824a847b 0x17da150c3f103f1 0x342195c0a912ba 0xc3418e829d06c2) (w 0x34635487010616 0xd7e17f82a50bc5 0x21d21b8c3fb06f1 0xdce132826f151a)) (q (w 0x12e21ccc27b1b05 0x72c17e43b18936 0x133c26c833d0d4a 0x1b0421b41cb81fe) (w 0xf541e9833706fe 0x72c27a8701134e 0x46c186830904e6 0x1c449d818b01fe))) (q (q (w 0x125424886b10cde 0x2ac2038c3f11b6a 0x9d4139853f0986 0x167412180d08397) (w 0x1aa40e5830b0b3e 0x62419b88e5000a 0x11b425986c10e2e 0x32ac09084f5086e)) (q (w 0x1c3439c83d507a6 0x125424880710dba 0x207c011400587e2 0x124424a84c280e3) (w 0x1ce418e84f51556 0x25413780490e1a 0x45c422412187e2 0x43402082aa822f)))) (q (q (q (w 0x7de24d81f68397 0x8f6077823d0029 0x1162139c33f0079 0xf0c05942758726) (w 0x6dc03640bb8176 0x63c48383d918f6 0xf620dbc76b1056 0x20ac0db81fd0942)) (q (w 0x179c37a41b78ada 0xf640db84a303fb 0x3c1a0837a836f 0x1ee03e807b007a) (w 0x1ec155ce870169 0x72c09c813f01ea 0x31ec0868041036e 0x6de0c783d90ada))) (q (q (w 0x31ec0c780410555 0x3d403d42ab87b2 0x1040e5813f0272 0xaac1ec810d18f6) (w 0x228203dc56d031e 0xac00742ab9bee 0x2f4086898904f6 0x1b403e818f0082)) (q (w 0xbf603d8c7b0ada 0x9fc38885e90555 0xcc00580d3049a 0x1f40c780b5017a) (w 0x20ba186cc7b0ada 0x1d0c1864205840a 0x345bd803505fa 0x2f425186f5036e)))))) (q (q (q (q (q (w 0x63c02080b5013a 0x31ec2b6806d00fa 0xf6203dc3d900f6 0x338a0dbcc7b0082) (w 0x4fc109800f049a 0xc8c01e80bb0396 0x43409c80f51d0e 0x1ec2b683d9036e)) (q (w 0xf401a818f18f6 0x136c006832315ae 0x63c086813901ea 0x31ec2b683d9036e) (w 0x75c30d403580f6 0xf6401a806d0782 0x7cc16340bb80f6 0x11fc2e083d9021a))) (q (q (w 0x4c42f482ab0696 0x241c007816b02fa 0x2ec15685c70602 0x15b4006800b031e) (w 0x128c37a81d7021a 0x127403683c300d6 0x338c03d83d9006a 0xd403d806d03ae)) (q (w 0x58432e400d87b2 0x782007c56d0862 0x15b4006800f025a 0x84c087813e806b) (w 0xf400980470166 0x3cc07a8cb900da 0xbc0b180670726 0x3c0f084e100e6)))) (q (q (q (w 0x15b41ec800d031e 0x10ea007c03518f6 0xc941df83c304b6 0x157c1928410805f) (w 0x38432840358876 0xd40e2406b8bfa 0xc0417f8012806b 0x1b5c4d5869900f7)) (q (w 0xd474883d10702 0xa9403581e100e6 0x63c20b846f180a 0x3a7463d856d07ce) (w 0xd3c1968dd7001e 0xf640878367001a 0xa141148192806b 0x7c41638023087a))) (q (q (w 0x1ec21e406b85b6 0x43c102856d00d6 0x2ce00681e107b2 0x1ac05987b30479) (w 0xf4436e85e70c76 0x8142b683e7031e 0xcb46eb800f1d3a 0x128c37a8c7b022a)) (q (w 0x341a7803508f2 0x1ae1ec810f06ce 0x1ac74887cd0389 0x45403684a30782) (w 0xf64087803508f2 0xd61b3800d069e 0xbe01780e10875 0x1ae1ec84a311b9))))) (q (q (q (q (w 0x1ac30d85bd02fd 0x15b40c7847f005e 0x12b40eb84a30942 0x1b41e0849d18f6) (w 0xd4007810f07b2 0xf6401a8bbb07b2 0x17b4087828e805f 0x136c03680a90556)) (q (w 0xbc1ec8c7b080a 0xd62198478805f 0x1ae05a804500f5 0x2ce0be81850dd6) (w 0xf640c781ed0041 0xd2010cc7b0ada 0x14c01081e10212 0x861ec84a3001a))) (q (q (w 0x842b687e90549 0x194c08788ec806b 0xd4049831f008e 0x31ec2b6800d0042) (w 0x860c783d90946 0x11e401e80e11a01 0xd608480ef09f6 0x840a985ed0555)) (q (w 0xbc1ec84a3001e 0x128422a402191ba 0x15dc50e80228127 0x3a441d383810796) (w 0x3a740a180110eb6 0x81437a85e71bae 0x6142518bd305de 0xa9403e803502fa)))) (q (q (q (w 0x3c0c78093007a 0x8427d8109005e 0xd62b68c7b01de 0x15b402986750549) (w 0x24e01080a9001e 0x3c017818f0165 0x3401a81e100e6 0x2ce0498c7b0ada)) (q (w 0x11405e8213027d 0xbc0c7810f00f6 0x3401a81e100e6 0x345203dc56d18f6) (w 0x11c009803d04a2 0x1bac05a80b9008a 0x3cc07a807b0de2 0x78403980930166))) (q (q (w 0x340c7856d18f6 0x11601a802f001e 0x1bc40c286eb025d 0xa9463d856d031e) (w 0x1cc00784a1005e 0x15b4006803503c2 0x53a03dc04518f6 0x164748857704ca)) (q (w 0x179c029823f0796 0x1943758dd70046 0xbc04281e300ce 0x3c74e82050042) (w 0x1bd424e84a1007a 0xd40f080730946 0x11463d856d001a 0x784039807b00d6))))))))) (q (q (q (q (q (q (q (q (w 0x63c01a856d18f6 0x361ec802f001a 0x1792007c3390079 0x163401e40218b0e) (w 0xd638d85f8805f 0x11623e836508fd 0x54c49285470245 0x196179830a80b3)) (q (w 0xf2033c5310095 0xbbc2e2406b8896 0x1ee47d888c80e7 0x98a049c07f0e5d) (w 0x1182059c1bd0376 0x20f444d87b509a2 0x2d602185eb1316 0x2394337870106ed))) (q (q (w 0x119423580c08173 0x2f604b80228177 0x20f43da84d102ea 0x22ec402889b1152) (w 0x52c2b685e70bb6 0x228c26881748183 0x5cc00188af0f5e 0x288c4ba814b057a)) (q (w 0x19ac34580b30cce 0x144c16c856d0dbe 0x1c418540038046 0xb414c84d5086a) (w 0x5d455c84d305ea 0x211444d87a90686 0xc447888d105a 0x1a2c35487010166)))) (q (q (q (w 0x199c33588e512ea 0xf3401180950dbe 0x1c6060814b0ada 0x1e440c81db04f9) (w 0x16041ed8649167a 0xc2c2428d0480f3 0x1e417782ff0602 0x28242dc8a3e8183)) (q (w 0x8c41e81591196 0x26ac51186a90182 0x25c33388e512ea 0x226c37a883d0046) (w 0x38603885e70bb6 0x3d60f48a1f1a21 0x1b5c0248a2313e1 0x1c4419683d70dba))) (q (q (w 0x322c559854509f2 0x14c1c087b303d2 0x20c43ee8991106e 0x254038811702b2) (w 0x3841e682d90046 0x322c19686848213 0x1ecc0f487ff07ce 0x20dc02983811956)) (q (w 0x1b641e682d91322 0x1dba086c1890cd6 0xf9c1f98d8304f6 0x1514388832d0932) (w 0x14c3d981e91a62 0x228c46585eb0086 0x19ac36c810d12e2 0x144c16c81090312))))) (q (q (q (q (w 0x2540708071079a 0x25fc02141098046 0x362084c109001a 0x36631085a905de) (w 0x1ac41778a190f11 0xf439382ed0146 0x3642bb858d198e 0x25438884f9067e)) (q (w 0x8c11485451566 0x1ecc0f488951c36 0x21ec1e6805305b2 0x3a74422889b105a) (w 0x1c40708109111a 0x28e2f3883c80e3 0x222c47780850621 0x56426881750aaa))) (q (q (w 0x34142ca8e3a81c3 0xbbc17f8301028e 0x22a407087b500f2 0x56401188bb100a) (w 0x234405185e710a6 0x1c4468410980e2 0x1f405680d2821b 0x38ac6ee84e90832)) (q (w 0x2b620583450e16 0x38ac17782651829 0x354471d840b015a 0x232c50480e10f6a) (w 0x222c45d88051152 0x56401181e50bce 0x43455980a30bb6 0x3222056c10903ca)))) (q (q (q (w 0x2b0c32240d392ca 0x1ccc15840e1884e 0x11f423b80fb0b7a 0x147c4cd803c8213) (w 0x206a084c109067e 0x2ed469a803d04f2 0x12b408488a71566 0x1ecc688410981c2)) (q (w 0x33cc644410d83d2 0xc3d2879d09a2 0x1b244148841015a 0xe038886b0046) (w 0x108427b82ef01a5 0x34e43583e7087a 0x1ecc06983991a69 0x424364800303d2))) (q (q (w 0x21046a8876300a6 0xb6443980230452 0x120403880ad1052 0x1d8c11480530212) (w 0x20a442080231aa2 0x1c405682d910e6 0x1c42001c07110ce 0x1ecc64541098a8a)) (q (w 0x105c6d6411583d2 0x32943cf8aa50fc6 0x20bc08481150296 0x2a424081df068a) (w 0x69208ac003015a 0x4544c8412d97aa 0x35145c88734822b 0x2d0c04e82650fe6)))))) (q (q (q (q (q (w 0x1c2c31983e31c56 0x4be0548481068a 0x10f40b4825514ad 0x312a098c403082a) (w 0x27408681398386 0x18cc1f1812f1686 0x77c0b781310e16 0x42405482bf0c1e)) (q (w 0x2743f0412f868a 0x1c2c31983e31686 0x77c0b7812f0262 0xd1430782bf0212) (w 0x101c09641318152 0x2782055c0ab09fa 0xa9405a412d866a 0x53e096833b027f))) (q (q (w 0x16ac50f8279097d 0x4244f0858d1686 0x45409880b482c3 0x36a0b5c0ad0006) (w 0xbb41778c150452 0x360c5a18265007a 0xd7c0f484bf0b2a 0x53c0b0833b02d6)) (q (w 0x454098802302b2 0x2ae05680030156 0x187c17781470ec9 0x102c20a85d1027e) (w 0x8c0ac80ab080e 0x2b400181150262 0x2b409880430c26 0x2c62001c1150006)))) (q (q (q (w 0xc941be80850432 0x1c2c32783e3063e 0x6fc49d40ab868a 0xc2f3889a815b) (w 0x36c098887a81b7 0x1c40018869105a 0x351a06dc1fd0007 0x165405287b303d2)) (q (w 0x36c63d856d0342 0x45603880031bae 0x2943d981e91925 0x15b406d81150b2a) (w 0x1c40018dd718f6 0x1c605f80228007 0x20bc41c80db87e2 0x34208ac829107a))) (q (q (w 0x1a2c2cf825f0476 0xfc4137866513be 0x390433588e5100a 0x8c04a80970bce) (w 0x22a2098c8d10a26 0x4c6098813f8bce 0x226c44b80db1119 0xc08a813110d2)) (q (w 0x4c60428a92822b 0x22a43ba89dd07fe 0x1334261414f8902 0x1c3439c84f306ba) (w 0x9bc549804907f6 0x28f41cd8e3482c3 0xbc42e2416b862e 0x239411186a902c2))))) (q (q (q (q (w 0x21449d8d4f02ae 0x156c011826f02d6 0x23240ac848103ca 0x201444d88a90152) (w 0x179c4458e411176 0x28c08a80030a26 0x5ae0b588c8822b 0x4562ed81fd0229)) (q (w 0x5ce0e28791118d 0x1e4c169810101f6 0x225c41c81150a26 0xc4678e23114a) (w 0x40408781728203 0x20e443a85131c46 0x40608a8003112e 0x20a441e80db105d))) (q (q (w 0xfc4068859e82e7 0x30841ab86ba81a3 0x171417982f101a2 0x239426789df0d52) (w 0x23bc5e58aaf0cd6 0x5f61f881590a26 0x2ea0bfc5130f21 0x232c0e280431bfe)) (q (w 0xfc40be80fb02fe 0x22ec40288791152 0x714087878a82fb 0x25c449588a305a6) (w 0x239435480db0046 0x17ac021851311de 0x228a0bfc17302fa 0x3ec0e280db0f22)))) (q (q (q (w 0x17ac021851302fe 0x10d206dc17302fa 0x13cc0bfc1d1099a 0xfdc1fd85fb05a2) (w 0xbc401180bf1256 0x1aa438085c505e6 0x1a4a0c9c7e510da 0x1294063828b0492)) (q (w 0x8c137808d147e 0x7c07d81c510e6 0x239434b893b11de 0x36c3f2886b0326) (w 0x5cc0be85eb0086 0x22347548070818f 0x45400180c71136 0x3ec02240718202))) (q (q (w 0xf9c0568aaf010a 0x13f446380ab0046 0x2a41a2848113ce 0x20e41d98e23114a) (w 0x2743ef40458a26 0xffc1f186330eba 0x183c01180bf07ce 0x20f44178991068a)) (q (w 0x8842bb85a0818f 0xbcc178810506ba 0x1a2c35485c51256 0x144c33588e513be) (w 0x30143f540db84de 0x132c0d988991972 0x85432384610f2e 0x71447a8043016a))))))) (q (q (q (q (q (q (w 0x35dc07d80850eea 0x8c06d8017127a 0x31c45d88051152 0xc08a8071008a) (w 0x4061de80a8816b 0x13f405a85eb0086 0x2d603881150006 0x282413781051255)) (q (w 0x171417982f10046 0x19ac472868b0d52 0x5ce40288bb0a26 0x18bc1fd853d0095) (w 0x11ec17982f106f2 0x40c137808d182a 0x8c504846508c2 0x21400f83170086))) (q (q (w 0x5cc00b893d01f6 0x56445d88051152 0x4540388045018e 0x1eaa00bc0b50006) (w 0xbd41d080610306 0x305451e83a305de 0x2b41148457010a 0x75c09588a309b6)) (q (w 0x8c1f3826f017e 0x2a41a2860f0156 0x2d400b85eb0086 0x144c02280c702b2) (w 0x5e03881150006 0xf8c3b3809d0fdd 0x2fc1f383ff0c66 0xd14307888d0046)))) (q (q (q (w 0x5c44d889710f6 0x5e03881150006 0x211c18e810f0e55 0x23940218701038a) (w 0x25c404b85eb109a 0x209442285131016 0x213c42981151082 0xd5200fc003002e)) (q (w 0xc5c1f1884701f6 0x13f442680ad010a 0x2a41a281010902 0x4543aa880b0a26) (w 0x214c4128117108a 0xe00f8003002e 0x5e0d0800d1315 0x343aa401f8006))) (q (q (w 0x7c030c853008b 0x76431440038006 0x1ed444584e10b02 0x7e2f381430292) (w 0x10d41c483310ffd 0x135411386cd0492 0xc2c40f828909a6 0xa1c016817505d6)) (q (w 0x1aa4333897505ea 0x1ed2016c18911ca 0x2394354802d0182 0x156c257801f0312) (w 0x8c40288bb11a2 0x22a401180950bce 0xc2f388d1107a 0xb639880d0803f))))) (q (q (q (q (w 0x13140d584310e79 0x37fc0c44071996a 0x239444580710286 0xbd43da84e1005a) (w 0x233c402851305e6 0xc6c0a4815e80e3 0xd8422283b50986 0x25942cf8cbf063a)) (q (w 0x1ab4357869713be 0x1c42e2874f0d52 0xfc445d855b095e 0x179c46780c9119e) (w 0x2344051801f0006 0xd34001401f827e 0x1b746424071803e 0x9bc2ba804906fa))) (q (q (w 0x1f744188e050157 0xfc405540b587e2 0x25445d8805119e 0x1d5427784a68157) (w 0xc27e871d0c8e 0x7c27e80230156 0x19401640ab80e2 0x1bb44e2402d8d52)) (q (w 0x262c0e280fb021e 0x22a4011809504de 0x7c0558071114a 0x249c34f836a80cb) (w 0xc4c20d82c31832 0x219c038c4fd038a 0x7e00f80650006 0x160427181eb1d4d)))) (q (q (q (w 0xc032c009072e 0xf9c21440ab803e 0x1204250829b010a 0x2a41a2816b0c9e) (w 0x22a444583970656 0x2ae055801f0006 0x2aa060c3e70261 0xc00f83630bce)) (q (w 0x10a055c5db003f 0x7c00180710c26 0x1c600b801f8156 0x2ae19d840907b9) (w 0x7e00f807100c1 0x5240ba8dff0aa9 0x22ec40288a90f6a 0x132c05185e711a2))) (q (q (w 0x232c04a89f880c3 0x1384030407190f2 0x18600186570006 0x28e00184251115) (w 0x28c3a68bb50079 0x79400186171506 0x6c2030c061003e 0x28e0b184c504ea)) (q (w 0x171435486971d09 0x31e41e814905ea 0x9bc016890104bd 0x22a44678a09012a) (w 0x8c4028879107a 0x7c28985e70193 0x1862ed81fd00c2 0x2c0c39e830f1115)))))) (q (q (q (q (q (w 0x7c001800903ca 0x312c18781c281a3 0x342080cb030012 0x73a030c0610bce) (w 0x48c04a88fd1ca6 0x3462178b7d0046 0x6b2081c8790086 0x52417a855512ee)) (q (w 0x1243934115907a 0x172c2bb82650ac6 0x4342a2810901b2 0x4543da84e111fa) (w 0x22ec0118a09012a 0x117c43c88cb100a 0x18437a84f90206 0x1ed206cc003003e))) (q (q (w 0x259c08a812303d2 0x1fac011858f012a 0x117c43c8ab3114e 0xc030810301b2) (w 0x144c064801f0dea 0x2a72064c01f0dea 0x2421781011c6a 0xf8450d8c5a81b3)) (q (w 0x21c042869b0816 0x52417a8115035a 0x8c465883d0f6a 0x1b8439e40879412) (w 0x21c270880f021a 0xc27c80d90012 0x2c0c39e4087803e 0x159a081c009043e)))) (q (q (q (w 0x1c9c0aa8489070a 0x12a086c049129a 0xec1f3810b091a 0x2e74298834913d2) (w 0x27bc2bc810c8077 0x14c409e803b010a 0x1cf46dd8019173a 0x282413784e1101e)) (q (w 0x233c06387b50046 0x36408184f9010e 0x12bc06483cd0012 0x201445d80610006) (w 0x232c454883d0dea 0x3444c84019803e 0x7c41480610006 0x7e470280228077))) (q (q (w 0x122043c829085e 0x1c34011809504de 0xfc404380430632 0x20a4417803b1072) (w 0xc03088310fba 0x7c068403b8032 0x9c2043c00300c2 0x21cc63e879d02b6)) (q (w 0x31e01d801f010e 0x1ca40e083a9060d 0x19cc50d86b300da 0x1a6c13388090f0a) (w 0x305416882d3059a 0x8c114828305d6 0x1f9443987a50f3a 0x111c0a1808710da))))) (q (q (q (q (w 0x144c06380fb126a 0x165c01d8019003e 0x37c2063c0610006 0x7c06380d11afa) (w 0x184001842f1592 0x5d2063c0190eaa 0x31fc06185550996 0x1ff4459807f0f62)) (q (w 0x30e04a81f907e2 0x21d4114826f1829 0x30c4398c7d0f3a 0x71c0e4841a8193) (w 0x10bc270880f0cda 0x10bc56480c901a3 0x7c00180230eaa 0x31c01d801900c2))) (q (q (w 0x3ec0a184468193 0x9bc316894d1316 0x2294011871b0452 0xec06380c91146) (w 0x5c030801f0006 0x7e06c8754802f 0x640018061002e 0x5c0438840802f)) (q (w 0x6600b88530eaa 0x184c0fc842f0085 0xc03080190ea6 0x202c6438841108e) (w 0x5c4298045002e 0x214c0018061003e 0x1c441e4003802e 0x27415a8422802f)))) (q (q (q (w 0x133c21f4019804a 0x9600188c2803f 0xee0a184c7022d 0x2eda022c0031c5d) (w 0x186001804502b2 0x1ed427080f911c5 0x275a038c1490286 0x24e42f4842f1be2)) (q (w 0x37c43d540878286 0x1140438070813b 0x186001802500c2 0x247c31085bd17a9) (w 0x12b43ba40718b02 0x17441778557028e 0x1c448f86211792 0x342a043c0230b02))) (q (q (w 0x398c50480170a36 0x19ac511868b010e 0x21e402980970cce 0x5e011889b118a) (w 0x33c60184151541 0x7343dd833301c2 0xce423840878106 0x13fc27784150062)) (q (w 0xc404388a88063 0x87200bc8e3002e 0x233c043c26f012a 0x23141f8802310f2) (w 0x31e4548879119e 0xd1c4678505029d 0xf3c02a8333084e 0x238c00b80c71152)))))))) (q (q (q (q (q (w 0x11403080250006 0x152c005805a802f 0x155c01e83b71632 0x247c3108bc90ba2) (w 0x2e029858100e2 0x3a2c73189711125 0x2c2ac405b8bd2 0x2e011805b040e)) (q (w 0x384601835b0079 0x20c0e687bb0666 0xc00588e30062 0x33fc13b400b804a) (w 0x8c08f85e904de 0x23944ef86a91d16 0x37fc74540318cd6 0xc018c0310312))) (q (q (w 0x18402280170016 0x2fc00c890a80b7 0x17a408f89390046 0x2c00185e91142) (w 0x2e02d8045002e 0x5e2c08bc90aad 0x2f2400b83e7033d 0x398c0a6841a802f)) (q (w 0x199c4ba801709fe 0x3a2c21780950312 0x106a00bc02311c6 0x242178055038e) (w 0x13fc4718019843e 0x31a00bc01700ca 0x37a00bc0170062 0x6427f81c91c6a)))) (q (q (q (w 0x10bc00b800900aa 0x94001804511c6 0x357a005c00b00c2 0xa9466d401791ce) (w 0x960ba81888033 0x2e001800b1cfd 0x2c006800311c5 0x8c63b89fc8007)) (q (w 0x69429a82ef0442 0x32a43be841304ca 0x15042f7804312aa 0x1774256400b8006) (w 0xc62c089550422 0x2e00185410016 0x1160c684b90079 0x2de4130892f0dbd))) (q (q (w 0x77401181b918ee 0x8342d7850b0d9e 0x16341df83c304ca 0x11419285a31bf6) (w 0x31b40f385411772 0x23ac65040558006 0x8dc1938e4b151a 0x274c13e405b8a82)) (q (w 0x16a030c027151a 0xc00581e500aa 0xe645ab817880ab 0x8da038c541004e) (w 0x150403884ad0762 0x2c0f2805500e3 0x1614285400b8006 0xdc3238b27041e))))) (q (q (q (q (w 0x150444c84fd124e 0x5ec2758168806f 0x2a346fd80610426 0x15044288925004e) (w 0x8441b7802e80ab 0x17244928055196e 0xbe001800b0a82 0x9c1cc85d502f1)) (q (w 0x15601780030016 0x1504305874b04a5 0x174c31f849b08a6 0x2c0178055095a) (w 0xecc0ab400b8006 0x8c51a8c770466 0x2c1fa860d0592 0x113a017c0030a62))) (q (q (w 0x15bc2b883b9048e 0xf431585870a3e 0x151c01785df0bba 0xbe4b980030a92) (w 0x50c0a58e6b1399 0x254415d815708f2 0x28d45f58c771a56 0x2c33a803d0046)) (q (w 0x17742ef86110592 0x25cc001802f0c12 0xecc1c38896805f 0x269c24c80b080ab) (w 0x167c39c8731130a 0xcb40118a3518ee 0x18342ee85310c56 0x28d45b940618006)))) (q (w 0x17bc02180610592 0xa02ac0550a62 0x184430481e51532 0xfd4017819700aa) (w 0x17c0030016 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14161666199),(1,2031647),(2,89804983590398458986859733795285542989484440774975502),(3,36271648864107700828045351),(4,14698537099),(5,72846304009441434415661087),(6,1761313),(7,968390482010407111),(9,98967590600843),(10,98967590600851),(11,10588940040805330313248),(12,1058458625797226653),(13,16711803015),(14,16174653470),(15,123314123386407214983577672),(16,1121525514597146738),(17,46),(18,136129065523966911064279942117222217105422),(19,1121528813870252205),(20,4868293348386008226625727820341388),(21,6678442016945168629896),(22,560805281397808215825753889620395223695392),(23,4685776425590259260061587456917535),(24,1121528814138884241),(26,579421832443217913858993946650),(27,75264524660127114785833074),(28,12987588770972836560928),(29,990902972991135771),(30,14228750536),(31,75262457998711336005402638),(33,1753174),(34,9187564043225576079560),(36,8782530966035846037480816169443342),(37,279805884528870633537433624608),(39,1121528264047386777),(40,62870636653080970997645448),(41,995415378846400626),(43,13429720619805338624043),(44,1121523315506872434),(45,75264524642109967228846224),(47,1085494515131949201),(50,132506923524303),(51,576914214040456032428866527264),(52,8670960626971927199878),(53,119311173255368),(54,119311441690777),(55,936862535705043083),(56,9187564043226314293393),(57,1441255792191217696),(58,53199119357152700186869899),(60,74962293205223455478489203),(61,119853210132507),(63,131956093378672),(64,136904701452441),(65,132506923425997),(67,34155954793723863614480415),(69,23878683284360327426474001),(71,15089589791725851959306),(73,1080984316354281584),(75,86441553765684210439553055),(76,264946977058585738679398121486),(77,1360215739990261774),(78,986403777450606620),(80,1085466478122246202),(81,8117553798961519894667),(82,16175046689),(83,136905573990551),(84,127008090284239),(85,1040445326933696657),(86,2312459644815663473041492838440974),(87,69823509831548701609443443),(89,166029410197518),(90,319902979775019261649470270794844371943455),(91,9187564036078750515314),(92,86744006617557096286388238),(93,29319661219454985995214862),(94,10551947481162623221791),(95,36574175444396339576037408),(96,63171650280566999824457754),(97,326707464120177820375334196512282076512287),(98,1121523315238363340),(101,4949452671064026619587861047271456),(102,12987624804168170209310),(104,8634062633022501470322),(105,36059548919330901683227408499122372634),(106,5313094671781081645082),(108,1040451924875927666),(109,3200476839797942652692399975916725381598822432),(110,1080944732324888602),(113,8597223194671103729866),(114,1121516715685077106),(115,9187564036078145781863),(116,827016490425324027076103684110),(117,8523382168583599734931),(118,1292566082363932698),(120,73751411801025943633633427),(122,8892393617849398395037),(123,9187546031027163684928),(124,990912328974418034),(128,1040455773435125967),(130,50180425894265383641185104880162127906),(132,132506654916777),(139,119851062648859),(140,1121528813870309583),(142,9187564037178060767346),(144,1260136400057872222062452162417835795986767897),(145,14832853192),(146,75264487744112722690883698),(147,128647155802155),(148,1022662088029581465168818470943),(150,8634071641874446803142),(151,596756922445384841200570736699),(153,53199119357155448965939336),(154,7822351843439678726283),(155,55616380669045303061651592),(156,69823804979453880693768326),(157,75263491412736369298186390),(162,9187564045424532250829),(169,136903963377778),(171,19647110820264355939172366),(174,1121528812863610958),(176,404445690834611525617019874393906080126989788834549022058195603111950),(178,990912328102019210),(179,968386083359498375),(182,64987548258139110620332170),(183,8892389116448593272946),(184,75264635318065312367788238),(188,9187564043223227007144),(189,127008157278374),(191,16617317571327355797035062049118683170),(192,1121526064285843656),(195,338961783653489802380432970050915489144864),(198,136903762043084),(200,75264635367604908268863694),(202,901329760518984575620118863948),(203,70730204155692638603444256),(204,9187559541275551695048),(205,247603725516224686323537100806),(206,435611612904287205809462937299715675652110),(209,136905372663886),(211,136905372303390),(212,69823399137573463825432678),(215,1121528814138777714),(227,98416089710726),(228,124804368777350),(231,4462672394016559073049172209033230),(232,14905419600110310195234),(233,92918531571846),(234,1121516718302879858),(235,14832836817),(236,120410953392282),(240,80273610948641),(242,15705333875),(244,132505916514461),(251,136903627808882),(252,542281209391555010140188172302),(253,1360215733547810830),(255,129755795390621),(256,27506087995559712257204238),(258,475169),(259,1085496717980942542),(260,153824247165823129813666153551805991354396),(261,1121531013564604623),(267,1017933921571094631),(269,1121524965512462450),(270,34155954793723862473629710),(271,124259511984242),(274,136903761952921),(277,75264192600716640591208646),(278,1053962164874338334),(280,11544125578),(281,34155991687204313848209440),(284,9187514494833447780466),(288,9187518981388295790706),(291,129207784669357),(293,1058470170803470504),(295,72543223819644666194804872),(299,34156139369243294849949728),(300,72845344589573134576918664),(302,1058456975187476648),(309,109411771653779054783848495),(313,1040449725651321031),(320,15435980858),(327,968391028141899890),(328,1058466323385409650),(329,12013690994),(330,98968060182643),(331,458071970269077539887304269856),(335,136904768299122),(336,542281209981927381692559122446),(337,1121495274805854322),(338,14832697501),(339,136902956515442),(340,136901546623081),(341,15435874337),(347,8043483021663994634254),(351,1085487371528036553),(352,129207784661199),(354,136904768463029),(362,9187473961886441472114),(369,29319808793399880902377501),(370,594273482078760312271570026528),(371,9187559513784941985906),(379,71335294367430789385797746),(380,9187496482084474241138),(381,702614321649295374),(386,1121508469750571122),(394,60147638590538854070566944),(398,12987016787981637378080),(404,12987503185538090393632),(407,1121528264315601077),(414,16617317561419300461217300369379508230),(424,98968060395688),(425,120410617757896),(428,995414828620832910),(430,61146921975065661993044060364001869858),(431,132504574402717),(433,1058472920723611762),(436,75263639108311990523805835),(438,648580475258544186),(440,117269973917192983598030929),(441,616563962704975440806330900527),(442,594258372277114252208229703711),(444,14315123814493904920648),(449,1121526064285810802),(452,12175328519691929477130),(455,1035947225468428422),(458,1040449724912812182),(460,1085494517749325969),(463,75264155635160452833616006),(466,15435751482),(469,1121520566794420338),(471,1080982118203474032),(473,1080983764852793371),(482,1121523315305537689),(484,1121514518407086194),(488,12322906976431257542726),(491,12322780866295170981919),(492,1245217),(493,1117025211356913779),(498,1787984033285242952),(506,131955220938833),(510,1121528814138654798),(518,136905641001160),(519,8892393620596902437009),(522,132505379938511),(527,279807093454649707523289243680),(534,117112149532786),(535,120410953375858),(543,1837523629186318408),(544,71032878373021099343364160),(545,75264487762128770334032072),(547,986406526230118514),(550,1121499673657581682),(551,98967590625448),(552,616559730283776518244101374091),(557,9187532506481231732850),(560,29319845736439718850330655),(561,12322825909438941618190),(563,34155991763780352531103776),(564,1058466322848489614),(569,136905305669813),(573,1751918947952836614),(577,6491118808599484406086204083363854),(581,136903291977842),(583,9187541518080613662834),(585,1121523864255914168),(588,12322785372643577421855),(600,136905574113449),(602,14942074387581001416719),(603,27808651527870649867649038),(605,134155117068476),(619,15052993577442286829597),(620,15052993577442018426905),(621,116562259992721),(629,1085495068377948360),(632,264946674421302480245042307086),(638,129208120270962),(639,15705358563),(640,15436898419),(641,1062974317032202355),(645,98967590600871),(647,9187455941986816770182),(648,1121528812796502220),(650,8486470661086043594866),(665,3407841001077535926276414782881841),(666,129206643695786),(668,127558852329543),(669,1040445877024596103),(677,1062978718233239690),(680,1121514518943989895),(681,131951865233469),(682,10551803340134145040398),(686,101166211055667),(690,23879015370789649801011222),(693,1121515066552057970),(694,1277985),(712,1121528812594897041),(716,9187496483181502464114),(722,1116976276981882910),(733,1085484071852146845),(735,134155586650226),(738,1441214007528095776),(740,16712114290),(742,1053960524197421170),(743,75264192600716640591208649),(745,136905641074802),(746,1121528813870030962),(747,14362239040),(748,1116976274834137118),(754,136905037152370),(761,264946674421302465400494309390),(767,579421830155821637174204686368),(769,113813212414094),(775,1040449725315309682),(778,986405980031524979),(780,9187451442237694853270),(782,136903292002418),(785,136903896244412),(789,8043753311868605218931),(790,14508844018487257410486286),(793,114363102445707),(794,15089887040847405711394),(796,3514655),(798,75264303213621040587071630),(803,1058472920589369458),(804,132506923270320),(812,91282754871937933362118670),(817,1035948325248549011),(823,3547423),(824,9187564045425673175154),(825,14647165183078376472610),(826,8523377665534265466995),(828,1058470171139219594),(833,3350823),(835,2629935),(837,3481903),(839,34155991687194967395319822),(842,8043465012764586795031),(843,3383611),(848,15436791838),(853,986407080079966322),(856,3547457),(861,1837534626316075094),(866,120958292951208),(867,136903963025522),(868,119860592492571),(869,104576031409769848825667615),(871,1121528813870096557),(872,80273610948638),(876,3481935),(879,10552519480644684996622),(881,9187564037178396377293),(882,981870487184056384),(895,1035908187906162790),(897,1121528809977520273),(900,594273483849566670856806195226),(903,1121525513388925042),(904,127558852591785),(908,51683349887643250088689678),(909,113256140496911),(910,129207784661197),(911,1080977167783157775),(919,1080944184179867760),(927,1053922586415644778),(932,11806208973589243494429),(935,34156139261156903793066016),(936,3383659),(937,1080977166776803392),(938,1753209),(953,1080917242319331386),(974,927827290380279867),(985,120958427046002),(994,14362239006),(1002,124259378307186),(1004,13577312604387119996975),(1007,80273610948666),(1008,80273610948672),(1011,927821796849270862),(1012,9187460451637516640371),(1017,80273610948704),(1021,24181431311140196295327758),(1032,1121528812259319953),(1034,29319808829428677921341469),(1035,11806208973589042167833),(1040,136904365719666),(1060,136905036890226),(1064,136904768422002),(1086,136903963148402),(1087,136903694680178),(1089,15436791923),(1090,10551893420373096783894),(1115,136904365744242),(1116,8338910223695174844530),(1126,126457662562382),(1129,1099007517198532722),(1130,1639370194860736556),(1138,3383583),(1139,2629919),(1143,10551947470165694996502),(1145,94017909022854),(1150,8634067138824910782578),(1152,3383599),(1153,12986944725439260139551),(1154,1035947767907999771),(1155,990912328974811250),(1156,1121525511442636914),(1158,1080943081916342302),(1161,9187496482084272898162),(1164,136904365981810),(1167,134156593750236),(1170,136904768684146),(1173,11806425149669892284448),(1174,8855419025868775497821),(1175,2482463),(1177,1121520566325100658),(1181,10551947470165694996494),(1184,1080956830509564006),(1185,11142315338119512449038),(1186,119857236893723),(1190,14508844018487257410519054),(1191,11585609240453465915439),(1192,136905305546905),(1193,1121528814071357554),(1194,132506923630800),(1195,1098991022443438237),(1198,136354006147224),(1199,19647258394216945615552526),(1201,1121528813064659058),(1202,3514721),(1205,29319845686888028321480733),(1207,132505044361392),(1208,2312459644815663563120083462258719),(1209,1753203),(1210,3416379),(1213,136905574121529),(1218,3547439),(1225,16644751390),(1235,3383631),(1237,3416411),(1242,981904030141407378),(1248,1035913683047817277),(1250,19647110820264355939139598),(1259,126454307012635),(1263,3481969),(1265,120960977551507),(1269,11806208971939372072977),(1271,34156139369243293977493518),(1276,11142315338119445266446),(1278,19647258394225192691040270),(1282,129206509478058),(1288,132506923581610),(1297,3416427),(1306,131951059542065),(1311,94904624852840169098043423),(1316,103915929870492),(1325,119310837670039),(1326,29319845722916825407553568),(1329,134155184021661),(1331,129207314784410),(1332,1099010266179010764),(1340,120410617782426),(1342,114363102224523),(1346,1585388571379564576),(1353,29319698112917294823981070),(1358,1040449725517127830),(1362,29319845736440270149648410),(1364,129207784562893),(1372,12987052816778052313120),(1380,127008023134343),(1392,70427603630808318149271692),(1397,14765400237),(1398,279807093454708262015361998880),(1401,1044962122311327951),(1402,1058460275534569670),(1405,136904701657257),(1414,34155991763778153507848224),(1415,129758143275051),(1418,9187455947488468992185),(1425,1121530461929537689),(1429,11142761224169368928294),(1432,995410430440046736),(1436,136905372663977),(1451,16712007861),(1454,16711876789),(1455,1121515066015154206),(1457,1121523315976560841),(1460,120960977551387),(1473,1121528264047395029),(1498,1085494518957662409),(1500,1121523315976626377),(1510,127008761372807),(1514,132506923581629),(1520,1044962121640239302),(1523,1121523315238314134),(1525,1121523866068074712),(1527,8671005660219488985293),(1528,11585037196439035723823),(1531,127008090284167),(1532,129207381631133),(1534,8560329705974532849870),(1539,129207381868717),(1541,941365585442832528),(1543,1121528813870399704),(1545,136904701575337),(1546,19647258443765338347929626),(1559,1121523315305160857),(1571,121510732496924),(1573,1040455773166624934),(1580,19647258394225192691089440),(1590,1121528813870399654),(1592,1035947225669755014),(1595,113259361722383),(1596,13577312602188029632529),(1597,1179681),(1599,131951865233435),(1602,12322934001327489499150),(1603,113253993013263),(1608,98967590600734),(1609,98967590600768),(1615,995415378779332754),(1616,1121528813870317752),(1619,569517102945257196904988704902),(1620,132506923630768),(1625,134156258074829),(1626,1058466873409249419),(1631,12987016787981905813536),(1633,1085466478122246174),(1640,129208119345182),(1641,15771574302),(1642,8634058125027780444298),(1648,129758144315435),(1654,112712022630541),(1660,103916265373852),(1670,128103306305670),(1672,124806650757288),(1680,1044962121572728967),(1684,127001244287006),(1685,136904432885932),(1690,927840490828922958),(1699,98967590600800),(1702,117657945194519),(1703,225322920576877649162462814222),(1704,264946673867810079443064709137),(1705,1035926881885814886),(1711,11806425149670160719904),(1727,91284746525813397331984424),(1734,1022604971449958754996294475818),(1735,1044962121640239305),(1737,1121530463808970936),(1747,1085494518286573769),(1754,3579078221848289452046),(1768,103915124400186),(1773,16644882462),(1774,70730683838633239379574991),(1779,136901546549337),(1781,1080962878159519856),(1783,594245071879327059109264850984),(1789,1121528813870252237),(1791,5301854223),(1793,12322861933837510909966),(1794,113253590360079),(1796,1080992560945946667),(1797,128658296430698),(1800,126458468679770),(1805,981883686357368922),(1812,132506923581612),(1823,86447051521447660141928462),(1825,131956831314032),(1830,86446239810629487265308694),(1834,1080980472493310064),(1840,131956832125040),(1842,435805674616520401644369838214),(1846,120411020517523),(1850,8671005660219421368459),(1863,264946673646399610962649014286),(1876,8855419053355559501905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2387281 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x15658683b31525 0x2294024873918f1 0x1fc444e886b0ed2 0x8c51a8c7700aa) (w 0x2cc024405587ea 0xbbc00c4061930a 0x1ec3b480d505f6 0x141c030870d1206)) (q (w 0x8c51a805518ee 0x2c24f818d07ea 0x66001802f0902 0x1c3463b850700c1) (w 0x240c0118a3500aa 0x17bc0218019032e 0x2c1fa802f0902 0xbbc0ff85528033))) (q (q (w 0x37bc26684b6805f 0xc2c17482030b6e 0x1aa440b802f0612 0x162433388e512ea) (w 0xfa41f68097046a 0x20e46f587930e3e 0x15675483b310ea 0xb2c31a84d902c1)) (q (w 0x2c61378157059e 0x2bac12782a50369 0x8d4058808500a2 0x1f943648d350f0a) (w 0x17d41f883f710da 0x15242a383e70a26 0x156c011800b1d52 0x6400580550006)))) (q (q (q (w 0x8c00185490a8e 0x25d42db8a3e8163 0x25c1c086670402 0x21d441c88c70e3e) (w 0x1441528aea8167 0x253460a80850f3a 0x1b2469a88730452 0xf9c1f8826f1052)) (q (w 0x343405880230a8e 0x2d741e2854917ee 0x2c405980030032 0x2fdc1e28d0d0046) (w 0xc0058ea916ba 0x19cc39480568033 0xb3c165859b00a3 0x253402481570e72))) (q (q (w 0x8d4011871b04de 0x2d741e28d470f16 0x1fc441785490a62 0xfac452807b113a) (w 0xc00c886b114a 0x186a00cc9730016 0x23942c38701150a 0xecc72a81890166)) (q (w 0x2c675483f1012a 0xa944ab8a631a69 0xdcc0c688150f4a 0xf9c75480b11052) (w 0x180424085490a8e 0x2c600180230936 0xb3c165805106b9 0x25340ab89df0446))))) (q (q (q (q (w 0x24ec1f5826f0cd6 0x223403d88a50f16 0x20bc3f8889d10d6 0x8c05880518e36) (w 0x128c00585130bea 0x664b980190006 0x15675480550165 0xcf423d837909e5)) (q (w 0x23944b288ef01fa 0x1aa4357808d0122 0x1f94364878502ae 0x9bc495886d1052) (w 0x154058c3f107f6 0xf1433a8ea90046 0x55a063c0031826 0x2294011871b04de))) (q (q (w 0xb2400580c700f6 0xf41d485df0c22 0x6430485dd0cea 0x157417440c78006) (w 0x14b4017897514b6 0x250416e85870cce 0x395402a80b3012e 0x144c1d988751072)) (q (w 0xbe754800316ae 0x305452e822302fd 0x10742668aa480ab 0x1541798635087e) (w 0x1e1405882cf0596 0x21b441487e50d92 0xfc41fb83fb04de 0x1442408ea9005e)))) (q (q (q (w 0x2c28985f50046 0x128c24f849b0032 0x664b98003018e 0x20e43bf80050411) (w 0x1604a88310fba 0x18ac23e85dd014d 0x19ac36c83d5065a 0x17d46da8005012e)) (q (w 0x2541e2845f0a26 0x46c114862c800b 0x12c119826f0242 0x386c3c48897046a) (w 0x1441687ed111e 0xf145ae8c13012a 0x119c31a801e800b 0x125424882cf0596))) (q (q (w 0x12c119826f046a 0x21d43f287851a6a 0x304c002886910da 0x38fa002c3c516ba) (w 0x1b74358866f1256 0x240a00fc0950932 0x23944b28e4d067a 0x1aa4357808d0122)) (q (w 0x1e14137892b02ae 0x7c43a87e50d92 0x18ac01e832d0752 0x184430482c90bba) (w 0x19d400285070a62 0x33846a74005878a 0x1fec137858906fa 0x1ec4528d47006a)))))) (q (q (q (q (q (w 0x1c6c417886b111a 0x304c5ae8023000a 0xecc38f8a92800b 0x4143968056803f) (w 0x2343f28785011e 0x90c0308e05012a 0x357c3ec8507053a 0x7c137804b1256)) (q (w 0x277c726818d0752 0x1c1c35889850cde 0x128c24089030e1a 0x353c2c38b0e803f) (w 0x63401a87fb04de 0x223403d88a50e36 0x8c00f882f10d6 0x644b98513000a))) (q (q (w 0x20a2002c0030016 0x8446340198ee6 0x54c011818d12e2 0xbe43a851300a6) (w 0xa8c46982dd08b5 0x54c36387b3136a 0x10c23084cb125a 0x5642e480dd005e)) (q (w 0x2c4298897a805f 0x8c25182ef04ae 0x123c0a9887d0aee 0xd61fb85c900a6) (w 0x1b1c3d287b30545 0x14623084cb09a2 0xbc1f880350086 0x17242588ea90032)))) (q (q (q (w 0xbbc00b8096806b 0x5e029887d0046 0x25c4b880db1145 0x2274435888d114a) (w 0x156289882f0fe2 0x374427a84cb10f9 0x36d4030879f0e1a 0x20b441c8e0504de)) (q (w 0xbc44b40579062 0x10c36c8462805f 0x25400b866b1526 0x5e0ac8023012e) (w 0x7e029801f02a5 0x142053c2ff0545 0x5e2e484b1002e 0x25447280bb1109))) (q (q (w 0x5c3f68869005a 0xbc137801f0086 0x8c02a803500ae 0x172428985f50962) (w 0x16001800b000a 0x2e0ac8dff0131 0x288c36585b30329 0x199c05e40179356)) (q (w 0x13341f28729002e 0x17b470588ab0016 0x2e1f483ed0b2e 0x382c1c08dff0ff5) (w 0xa04466800b02b2 0xbe2005c501040e 0x132c0a9891f09fe 0x2dc02183a508c2))))) (q (q (q (q (w 0xc002800b0b92 0x5e2f688928017 0x384200fc00b000a 0x15341e4402f816e) (w 0xd62d585ad0b06 0xba028c1110a29 0xc002800b003e 0x1fdc137802c8017)) (q (w 0x25c47285ed1c86 0x233414085f50046 0x5c0058003000a 0x9bc10e4017800a) (w 0x8c41c88291c0a 0x54a00fc8350032 0x14c017c021031a 0x12040658e6080ab))) (q (q (w 0x132c2e481530046 0x17c4438405788c2 0x7c02a804300ae 0x5c00580050006) (w 0x14744b888be80af 0x1a2c36c865901d2 0x8c04b80950cd6 0xaa412b4097803e)) (q (w 0x15dc17782dd0046 0x21d4247887d0b32 0x13fc45b8053012e 0x26617c8152812f) (w 0x25c02184610996 0x1402b84ff003e 0x5e00b800b0006 0x21a444b80870045)))) (q (q (q (w 0x2c00b88931d52 0x154021400b800a 0x228400185ed0be2 0x228200bc00b000a) (w 0x17c402140558bda 0x2284073800280af 0x1c6c1378e8e810f 0x15404388a50046)) (q (w 0x20bc44680171146 0x972002c0050016 0xcb42658c070212 0x380c24c84f506fa) (w 0xf9c02486dd0e1a 0x25545ab82650eba 0x1f744188ca90062 0x632005c0230a82))) (q (q (w 0x7d469040178722 0x38140058002810f 0x303a005c8290046 0xcb409181cf08de) (w 0x79404bc5271772 0x16a059c5410163 0x8c70280b300e2 0x2c001882903ca)) (q (w 0x258c25881788017 0x2c02dc5d50b92 0x34ac6f3400b8006 0x1ce411a89030b3e) (w 0x1dfc02481210e1a 0x254470280b504de 0x20a43ee88310046 0xc2ad80191072))))))) (q (q (q (q (q (q (w 0x8aa059c0050016 0x167c19684810a62 0x1c3439c84991206 0x381413780490dba) (w 0x20a43ee88310046 0x20e400180b303ca 0x25cc002800b0032 0x381413780608033)) (q (w 0x120418e80230e1a 0x64414883100b2 0x14001800b1072 0xcb42408be08017) (w 0x1b7438684991206 0x1ac44c2819c8033 0x255413283e70032 0x8c04a85811952))) (q (q (w 0x150401180950162 0x2ce001800512e6 0x37ec1db8b6901a5 0x127c0c680230246) (w 0x2cc4b981a30902 0x2ce0058003000a 0x301a05acaeb04fd 0x1cbc6f580bd873a)) (q (w 0x31e03f8bf716ba 0x63430085871965 0x72405e8d108193 0x3245fb8e6d16ba) (w 0x2f62a385490246 0xae415d83950245 0x33e6098611018e 0x161c1c88ced0795)))) (q (q (q (w 0x33c24f818d0246 0x2d5c1f383f507e2 0x299c1378e54819f 0x3ec0a1848317ce) (w 0x261433788850312 0x7e400c84250d62 0x8c04a800b019e 0xa8200cc003000a)) (q (w 0x31c125801302da 0x48c5ae871d048e 0x151c2a480c9017a 0x1401180950032) (w 0x6d457040138006 0x2d439780a300ee 0xfc403f8123179a 0x2bec4a883e707ea))) (q (q (w 0x151c091819903ca 0x399438440198006 0x31fc0da806300ba 0x1cbc1c980a3098e) (w 0x11d4297405d9c12 0x120416481e70c32 0x9bc02582330d1e 0x8c5e680b500ba)) (q (w 0xc091819915f6 0x640fc80050862 0x2544a885310a8e 0x4c0f280050046) (w 0x1ec200cc0030166 0x132c2708c7f004a 0xa202ec8b30ffa 0x164c3108301036a))))) (q (q (q (q (w 0x173a014c19919da 0xa46f54077893e 0xa61f383f507e2 0x7e4293846f17d5) (w 0x2d5c03b81230052 0x4c0f28afb0032 0x140118951012a 0x4e4b980b30006)) (q (w 0x48c1238b5d1a69 0x151c2a480bd0192 0x161c24987108033 0x301c2818d351a56) (w 0xa65ab839d098e 0x5e736801713c5 0xe740148afb0495 0x21c5ab80170fce))) (q (q (w 0x127c6c740298032 0x6600c80290246 0xcbc31085931a69 0x36342da8bf08053) (w 0xbbc2e286a90d2e 0x21d409181990052 0x21cc11481e515f6 0x640f280231772)) (q (w 0xc059801312e6 0x162009c00b000a 0xa6001801983aa 0x92c1c8864700b1) (w 0x1de27e8afb116e 0xdd4163806308a1 0x1ecc12084c702ca 0x9fc36283bb05be)))) (q (q (q (w 0x66406584ab0546 0xe0c09188fd0d8e 0x12042e484b100ee 0x1fe001802300b2) (w 0x2144265829700b9 0x1fc18f854714d2 0x1dc2e48023012a 0xa4001805b0006)) (q (w 0xa6002800b0026 0x132c270879d14b9 0x2d5c298825680bb 0x179469a82ef0aee) (w 0x9bc02e86c710fa 0x16425884810046 0xa402d88750b92 0x14001800b0026))) (q (q (w 0x38a412286488017 0x92009cbd51422 0x22ac3fb87ad13ae 0x132c27085ed004b) (w 0x270431185ba8053 0x7bc163405985de 0x354c37f82dd0226 0xd7c38180a3052a)) (q (w 0x275c076855480bb 0x22c3b6805d0f5a 0x8a42f6809500b2 0x8c28080131c16) (w 0x2704045876c80b3 0x354c2c781e9081e 0x127c2a68b3916ba 0x17b4705822900b2)))))) (q (q (q (q (q (w 0xa428080130046 0x8c04a82810cc6 0x2c00288830006 0x132c27080248053) (w 0x5541d68388804b 0x250c64286d3197e 0x269c094870d0312 0xb403088e51202)) (q (w 0x1fdc011809504de 0x17d42f68e431156 0xa400f84af0006 0x2c46680050016) (w 0x2ec05c818a803f 0x28401a821a8053 0x20e41f383f30eba 0x10bc30e82a103f2))) (q (q (w 0xd604a883500ae 0x10bc2e481d50321 0x159419686aa80b3 0xdf407d81130a1e) (w 0x10bc264844714f2 0x241c1be83d680bb 0x154423f84df065a 0x30c0b18093075e)) (q (w 0x62433586d900b2 0x8e4150805d0286 0xd404a842f00a2 0x153414f859880a3) (w 0x23f41d5811d05fe 0x6bc012861f09fe 0xa41f88e610b92 0x10c01a80950be2)))) (q (q (q (w 0x2c001802300a2 0x5c2012c005003e 0xd621785c903aa 0x1400f80570006) (w 0x2e005802510e2 0x3d400b8cb503a5 0x9943b482fb09c2 0x32a40188581010e)) (q (w 0x1c6c05885410026 0xc2a0886b0046 0x1fca009c00b000a 0x1eac6238431196a) (w 0x7e0a18149013a 0x63439683a911a9 0xb3c308863506ba 0x55c11182c90596))) (q (q (w 0x17d4043801f129a 0x18439c85130fe2 0x156c011889d04de 0x1c742bb8180803f) (w 0x14c42a380bd0b36 0x9bc0308739003e 0x66a00fc023113a 0xbcc0aa815101fe)) (q (w 0x253431682cb059e 0x228c11482e513fa 0x1c6c137878b003e 0x22743f8802312a2) (w 0x140018013114a 0x1544b9800b105e 0x151c25d40138016 0xfc4fe885105de))))) (q (q (q (q (w 0x8c38d826f0452 0x10c03b88a30b92 0x20bc02d88a50032 0x228402b80350033) (w 0xc00580130032 0x7940384005800a 0x33e2005c5410062 0x11742c4860d02ee)) (q (w 0x177431181d9084a 0x2ee4091803d0302 0x4e38e818d0e3a 0x11e423e842504e5) (w 0x72409c401980da 0x2a424d81a8803f 0x174c59140258a26 0x24075801e8063))) (q (q (w 0x1460068972807f 0x29a202ac7e90049 0x34021405d8996 0x1b62a6803c80c3) (w 0x1c62a3840d0c19 0x1ef203fc1d706b1 0xd40294093800a 0xefc0104035805e)) (q (w 0x2e0c01e402197de 0xff204ac7e9031a 0xff204ec3cd1552 0x1842041c3cd0106) (w 0x1b6112803100da 0x1842050c2ff1921 0x2092038c22500e2 0x2c610280938126)))) (q (q (q (w 0x328461782e102f1 0x79c29c40b3844a 0x2e62168932816b 0x4405c86790079) (w 0x2ee19084428173 0x63405d800f08ed 0xc7c1c58352801f 0xca42f2400f801e)) (q (w 0x107c357857712ca 0x15dc57640c39abe 0xbbc43e88490996 0x128c05440c38186) (w 0x1b1c3d98c92818f 0x1f4c06187c28193 0x14a2061c7bf0f92 0xcec01e40cb8a62))) (q (q (w 0x16602c80b6819f 0x9205bc3590c79 0x2ea069c0c5063e 0x24ec34a40bb864a) (w 0x5141fe40d58316 0x37e0018dda81b7 0x3860018cd30fad 0x243429d8633003d)) (q (w 0xd143e980bf07ce 0x179c4c985cd0f92 0x364097401f8fae 0x7c3eb85e71326) (w 0x37c3de87bf01c2 0x264a00fc0230006 0xc00f80d9801a 0x3862f6884a803f)))))))) (q (q (q (q (q (q (q (w 0x7c55480951105 0x15aa073c5010582 0xbc0c684e71212 0xa9c53e854a81d3) (w 0x28141c683bf0b0e 0x3ae01781f701d2 0x11cc2f880430522 0x3b60738835003e)) (q (w 0x7dc05b83bf01d1 0x10c2208291005e 0x11cc073884b0be2 0x34ac16a40b7803e) (w 0xa44034870f0042 0x7c00d82c1072e 0x3a6075801e8043 0x15a41ee83e70e9d))) (q (q (w 0x26463882ef0aee 0x132c0a9887d0bca 0x17c413788a108c2 0x10c73086a11c22) (w 0x11cc05b802101d2 0x39c011801f0036 0x2ac04f402181da 0xe5c034812308d2)) (q (w 0xe7c47940698012 0x31402a838d140a 0xb7c038405580d2 0x6c02a897280d3) (w 0x22e202ac021003e 0xe341cd80c5038e 0x2d8c45b80b90496 0x15427e836315f6)))) (q (q (q (w 0x8600f801b0042 0x329c26d8af50079 0x4dc077813b008e 0x6c73a81e1020e) (w 0x31ec2b6800d031e 0x8c202ac3d905be 0x2814202806f17f2 0xf6400f806909ca)) (q (w 0x7c02a8c7b0ada 0x10c437f40218042 0x6c44185ed001e 0x3e00f80210012) (w 0x11ec552837109ed 0x28fc07e833d0b6e 0x239434b896511de 0x28fa034c6a90d5e))) (q (q (w 0x1a2425a89750512 0x24ac167810503a2 0x23417882f300d2 0x1e3c1d48c150122) (w 0x228444989051a9e 0x13c04a87f71156 0x220c2f6826f0452 0x8400f8e431c16)) (q (w 0x3c07082810046 0x13e2f687ce801f 0x1f545c1400f801e 0x87c10b86fe80d3) (w 0x13fc00f801b0012 0xe2038c00f0042 0xda434e813512ca 0x4944a78481071e))))) (q (q (q (q (w 0x20840348001050a 0x1f8427f80231232 0x6c010800f0b9a 0x212c2f88043003e) (w 0x4d41b6403980e2 0x12041c78369030e 0x24640348001024a 0x20e427f80230b92)) (q (w 0x17c402185cd0fbe 0x9bc00f801b106a 0x2360118839105e 0x228c3b783ff030d) (w 0x353a048c01f0046 0xffc1ef8767010a 0x7c011818707ce 0x24601180910452))) (q (q (w 0x224c45f8d510ed9 0xda409a85ff0122 0x71c0928481071e 0x1a448980010526) (w 0x6c2e489191042 0x1c404684ff003e 0xe41378021001e 0xda409a40918046)) (q (w 0x1a40008125071e 0x1cbc04ac01b1232 0x39846a880dd0ee2 0x24446388970766) (w 0x8c0388039011a 0x8427f801f0036 0x24340c34039801e 0x244c09280950902)))) (q (q (q (w 0x414981c70012 0x172448c882100d2 0x1f4c3e487cf04de 0x13fc00780390f7e) (w 0x8c010801f0036 0x62449789f8801f 0x312c042811703ce 0x7942eb80d30202)) (q (w 0x2134412801f0046 0x1c614980e48073 0x23600d80090fc2 0x1b942e484b10191) (w 0x34c02184610996 0x23442280ad010a 0x209442688470072 0x144c0118021003e))) (q (q (w 0x1f40c14039801e 0x13cc177809f0996 0x1714062801101ae 0x2a741d986df00f6) (w 0x50c07d803f015e 0x259435481890316 0x196434689010c72 0x9424081e7010a)) (q (w 0x2d8c02180a91896 0x7c00d81e50bde 0x8400780390046 0x2403887de804b) (w 0x257a01fc01f0036 0xa9c02682ef011e 0x1aec3bf87df010a 0x31c30780d3018a)))))) (q (q (q (q (q (w 0x144c00d85f508be 0x2492026c01f0fba 0x149428f82c7162a 0x208466a803d0c06) (w 0x271203dc48b0002 0x23616482df1a9a 0x10b403d82e7010a 0x1f7c149848b0002)) (q (w 0x94026801f0036 0x23e00780390042 0x187426586c70545 0x12044da84f30123) (w 0x124046870d10fe 0x20c43ee801f0046 0x26d464f81528093 0x1b1c03f887e811b))) (q (q (w 0x187424582a30566 0x440248085011a 0x1724258804d011e 0x940078039003e) (w 0x9bc012803f105e 0x16fa01fc0230072 0x2403881c9038e 0x302004c5c90036)) (q (w 0x2a406986330902 0x2442304049868a 0x5640248043011a 0x6c45188950e7e) (w 0x3c2e484b10042 0x13600f80250012 0x21415382ef13f9 0x38a038c0d3018a)))) (q (q (q (w 0x214416a83b903ae 0xa8c15986c710fe 0x23448c861d0916 0x9bc026822900e2) (w 0x12c401f80230072 0x94004800f0b92 0x239c06a404d803e 0xb2416f80851256)) (q (w 0x421682e700f6 0x183c14980430916 0x8c004804d0022 0xe40078021003e) (w 0x33a01fc03f004a 0x13626d83e300de 0x10c192805d08c1 0x1dc40428049009a))) (q (q (w 0x3746a880ad0e5e 0x172400483b3112e 0x144c011801f0036 0x229401088c71072) (w 0x3c01c8025007e 0x15dc6ee8624804b 0x2c344f782ef07ce 0x1204300808518b2)) (q (w 0x34c08081e70a62 0x1f146258af30152 0x4b201cc26f03ca 0x2144363851f03ae) (w 0x1874159835110fe 0x12c400489190916 0x1a1c0fd403f8b92 0x1ec16480851256))))) (q (q (q (q (w 0x44149842d05ce 0x2401f8001011a 0x9bc114803900e2 0x1efc3e987c90fa2) (w 0x7c00780250f7a 0x144000c0230042 0x240348912801f 0x29a006c00d09fe)) (q (w 0xc1404084b112ae 0x4616f85c9089a 0xf642b6800f001a 0x60108001003e) (w 0x36280801f013a 0x144420184dd0dc5 0x7c000815d1106 0xa34078400f879a))) (q (q (w 0x1bfc6a982ef1382 0x164460a86070c02 0x9942d3881100de 0x25bc201858d0eda) (w 0x8a4288849b1aa2 0x220c482884b1126 0xa0400785ed1c16 0x8c00d83cd02ba)) (q (w 0x36006801f0002 0x31b429382b90925 0x1504032861503ca 0xf3406d400f8232) (w 0x1b3c10586248043 0x2bec285858f004e 0x13ac01081e518da 0x5745ab800f057e)))) (q (q (q (w 0x3e08c8541079a 0x36000801f001a 0x8600f80830001 0xe3c08e84150259) (w 0x8427f89190faa 0xf340ae8009057e 0x26000801f0036 0x5bc3384021801a)) (q (w 0xafc2258b14804b 0xf340ae803f10a2 0xe602d81190a82 0x40068021004a) (w 0x24027800d803e 0x3c66880388013 0x400f800d0012 0x164400a81e08013))) (q (q (w 0x1b4018895300de 0x6c15580550bda 0x204420583d905be 0xb140c2400d98f6) (w 0x2cc0bc82af00fa 0x2046508d9309d6 0x20440068541004e 0x15b463d82df0816)) (q (w 0x63c00f800107b2 0x304c22740018012 0x15cc533822f031a 0x2d5c3f0839d0a06) (w 0x10c400980bd010e 0x17b442585d701ee 0xc000884103f2 0x361528bf88013))))))) (q (q (q (q (q (q (w 0x304c5ae867504ba 0x175c1be84811096 0xadc3fd8a930bda 0x44208009022e) (w 0x1d4c6438003108e 0x401187bf108e 0x98405a83d48013 0x5c65a86d0801f)) (q (w 0x1d4181401589c2 0x5c31086d11492 0x25ac20f84cb0aee 0x543cc81b505ea) (w 0x2d5c007808518ee 0x1f1400980bd010e 0x1f0c1f885ed0f9e 0x14058826f0f92))) (q (q (w 0x2fe45af400f8002 0x152458682a50902 0x1ca009c5310a8e 0x139438686210d62) (w 0x12040c6831d0b0e 0x19d40068c90802b 0x4c5ab80151826 0x1e62006c26f07e2)) (q (w 0x3c3e3800d05c6 0xb44a88901134e 0x1edc2f687c50f9e 0xfc405f87d704de) (w 0x2c43e987c90f86 0x40118009000a 0x3dc03b82f68013 0x360008035005e)))) (q (q (q (w 0x10a007c42f0541 0x321c0018029001a 0x1efc42088470ea6 0x3600480010046) (w 0x1466880c301bd 0x40118009001a 0x1c2403185328013 0x6d401d84c7129a)) (q (w 0x49c3f080a30726 0x321c42782a10862 0x48c0008841108e 0xc00480bb007a) (w 0x254457d8bcd0f7e 0x175c2f6884b1772 0x7943df80030046 0x17cc422400d8012))) (q (q (w 0x4e0008841022e 0x1d4c0118c87001a 0x243df8847109a 0xb3c6bf400d8002) (w 0x136400386830466 0x1e1378491092a 0xea400380cb0095 0x2fc0f281230332)) (q (w 0x19a00ac1e707e2 0xcb42bc852b000e 0x543e383d104d6 0x1d443bc8b2b03ce) (w 0x25445dc8901134e 0x17b43e287cf005a 0x8a405f826f0fae 0x1f243e883f10046))))) (q (q (q (q (w 0x1edc3e587c30fa6 0x794049800d000a 0x10a003c0010012 0x321c0148013001e) (w 0x2104423884d0ea6 0x40048005109e 0x1f5a004c023000e 0x1f241f880bf0186)) (q (w 0x243df87c30fa6 0x1e00080070046 0x1d7c42680890025 0x2600087bf1082) (w 0x321c42280ad1099 0x3600088250f7e 0x3e00180d9000d 0x1c03085f10555))) (q (q (w 0x4402880068027 0x3c00983d90ada 0x2ff40a04007800e 0x3cc2a18bb5008e) (w 0x794648835f05ae 0x17c000807907b6 0x282007c003000e 0x37c02f800f0602)) (q (w 0x3242007c0070006 0x34402987b303d2 0x40078cd11326 0x1c00180df00be) (w 0xcc0b38754801f 0x330c64882590266 0x3c08580410056 0x1f5c00380df00be)))) (q (q (q (w 0xf9c18a400f8006 0x7a464883990212 0x344029822d0f66 0x16943eb85e719a6) (w 0x43e189930f92 0xc008c00701be 0x5ec0354013801e 0x2fdc56481f512ba)) (q (w 0x37c4c98013002b 0x42007c003001e 0x54001800f0366 0x3c0d980df1326) (w 0xc7c2dd400f8006 0x22c3e382ef0032 0x34a4147822909e2 0x17ac021810f0bce))) (q (q (w 0x1f5c00387c907e6 0x31dc3e180df0f7a 0x1efc011826d0002 0x46001800f0eae) (w 0x334c35489010135 0x31dc00885d913d6 0x1f5c00787570046 0x3e00080030f7e)) (q (w 0x460a184471289 0xb34279863509ad 0x1aa455c83090bf6 0x1a5c133826912ca) (w 0x441758c150d3a 0x34a408782290f92 0x1edc3eb85e71326 0xbd400087c30f96)))))) (q (q (q (q (w 0xc3de87bf0f32 0x3e426580cc8023 0x8a41758143128a 0x264c34b89651a52) (w 0x1d2435486af0bce 0x8c06f80110bb2 0x1f5c007879905ea 0x36400187bf0f7a)) (q (w 0x400240038006 0x3e2f68058800b 0x4002884b000e 0x1442580570006) (w 0x1f3c000800e8023 0x1a8400380030022 0x127c6d3400f8022 0x14d401d87188023))) (q (q (w 0x440228c0b1662 0x15044aa8ca904ca 0x4600380010016 0x440f280970011) (w 0x2c3af83f30bae 0x211c42080070a82 0x3c0118001190e 0x32004c0050006)) (q (w 0x144c0038001006e 0x24011800500b6 0x60078003000e 0xc003801d034d) (w 0x1602880018002 0xc418f80a50239 0x141ec82df00da 0x380030002)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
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
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4011,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z974 18),Z2034,Z3111⟩,⟨⟨Z293,Z4117,Z293,Z293⟩,(R (R Z1232 u87 87) u96 96),Z2223,Z3505⟩,⟨Z519,(R u126 Z1546 126),(R Z2538 u97 97),Z3758⟩,⟨Z721,Z1866,(R u126 Z2781 126),(R Z3925 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4031 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1023,Z2083,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R Z4135 u112 112),(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,(R u18 Z1305 18),Z2258,Z3602⟩,⟨Z585,(R u98 Z1736 98),Z2624,Z3805⟩,⟨Z787,(R Z1900 u97 97),Z2897,(R Z3946 u96 96)⟩⟩,⟨⟨⟨Z172,(R Z4067 u96 96),Z172,Z172⟩,(R u18 Z1093 18),(R u34 Z2122 34),Z3357⟩,⟨⟨(R u1 Z411 1),Z4154,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u95 (R u91 Z1379 91) 95),(R (R Z2323 u111 111) u125 125),Z3642⟩,⟨Z617,Z1781,Z2678,Z3855⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1943 98),Z2948,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4095,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1154 u31 31) u55 55),(R u59 Z2173 59),Z3452⟩,⟨(R u65 Z450 65),Z1436,(R u126 Z2365 126),Z3697⟩,⟨Z651,(R u34 Z1813 34),(R (R Z2721 u55 55) u61 61),Z3904⟩,⟨(R u82 Z912 82),(R (R Z2008 u111 111) u119 119),Z3007,(R Z3988 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z4018 u87 87) u93 93),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z985 18),Z2044,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z309,Z4121,Z309,Z309⟩,Z1254,Z2229,Z3538⟩,⟨Z542,(R (R Z1629 u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3762⟩,⟨(R (R Z748 u31 31) u47 47),Z1877,(R u126 Z2788 126),Z3930⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4053 u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1038,Z2094,Z3318⟩,⟨⟨Z377,(R Z4139 u112 112),Z377,Z377⟩,(R u82 Z1325 82),(R Z2270 u112 112),Z3614⟩,⟨Z591,(R u98 Z1742 98),(R (R Z2642 u119 119) u123 123),Z3813⟩,⟨Z792,Z1905,(R (R Z2907 u119 119) u128 128),Z3951⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4072 u96 96),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1108 82),(R u34 Z2135 34),Z3395⟩,⟨⟨(R u1 Z421 1),Z4159,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1394,(R (R Z2328 u111 111) u125 125),Z3652⟩,⟨Z621,Z1791,Z2682,Z3861⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1950 98),(R (R Z2961 u123 123) u125 125),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4104,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1187,(R u59 Z2186 59),Z3463⟩,⟨Z471,(R (R Z1470 u31 31) u61 61),Z2446,Z3719⟩,⟨(R (R Z668 u79 79) u93 93),(R u98 Z1827 98),Z2732,(R Z3909 u112 112)⟩,⟨Z924,Z2013,(R u63 (R u59 Z3023 59) 63),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4023 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1000 82),(R Z2058 u112 112),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z317,Z4126,Z317,Z317⟩,Z1271,Z2236,Z3553⟩,⟨(R u91 Z554 91),(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2587 82) 98),Z3773⟩,⟨Z779,Z1886,Z2795,Z3935⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4057 u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1070 u87 87) u93 93),Z2103,Z3325⟩,⟨⟨Z398,Z4144,Z398,Z398⟩,Z1337,Z2283,Z3619⟩,⟨Z607,Z1753,Z2647,Z3826⟩,⟨Z797,(R u34 Z1916 34),Z2912,Z3957⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4076 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1115 82),(R u98 Z2152 98),Z3422⟩,⟨⟨(R u65 Z434 65),Z4165,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1412,Z2333,Z3668⟩,⟨Z630,(R Z1796 u97 97),Z2692,Z3881⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1979 u47 47) u55 55),(R u126 Z2992 126),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4108,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1192,Z2200,Z3488⟩,⟨Z491,Z1501,(R (R Z2456 u47 47) u64 64),Z3729⟩,⟨Z681,(R u98 Z1837 98),(R (R Z2748 u119 119) u125 125),Z3914⟩,⟨(R u91 Z952 91),Z2019,(R u63 (R u59 Z3035 59) 63),(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4027 u87 87),Z88,Z88⟩,(R u82 Z1010 82),Z2065,(R u126 Z3223 126)⟩,⟨⟨Z323,Z4130,Z323,Z323⟩,(R u18 Z1290 18),Z2247,Z3591⟩,⟨Z574,(R u34 Z1720 34),(R u59 Z2603 59),Z3799⟩,⟨Z783,Z1893,(R (R Z2880 u55 55) u64 64),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4061 u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1082 18),(R Z2114 u97 97),Z3337⟩,⟨⟨Z403,Z4148,Z403,Z403⟩,(R u95 (R u91 Z1372 91) 95),(R (R Z2300 u47 47) u61 61),Z3635⟩,⟨Z613,Z1777,Z2664,Z3832⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u98 Z1936 98),Z2932,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4083,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1126,(R u98 Z2160 98),Z3439⟩,⟨(R u65 Z443 65),(R u91 Z1424 91),(R u126 Z2361 126),Z3684⟩,⟨Z634,(R u34 Z1803 34),Z2699,Z3899⟩,⟨(R u82 Z906 82),Z1991,(R u126 Z2998 126),(R Z3981 u87 87)⟩⟩,⟨⟨⟨Z281,Z4112,Z281,Z281⟩,Z1224,(R (R Z2219 u111 111) u123 123),Z3495⟩,⟨(R Z510 u66 66),Z1512,Z2488,Z3739⟩,⟨Z704,(R u98 Z1841 98),Z2756,(R Z3919 u79 79)⟩,⟨Z970,Z2026,(R u59 Z3080 59),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4012,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z981 18),Z2040,Z3112⟩,⟨⟨(R Z296 u66 66),Z4118,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1233 u87 87) u96 96),Z2224,Z3506⟩,⟨Z525,(R (R Z1547 u93 93) u96 96),(R Z2539 u97 97),Z3759⟩,⟨Z722,Z1867,Z2782,Z3926⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4032 u87 87),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1025,Z2088,(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R Z4136 u112 112),(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,(R u82 Z1316 82),Z2259,Z3603⟩,⟨Z587,(R u98 Z1737 98),Z2630,Z3806⟩,⟨Z789,(R Z1901 u97 97),Z2901,Z3947⟩⟩,⟨⟨⟨Z173,(R Z4068 u96 96),Z173,Z173⟩,(R u18 Z1094 18),(R u34 Z2125 34),Z3380⟩,⟨⟨(R u1 Z415 1),Z4155,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u91 Z1381 91),(R Z2324 u111 111),Z3644⟩,⟨Z618,Z1782,Z2679,Z3856⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1944 98),Z2958,(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4097,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1155 u31 31) u55 55),(R u59 Z2178 59),Z3458⟩,⟨(R u65 Z452 65),Z1440,(R u126 Z2374 126),Z3703⟩,⟨Z653,(R u34 Z1814 34),(R (R Z2722 u55 55) u61 61),Z3906⟩,⟨(R u82 Z914 82),(R (R Z2009 u111 111) u119 119),(R u126 Z3010 126),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4019 u87 87) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z986 18),Z2047,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z310,Z4122,Z310,Z310⟩,(R Z1259 u27 27),Z2230,Z3540⟩,⟨(R u91 Z546 91),(R (R Z1630 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3763⟩,⟨(R (R Z749 u31 31) u47 47),Z1880,Z2789,(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4054 u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1043,Z2096,Z3319⟩,⟨⟨Z378,Z4141,Z378,Z378⟩,(R u82 Z1328 82),(R Z2271 u112 112),Z3616⟩,⟨Z598,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2644 u123 123),Z3816⟩,⟨Z793,(R u34 Z1906 34),(R (R Z2909 u119 119) u128 128),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4073 u96 96),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1109 82),(R u98 Z2145 98),Z3397⟩,⟨⟨(R u1 Z423 1),Z4160,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1406,Z2329,Z3661⟩,⟨Z622,Z1792,Z2683,Z3866⟩,⟨(R u18 Z887 18),Z1955,(R Z2962 u123 123),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4105 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1189,(R u59 Z2190 59),Z3464⟩,⟨Z472,(R (R Z1471 u31 31) u61 61),Z2448,Z3721⟩,⟨(R (R Z670 u79 79) u93 93),(R u98 Z1828 98),Z2736,Z3911⟩,⟨Z936,Z2014,(R u63 (R u59 Z3024 59) 63),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4024 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1007 82),(R Z2059 u112 112),(R u126 Z3220 126)⟩,⟨⟨Z318,Z4127,Z318,Z318⟩,(R u91 Z1277 91),Z2240,Z3560⟩,⟨(R u91 Z558 91),(R u34 (R u1 Z1668 1) 34),Z2594,Z3774⟩,⟨Z780,Z1887,(R u126 Z2799 126),Z3936⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4058 u93 93),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1075 u87 87) u93 93),Z2106,Z3327⟩,⟨⟨Z400,Z4145,Z400,Z400⟩,(R u95 (R u91 Z1368 91) 95),Z2285,Z3620⟩,⟨Z610,Z1764,Z2652,Z3829⟩,⟨Z814,(R u34 Z1918 34),(R u59 Z2926 59),Z3958⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4077 u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1119 82),(R u98 Z2154 98),Z3427⟩,⟨(R u65 Z437 65),Z1413,Z2342,Z3670⟩,⟨Z631,Z1799,Z2693,Z3895⟩,⟨(R u82 Z901 82),(R (R Z1982 u47 47) u55 55),Z2994,(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z275,Z4109,Z275,Z275⟩,Z1197,Z2205,Z3489⟩,⟨Z497,Z1502,(R (R Z2458 u47 47) u64 64),Z3733⟩,⟨Z694,(R u98 Z1838 98),(R (R Z2750 u119 119) u125 125),Z3915⟩,⟨Z953,Z2020,(R u59 (R Z3042 u27 27) 59),(R Z4000 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4028 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1011 82),Z2068,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z330,Z4131,Z330,Z330⟩,(R u18 Z1293 18),Z2252,Z3594⟩,⟨Z575,(R u34 Z1723 34),(R u59 Z2609 59),Z3800⟩,⟨Z784,Z1894,(R (R Z2881 u55 55) u64 64),Z3942⟩⟩,⟨⟨⟨Z139,(R Z4062 u93 93),Z139,Z139⟩,(R u18 Z1083 18),(R Z2115 u97 97),Z3339⟩,⟨⟨Z404,Z4149,Z404,Z404⟩,(R u95 (R u91 Z1373 91) 95),(R (R Z2302 u47 47) u61 61),Z3637⟩,⟨Z614,Z1778,Z2665,Z3841⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1937 98),(R Z2937 u61 61),(R (R Z3963 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4085 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1132,(R u98 Z2163 98),Z3445⟩,⟨(R u65 Z446 65),(R u91 Z1428 91),Z2362,Z3686⟩,⟨Z637,(R u34 Z1810 34),Z2700,(R Z3900 u87 87)⟩,⟨(R u82 Z907 82),Z1997,Z3001,(R Z3982 u87 87)⟩⟩,⟨⟨⟨Z287,Z4114,Z287,Z287⟩,Z1227,(R Z2220 u123 123),Z3496⟩,⟨Z512,Z1514,Z2512,Z3741⟩,⟨Z715,Z1850,Z2757,Z3921⟩,⟨(R u18 Z971 18),Z2028,(R u59 Z3081 59),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4013,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 Z982 18),Z2041,Z3113⟩,⟨⟨Z300,Z4119,Z300,Z300⟩,Z1235,Z2227,Z3524⟩,⟨(R Z536 u27 27),Z1617,(R u34 (R u18 Z2551 18) 34),Z3760⟩,⟨Z723,Z1874,Z2783,Z3928⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4050 u93 93) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1027,Z2091,(R (R u126 Z3229 126) u128 128)⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z4137 u112 112),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,(R u82 Z1319 82),Z2265,Z3604⟩,⟨Z588,(R u98 Z1739 98),Z2636,Z3808⟩,⟨Z790,(R Z1903 u97 97),Z2904,Z3949⟩⟩,⟨⟨⟨Z184,(R Z4069 u96 96),Z184,Z184⟩,(R u82 Z1103 82),(R u34 Z2128 34),Z3382⟩,⟨⟨(R u1 Z417 1),Z4156,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u95 (R u91 Z1384 91) 95),(R (R Z2325 u111 111) u125 125),Z3649⟩,⟨Z619,Z1789,Z2680,Z3857⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4099,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1182,(R u59 Z2180 59),Z3460⟩,⟨Z455,Z1455,(R u126 Z2375 126),Z3706⟩,⟨(R (R Z665 u79 79) u93 93),Z1824,(R (R Z2724 u55 55) u61 61),Z3907⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2010 u111 111) u119 119),Z3015,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4020 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z997 82),Z2053,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z314,(R Z4124 u112 112),Z314,Z314⟩,(R u91 Z1264 91),Z2233,Z3542⟩,⟨Z547,(R (R Z1631 u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3764⟩,⟨(R (R Z750 u31 31) u47 47),Z1881,(R u126 Z2793 126),Z3933⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4055 u93 93),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1044,Z2100,Z3321⟩,⟨⟨Z387,Z4142,Z387,Z387⟩,(R u82 Z1332 82),(R Z2275 u112 112),Z3617⟩,⟨Z600,Z1746,(R (R Z2645 u119 119) u123 123),Z3817⟩,⟨Z794,(R u34 Z1910 34),(R (R Z2910 u119 119) u128 128),Z3955⟩⟩,⟨⟨⟨Z194,(R Z4074 u96 96),Z194,Z194⟩,(R u82 Z1113 82),(R u98 Z2148 98),Z3399⟩,⟨⟨(R u1 Z424 1),Z4162,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1407,Z2330,Z3663⟩,⟨Z624,(R Z1794 u97 97),Z2690,Z3868⟩,⟨(R u18 Z890 18),Z1958,(R (R Z2964 u123 123) u125 125),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4106,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1190,(R Z2192 u47 47),Z3465⟩,⟨(R Z483 u2 2),(R (R Z1473 u31 31) u61 61),Z2450,Z3724⟩,⟨Z671,(R u98 Z1829 98),Z2745,Z3912⟩,⟨(R Z941 u27 27),Z2016,(R u63 (R u59 Z3029 59) 63),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4025 u87 87) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1008 82),(R Z2063 u112 112),(R u126 Z3221 126)⟩,⟨⟨Z320,Z4128,Z320,Z320⟩,(R Z1286 u93 93),Z2241,Z3582⟩,⟨(R Z560 u79 79),(R u34 (R u1 Z1669 1) 34),(R u59 Z2596 59),Z3793⟩,⟨Z781,Z1888,Z2802,Z3937⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4059 u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,Z2109,Z3328⟩,⟨⟨Z401,Z4146,Z401,Z401⟩,(R u91 Z1369 91),(R (R Z2297 u47 47) u61 61),Z3632⟩,⟨Z611,Z1769,Z2653,Z3830⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u34 Z1922 34),(R u59 Z2927 59),Z3959⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4079,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1120 82),(R u98 Z2157 98),Z3432⟩,⟨(R u65 Z440 65),(R Z1418 u27 27),Z2344,Z3680⟩,⟨Z632,(R u34 Z1801 34),Z2696,Z3896⟩,⟨(R u82 Z902 82),(R (R Z1983 u47 47) u55 55),Z2995,(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z276,Z4110,Z276,Z276⟩,Z1200,Z2211,Z3491⟩,⟨Z498,Z1503,(R (R Z2459 u47 47) u64 64),Z3735⟩,⟨Z695,(R u98 Z1839 98),(R (R Z2752 u119 119) u125 125),Z3916⟩,⟨(R u91 Z963 91),Z2021,Z3071,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4029 u87 87),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1012 82),Z2070,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z333,(R Z4133 u112 112),Z333,Z333⟩,(R u18 Z1299 18),Z2253,Z3595⟩,⟨Z579,(R u34 (R Z1729 u2 2) 34),(R u59 Z2614 59),Z3801⟩,⟨Z785,Z1898,(R (R Z2883 u55 55) u64 64),(R Z3943 u87 87)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4063 u93 93),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1087 18),(R Z2116 u97 97),Z3351⟩,⟨⟨Z405,Z4150,Z405,Z405⟩,(R u91 Z1375 91),Z2309,Z3639⟩,⟨Z615,Z1779,Z2666,Z3850⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1938 98),Z2946,(R (R Z3965 u79 79) u93 93)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4091,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1151 u31 31) u55 55),Z2166,Z3446⟩,⟨(R u65 Z447 65),(R u91 Z1429 91),(R u126 Z2363 126),Z3688⟩,⟨Z638,(R u34 Z1811 34),Z2706,(R Z3902 u93 93)⟩,⟨(R u82 Z909 82),(R (R Z2005 u111 111) u119 119),(R u126 Z3003 126),(R Z3985 u93 93)⟩⟩,⟨⟨⟨Z288,(R Z4115 u112 112),Z288,Z288⟩,(R (R Z1229 u87 87) u96 96),(R (R Z2221 u111 111) u123 123),Z3498⟩,⟨Z513,(R Z1525 u62 62),Z2525,Z3745⟩,⟨Z719,Z1852,(R Z2778 u62 62),(R Z3922 u87 87)⟩,⟨(R u18 Z972 18),Z2029,Z3091,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4014,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z984 18),Z2043,Z3117⟩,⟨⟨Z308,Z4120,Z308,Z308⟩,Z1242,Z2228,Z3536⟩,⟨(R u91 Z541 91),(R (R Z1628 u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3761⟩,⟨(R (R Z747 u31 31) u47 47),Z1875,(R u126 Z2787 126),Z3929⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4051 u93 93),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1037,Z2093,Z3317⟩,⟨⟨Z353,(R Z4138 u112 112),Z353,Z353⟩,(R u82 Z1323 82),Z2269,Z3613⟩,⟨Z590,(R u98 Z1740 98),(R (R Z2641 u119 119) u123 123),Z3809⟩,⟨Z791,(R Z1904 u97 97),(R (R Z2906 u119 119) u128 128),Z3950⟩⟩,⟨⟨⟨Z185,(R (R Z4070 u96 96) u112 112),Z185,Z185⟩,(R u82 Z1107 82),(R u34 Z2132 34),Z3385⟩,⟨⟨(R u1 Z420 1),Z4158,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R u91 Z1391 91) u123 123),(R (R Z2326 u111 111) u125 125),Z3651⟩,⟨Z620,Z1790,Z2681,Z3860⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1949 98),(R (R Z2960 u123 123) u125 125),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4103,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1184,(R u59 Z2184 59),Z3462⟩,⟨Z463,(R (R Z1469 u31 31) u61 61),(R Z2377 u112 112),Z3716⟩,⟨(R (R Z667 u79 79) u93 93),(R u98 Z1826 98),(R (R Z2726 u55 55) u61 61),Z3908⟩,⟨Z917,Z2011,(R u63 (R u59 Z3019 59) 63),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4022 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z998 82),Z2056,(R Z3121 u123 123)⟩,⟨⟨Z315,Z4125,Z315,Z315⟩,(R u91 Z1265 91),Z2235,Z3543⟩,⟨(R u91 Z548 91),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2586 82) 98),Z3765⟩,⟨Z777,Z1882,(R u126 Z2794 126),Z3934⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4056 u93 93) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1059,Z2102,Z3323⟩,⟨⟨Z391,Z4143,Z391,Z391⟩,(R u82 Z1334 82),Z2276,Z3618⟩,⟨Z606,Z1752,(R (R Z2646 u119 119) u123 123),Z3823⟩,⟨Z796,(R u34 Z1911 34),(R Z2911 u128 128),Z3956⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4075 u96 96),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1114 82),(R u98 Z2151 98),Z3417⟩,⟨⟨(R u1 Z426 1),Z4163,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1411,Z2331,Z3665⟩,⟨Z628,(R Z1795 u97 97),Z2691,Z3875⟩,⟨(R u18 Z891 18),Z1962,Z2965,(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z244,Z4107,Z244,Z244⟩,Z1191,Z2198,Z3467⟩,⟨Z486,Z1500,Z2453,Z3725⟩,⟨Z680,(R u98 Z1836 98),(R (R Z2747 u119 119) u125 125),Z3913⟩,⟨(R u91 Z951 91),Z2017,(R u63 (R u59 Z3030 59) 63),Z3998⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4026 u87 87),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1009 82),Z2064,(R u126 Z3222 126)⟩,⟨⟨Z322,Z4129,Z322,Z322⟩,Z1288,Z2242,Z3589⟩,⟨Z565,(R u34 Z1719 34),(R u59 Z2602 59),Z3794⟩,⟨Z782,Z1892,Z2859,Z3938⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4060 u93 93),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1081 18),(R Z2112 u97 97),Z3335⟩,⟨⟨Z402,Z4147,Z402,Z402⟩,(R u91 Z1370 91),(R (R Z2299 u47 47) u61 61),Z3633⟩,⟨Z612,Z1770,Z2654,Z3831⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u98 Z1932 98),(R u59 Z2928 59),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4081,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1121 82),(R u98 Z2158 98),Z3434⟩,⟨(R u65 Z441 65),(R u91 Z1423 91),(R Z2354 u62 62),Z3682⟩,⟨Z633,(R u34 Z1802 34),Z2697,(R Z3897 u79 79)⟩,⟨(R u82 Z903 82),(R (R Z1984 u47 47) u55 55),(R u126 Z2997 126),(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z277,Z4111,Z277,Z277⟩,Z1202,(R (R Z2217 u111 111) u123 123),Z3493⟩,⟨(R Z509 u66 66),Z1506,(R (R Z2460 u47 47) u64 64),Z3738⟩,⟨Z703,(R u98 Z1840 98),Z2753,Z3918⟩,⟨(R Z966 u87 87),Z2025,(R u59 Z3079 59),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4030 u87 87),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1021,Z2077,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R Z4134 u112 112),(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,(R u18 Z1302 18),Z2257,Z3596⟩,⟨Z581,(R u98 Z1735 98),Z2623,Z3803⟩,⟨Z786,(R Z1899 u97 97),(R (R Z2884 u55 55) u64 64),(R Z3945 u93 93)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4065 u96 96),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1088 18),Z2117,Z3352⟩,⟨⟨Z406,Z4153,Z406,Z406⟩,(R u95 (R u91 Z1378 91) 95),Z2320,Z3641⟩,⟨Z616,Z1780,Z2671,Z3854⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1942 98),Z2947,(R (R Z3966 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4093,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1153 u31 31) u55 55),Z2170,Z3451⟩,⟨(R u65 Z449 65),(R u91 Z1430 91),Z2364,Z3690⟩,⟨Z643,(R u34 Z1812 34),Z2710,(R Z3903 u96 96)⟩,⟨(R u82 Z910 82),(R Z2006 u111 111),(R u126 Z3004 126),(R Z3986 u93 93)⟩⟩,⟨⟨⟨Z289,Z4116,Z289,Z289⟩,(R (R Z1230 u87 87) u96 96),(R (R Z2222 u111 111) u123 123),Z3500⟩,⟨Z517,(R u126 Z1545 126),(R Z2537 u97 97),Z3756⟩,⟨Z720,Z1854,(R Z2779 u62 62),(R Z3924 u93 93)⟩,⟨(R u18 Z973 18),Z2031,(R Z3097 u64 64),Z4010⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
