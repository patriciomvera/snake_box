import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2047656 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1548349) (lf 132507057873069) (lf 16644292728)) (node (lf 100615985488007) (lf 1663051) (lf 139104933028021) (lf 13826023502)) (node (lf 15637815465) (lf 12618104419557713788950) (lf 8658067577) (lf 136355548954736)) (node (lf 102816619602099) (lf 63229100089443) (lf 3375473) (lf 102816619602099))) (node (node (lf 11208417415) (lf 7084401006900703232156) (lf 7449960527) (lf 16107044899)) (node (lf 8043618172539944263826) (lf 13758980237) (lf 7986667575) (lf 15369617486)) (node (lf 129205167055019) (lf 136904298930391) (lf 3359023) (lf 129205167055019)) (node (lf 12685058227) (lf 57731273252903) (lf 3473785) (lf 12685058227))) (node (node (lf 13624369291) (lf 1663171) (lf 132506990739664) (lf 15033876534)) (node (lf 1859747) (lf 62127843434573) (lf 8389615731) (lf 15034171482)) (node (lf 15906218125) (lf 990912328639266970) (lf 3522875) (lf 15906218125)) (node (lf 100617327796375) (lf 108807751488355205353373736) (lf 12215091254) (lf 100617327796375))) (node (node (lf 10403094675) (lf 56630687948871) (lf 134156727894226) (lf 131953878499386)) (node (lf 127005875314855) (lf 133605092909203) (lf 139104664527069) (lf 15705350250)) (node (lf 62125695688749) (lf 1843419) (lf 3490139) (lf 62125695688749)) (node (lf 136902151184565) (lf 109412288176133265261609002) (lf 11678236718) (lf 136902151184565)))) (node (node (node (lf 1597575) (lf 139101174472891) (lf 139104396091597) (lf 12483584058)) (node (lf 963870386419851398) (lf 99740291233316286277107722) (lf 9150688575524852891828) (lf 1835203)) (node (lf 1400875) (lf 119311441748167) (lf 3285391) (lf 138555109113976)) (node (lf 133602810945683) (lf 8929260084949279064226) (lf 3539313) (lf 133602810945683))) (node (node (lf 73735) (lf 4228341807) (lf 7449731119) (lf 16912769148)) (node (lf 990895282651873428) (lf 15906611405) (lf 113643749955258445950943288) (lf 133054732320846)) (node (lf 8633859947400709554314) (lf 1008925627905638600) (lf 3506479) (lf 8633859947400709554314)) (node (lf 12416622741) (lf 108203214782563297027211302) (lf 3375485) (lf 12416622741))) (node (node (lf 1171471) (lf 1646787) (lf 1085497268139327664) (lf 136351656640566)) (node (lf 1417385) (lf 132506252353741) (lf 8255332459) (lf 131956025983066)) (node (lf 91277957943850287122169870) (lf 139103053766869) (lf 3293509) (lf 91277957943850287122169870)) (node (lf 100617260679318) (lf 136904835915977) (lf 14362574934) (lf 100617260679318))) (node (node (lf 12013723795) (lf 127008023060679) (lf 1099011914909499570) (lf 1597632)) (node (lf 127005338427527) (lf 7852433491) (lf 139104597278908) (lf 16644874360)) (node (lf 132503030849709) (lf 1794263) (lf 3359079) (lf 132503030849709)) (node (lf 1116998273120764072) (lf 130307900334251) (lf 1294403) (lf 1116998273120764072)))) (node (node (node (lf 1335443) (lf 139100906021037) (lf 8855504637150434525356) (lf 13825761358)) (node (lf 1269787) (lf 129206509461643) (lf 8121147495) (lf 15436636262)) (node (lf 90068884532266470469812234) (lf 1777753) (lf 3514795) (lf 90068884532266470469812234)) (node (lf 133603213598867) (lf 860261) (lf 3506547) (lf 133603213598867))) (node (node (lf 5033287691) (lf 106115490054320) (lf 111225898279995991999184976) (lf 15033810990)) (node (lf 87421510402190) (lf 12322920481182758551622) (lf 136905641238713) (lf 15034138710)) (node (lf 12684992683) (lf 12765696388194831515674) (lf 3408183) (lf 12684992683)) (node (lf 1499191) (lf 127558852821190) (lf 3383707) (lf 1499191))) (node (node (lf 96217938911371) (lf 1745097) (lf 63228563054643) (lf 113262180548666)) (node (lf 1876141) (lf 1728595) (lf 8255266875) (lf 1876192)) (node (lf 97318524510351) (lf 123709890928797) (lf 3457359) (lf 97318524510351)) (node (lf 3825655849) (lf 136904835670185) (lf 15436316774) (lf 3825655849))) (node (node (lf 14161436819) (lf 7896134315035445444742) (lf 112434676543674628493180980) (lf 1835200)) (node (lf 8486285992611741450374) (lf 14295916693) (lf 1056879) (lf 133056342933606)) (node (lf 132504104607917) (lf 1761439) (lf 3539303) (lf 132504104607917)) (node (lf 94905178124558541550665770) (lf 129758144315562) (lf 14631026778) (lf 94905178124558541550665770)))) (node (node (node (lf 79187223900077411688054791) (lf 106115557073053) (lf 7584211047) (lf 1335397)) (node (lf 120409073885339) (lf 7315497035) (lf 7986896983) (lf 16241942642)) (node (lf 102815948431499) (lf 5973401673) (lf 3178789) (lf 102815948431499)) (node (lf 8929061900174174208146) (lf 1908965) (lf 3375481) (lf 8929061900174174208146))) (node (node (lf 10403045515) (lf 1597507) (lf 132507057856721) (lf 13087719478)) (node (lf 811043) (lf 114912858300559) (lf 136905574121656) (lf 131955757547606)) (node (lf 11879686285) (lf 121510733373595) (lf 3522871) (lf 11879686285)) (node (lf 93696104730988573316399126) (lf 127008761233574) (lf 3506559) (lf 93696104730988573316399126))) (node (node (lf 113811198828687) (lf 1876181) (lf 111830139851395168316571698) (lf 12483076154)) (node (lf 56628540203047) (lf 133605092925651) (lf 114852675792889672658419804) (lf 16242180210)) (node (lf 96768768655502) (lf 139103053717661) (lf 3473751) (lf 96768768655502)) (node (lf 136901614297269) (lf 9150666052578913616040) (lf 16644276344) (lf 136901614297269))) (node (node (lf 1237015) (lf 15638012103) (lf 139104664576213) (lf 16107700336)) (node (lf 11879653543) (lf 16443482325) (lf 1007679) (lf 133056611369066)) (node (lf 32439284424723) (lf 15101305041) (lf 3457387) (lf 32439284424723)) (node (lf 103366643826858) (lf 68727060930667) (lf 15436333158) (lf 103366643826858))))) (node (node (node (node (lf 1138823) (lf 106115557187765) (lf 139104127639757) (lf 16912728188)) (node (lf 118209782210711) (lf 50033081294923) (lf 136905641074869) (lf 14362894422)) (node (lf 12416524425) (lf 12618104419557713690646) (lf 8658067569) (lf 138554572243056)) (node (lf 100617462112403) (lf 106994141352965631956762658) (lf 3441009) (lf 100617462112403))) (node (node (lf 13355901063) (lf 9298023808194401697964) (lf 7449960495) (lf 16107462768)) (node (lf 8043618172539944263818) (lf 14832771277) (lf 2039929) (lf 126457662455886)) (node (lf 129204361715851) (lf 136903762043081) (lf 3408175) (lf 129204361715851)) (node (lf 12148170901) (lf 108203214782563847118798918) (lf 3506553) (lf 12148170901))) (node (node (lf 13624500363) (lf 1728707) (lf 132506990739632) (lf 15369420854)) (node (lf 10773348927599370633250) (lf 62127843434569) (lf 8389615723) (lf 15369715802)) (node (lf 8707709976289488486540) (lf 1810525) (lf 3547567) (lf 8707709976289488486540)) (node (lf 101167352135846) (lf 136905372803303) (lf 12483526714) (lf 101167352135846))) (node (node (lf 12013707411) (lf 47834057990151) (lf 134156727894194) (lf 133053390143546)) (node (lf 127004935774343) (lf 133605361344659) (lf 139104664527037) (lf 16107044965)) (node (lf 62125695688745) (lf 1843415) (lf 3318163) (lf 62125695688745)) (node (lf 136902151184553) (lf 109412288176133265261412394) (lf 12215107638) (lf 136902151184553)))) (node (node (node (lf 1204363) (lf 103916399665309) (lf 139104396091565) (lf 1573027)) (node (lf 466967) (lf 129206509478091) (lf 9298262528114529304756) (lf 1876035)) (node (lf 58827026571307) (lf 14564384919) (lf 3350935) (lf 58827026571307)) (node (lf 102816619585683) (lf 8929278099347788546210) (lf 3359091) (lf 102816619585683))) (node (node (lf 13422895238) (lf 4228309039) (lf 1974385) (lf 102266258800686)) (node (lf 990895282651873420) (lf 15906480269) (lf 113643749955258445950812216) (lf 136353267253326)) (node (lf 8633913990596238000266) (lf 1794139) (lf 3522863) (lf 8633913990596238000266)) (node (lf 16443187381) (lf 128108608643239) (lf 3391869) (lf 16443187381))) (node (node (lf 3154239499) (lf 1679555) (lf 1990771) (lf 12886425658)) (node (lf 1482921) (lf 132506252353737) (lf 8255332443) (lf 133055537627226)) (node (lf 91277957943850287122137102) (lf 139103053766861) (lf 3244363) (lf 91277957943850287122137102)) (node (lf 1515577) (lf 136904835915945) (lf 14631010394) (lf 1515577))) (node (node (lf 14161207443) (lf 127007083520135) (lf 133605831098546) (lf 13825998926)) (node (lf 127005875298439) (lf 14564368595) (lf 139104060407996) (lf 16913309820)) (node (lf 106114751783081) (lf 1794255) (lf 3424615) (lf 106114751783081)) (node (lf 1531963) (lf 130307900137643) (lf 1597598) (lf 1531963)))) (node (node (node (lf 1597587) (lf 139100906021021) (lf 9298226494919463764140) (lf 14362632278)) (node (lf 102815008792731) (lf 129207314768011) (lf 8121147479) (lf 15705071722)) (node (lf 102816082665643) (lf 66526426882133) (lf 3547567) (lf 102816082665643)) (node (lf 6863008549520194945170) (lf 893029) (lf 3309941) (lf 6863008549520194945170))) (node (node (lf 10403029131) (lf 12953551032) (lf 111225898279995991999184944) (lf 15369355310)) (node (lf 319523) (lf 12322920481182758551566) (lf 136905641107641) (lf 15369683030)) (node (lf 11611234445) (lf 14832853203) (lf 3424567) (lf 11611234445)) (node (lf 93696104730989123407855654) (lf 127558852821158) (lf 3408255) (lf 93696104730989123407855654))) (node (node (lf 113811198697611) (lf 1876169) (lf 111830139851395719213367378) (lf 117660227125306)) (node (lf 1876149) (lf 50033618231379) (lf 8255135803) (lf 15436873830)) (node (lf 97318524477583) (lf 139103322218701) (lf 3490127) (lf 97318524477583)) (node (lf 66524279136297) (lf 9150666052579048063176) (lf 15704752234) (lf 66524279136297))) (node (node (lf 117108525670547) (lf 7047028807) (lf 139104933028083) (lf 1876160)) (node (lf 8486322021408760414342) (lf 14832836821) (lf 1056831) (lf 136354877866086)) (node (lf 132504104607913) (lf 1695903) (lf 3309929) (lf 132504104607913)) (node (lf 94905178124557991190806554) (lf 1062978719843958954) (lf 1835166) (lf 94905178124557991190806554)))) (node (node (node (lf 10134610055) (lf 139101174472877) (lf 7584211023) (lf 1876131)) (node (lf 102815008776331) (lf 14027432139) (lf 7986896951) (lf 16644595832)) (node (lf 129205167038635) (lf 8120901719) (lf 3260709) (lf 129205167038635)) (node (lf 1482805) (lf 1941733) (lf 3408249) (lf 1482805))) (node (node (lf 11476787339) (lf 614467) (lf 132507057856689) (lf 113261912113206)) (node (lf 1368227) (lf 114912858267791) (lf 136905573990584) (lf 133055269191766)) (node (lf 15906250925) (lf 14698569931) (lf 3391803) (lf 15906250925)) (node (lf 101717107957927) (lf 1908841) (lf 3539327) (lf 101717107957927))) (node (node (lf 927828394254614662) (lf 1026937276964864194) (lf 134706483716275) (lf 15369453626)) (node (lf 56628540137479) (lf 133605361361107) (lf 114852675792889672658419772) (lf 16644833400)) (node (lf 96218677297294) (lf 139103053652125) (lf 3490135) (lf 96218677297294)) (node (lf 106115288719529) (lf 1925227) (lf 16912711804) (lf 106115288719529))) (node (node (lf 3691175955) (lf 14564335817) (lf 139104664576181) (lf 16241918066)) (node (lf 12416524455) (lf 16443416725) (lf 974911) (lf 136355146301546)) (node (lf 63225878470707) (lf 15101272273) (lf 3506539) (lf 63225878470707)) (node (lf 103366643826842) (lf 110016824881924623227781164) (lf 15704768618) (lf 103366643826842))))) (node (node (node (node (lf 1204359) (lf 106115557187757) (lf 139104127639725) (lf 11678277678)) (node (lf 963857191810515078) (lf 58829979639883) (lf 139104664330421) (lf 14631329882)) (node (lf 15637881001) (lf 12618104419007622332438) (lf 8658034801) (lf 136355683172466)) (node (lf 133602945179827) (lf 133606435250403) (lf 3457393) (lf 133602945179827))) (node (node (lf 13356032135) (lf 9298010295745849426076) (lf 7449927759) (lf 16241680498)) (node (lf 8043618172539877081226) (lf 15906513101) (lf 66528306077753) (lf 128656685744206)) (node (lf 129205167022219) (lf 136904298930389) (lf 3440943) (lf 129205167022219)) (node (lf 16443154611) (lf 108203214782563847118798886) (lf 3539321) (lf 16443154611))) (node (node (lf 95118293049483) (lf 1859779) (lf 132506990543024) (lf 126456051843126)) (node (lf 1384611) (lf 7583965263) (lf 8389615707) (lf 126458467762266)) (node (lf 1433647) (lf 68725718605901) (lf 3178821) (lf 1433647)) (node (lf 101167352135830) (lf 132506789404873) (lf 1573020) (lf 101167352135830))) (node (node (lf 14161191059) (lf 56630687883271) (lf 134156727763122) (lf 136351925076026)) (node (lf 100617059360903) (lf 8043744303020015894674) (lf 139104597410012) (lf 16108003440)) (node (lf 7583703087) (lf 1843407) (lf 3514795) (lf 7583703087)) (node (lf 864792845495992488) (lf 109412288176132714901618730) (lf 12483543098) (lf 864792845495992488)))) (node (node (node (lf 1335435) (lf 139100906021045) (lf 132507057627309) (lf 1335363)) (node (lf 729111) (lf 129207314784459) (lf 9298276040562678857908) (lf 1597541)) (node (lf 58827831894059) (lf 14430134471) (lf 3449251) (lf 58827831894059)) (node (lf 133603213631667) (lf 1876069) (lf 3391859) (lf 133603213631667))) (node (node (lf 13423149193) (lf 106115557171377) (lf 70926084186217) (lf 12886327342)) (node (lf 8117414155484147122316) (lf 8707854109071898132620) (lf 113643749955258445145505848) (lf 138552290541646)) (node (lf 1417261) (lf 12765696388745191374922) (lf 3277107) (lf 1417261)) (node (lf 16443220149) (lf 128108608413863) (lf 3416479) (lf 16443220149))) (node (node (lf 3154239495) (lf 1745091) (lf 64329148555347) (lf 12482797626)) (node (lf 1876137) (lf 1008921229322191048) (lf 8255332411) (lf 136354072559706)) (node (lf 91277957943849737030778894) (lf 139103053766813) (lf 3359055) (lf 91277957943849737030778894)) (node (lf 3825655861) (lf 136905372803273) (lf 1835164) (lf 3825655861))) (node (node (lf 12013756563) (lf 127008023044231) (lf 2007157) (lf 14362869846)) (node (lf 6715398561535624495238) (lf 14832804051) (lf 1056891) (lf 128658296356966)) (node (lf 132503030849705) (lf 1794207) (lf 3457383) (lf 132503030849705)) (node (lf 33539064487963) (lf 129758144512202) (lf 13825720398) (lf 33539064487963)))) (node (node (node (lf 873787397950750854) (lf 106115557138589) (lf 9298240007367613317292) (lf 14631067738)) (node (lf 102814874558611) (lf 8043708269824413548682) (lf 8121147447) (lf 16107044931)) (node (lf 96218878664843) (lf 5973401685) (lf 3383707) (lf 96218878664843)) (node (lf 8929061901273753084066) (lf 958565) (lf 3342709) (lf 8929061901273753084066))) (node (node (lf 11476770955) (lf 12953551024) (lf 111225898279995991998988336) (lf 102266795671606)) (node (lf 352291) (lf 12322920481182758518798) (lf 136904835801273) (lf 126458199326806)) (node (lf 15906218155) (lf 121510733439179) (lf 3473719) (lf 15906218155)) (node (lf 93696104730989123407855638) (lf 1044962122311188646) (lf 3441023) (lf 93696104730989123407855638))) (node (node (lf 96217938911367) (lf 1745101) (lf 111830139851395719213367346) (lf 119859250413626)) (node (lf 1026919682631073954) (lf 63228026216531) (lf 2072701) (lf 15705309290)) (node (lf 96768768688294) (lf 123709890863261) (lf 3359063) (lf 96768768688294)) (node (lf 8120639543) (lf 8855486620552901755048) (lf 16107405424) (lf 8120639543))) (node (node (lf 117110136348821) (lf 14027399367) (lf 136905641320661) (lf 15436611686)) (node (lf 1384489) (lf 16443449557) (lf 1007735) (lf 138553901154406)) (node (lf 1080961229026328744) (lf 1008926177661403294) (lf 3359083) (lf 1080961229026328744)) (node (lf 103916399648939) (lf 129207784521898) (lf 1294437) (lf 103916399648939)))) (node (node (node (lf 11208351879) (lf 139101174472861) (lf 7584210991) (lf 15436374118)) (node (lf 120409073901723) (lf 14832738507) (lf 7986798679) (lf 119860592590926)) (node (lf 129204227498123) (lf 8120901717) (lf 3326245) (lf 129204227498123)) (node (lf 7852204085) (lf 2007269) (lf 3424633) (lf 7852204085))) (node (node (lf 13624270987) (lf 811075) (lf 132507057660081) (lf 117659958689846)) (node (lf 1400995) (lf 13893197967) (lf 1121530463204868280) (lf 136353804124246)) (node (lf 12684992653) (lf 14698569883) (lf 3440955) (lf 12684992653)) (node (lf 101717107957911) (lf 66528037642343) (lf 1294492) (lf 101717107957911))) (node (node (lf 927837191354310794) (lf 1630279) (lf 134706483585203) (lf 126456320278586)) (node (lf 100617059377319) (lf 133604958691475) (lf 114852675792889672658288700) (lf 16913268860)) (node (lf 1450033) (lf 8265136760400524181660) (lf 3539287) (lf 1450033)) (node (lf 136902151184567) (lf 59930565173323) (lf 1294371) (lf 136902151184567))) (node (node (lf 5838921751) (lf 15638077641) (lf 134706483601589) (lf 16644571256)) (node (lf 15637749927) (lf 48934106488855) (lf 909375) (lf 138554169589866)) (node (lf 63225610002451) (lf 123709823844560) (lf 3539307) (lf 63225610002451)) (node (lf 103366643761306) (lf 139104396091627) (lf 16107421808) (lf 103366643761306))))) (node (node (node (node (lf 1335431) (lf 106115557187741) (lf 130307900154029) (lf 12215148598)) (node (lf 963870386419851410) (lf 50033081278475) (lf 9298276040563618513076) (lf 1835075)) (node (lf 8560118009301034123400) (lf 14564384979) (lf 3162371) (lf 138554706460786)) (node (lf 133603213615283) (lf 8634112179769926238370) (lf 3482023) (lf 133603213615283))) (node (node (lf 7305658333200028598407) (lf 4228341815) (lf 7449927727) (lf 16644333688)) (node (lf 990878240020267148) (lf 14027432077) (lf 113643749955258445950943320) (lf 131955220676686)) (node (lf 6862972516324592599178) (lf 136904298930377) (lf 3457327) (lf 6862972516324592599178)) (node (lf 12685090997) (lf 108203214782563847118569510) (lf 3187075) (lf 12685090997))) (node (node (lf 112161729912970) (lf 11953940565911115726914) (lf 132506722107568) (lf 128655075131446)) (node (lf 1482915) (lf 132506252353743) (lf 8389615675) (lf 128657491050586)) (node (lf 91277957943850287122169894) (lf 139103322218715) (lf 3227973) (lf 91277957943850287122169894)) (node (lf 101167352037526) (lf 132506789404841) (lf 1597596) (lf 101167352037526))) (node (node (lf 10403111059) (lf 127007486189767) (lf 1099011914909499570) (lf 138550948364346)) (node (lf 127005875364007) (lf 1744981) (lf 139104597409980) (lf 16242221170)) (node (lf 106114751783085) (lf 1843359) (lf 3309923) (lf 106114751783085)) (node (lf 1116994424628740264) (lf 130307900334283) (lf 1573022) (lf 1116994424628740264)))) (node (node (node (lf 1597579) (lf 103916399599773) (lf 139104127393965) (lf 1597603)) (node (lf 729145) (lf 129206375243915) (lf 8121147507) (lf 1876163)) (node (lf 58827026554891) (lf 118211661586583) (lf 3482023) (lf 58827026554891)) (node (lf 133602945163411) (lf 827491) (lf 3424627) (lf 133602945163411))) (node (node (lf 2885804043) (lf 106115490054320) (lf 62129722499121) (lf 13087653934)) (node (lf 990895282651824268) (lf 1695823) (lf 136905641238745) (lf 119861129461846)) (node (lf 11879686315) (lf 12765696388745191309338) (lf 3359031) (lf 11879686315)) (node (lf 16443154581) (lf 127008828350631) (lf 3359103) (lf 16443154581))) (node (node (lf 5301985295) (lf 1679561) (lf 64329148424243) (lf 13087752250)) (node (lf 1482925) (lf 1080978823360118984) (lf 8255266907) (lf 138553095848026)) (node (lf 97318524510375) (lf 139103322218709) (lf 3440975) (lf 97318524510375)) (node (lf 66524279136309) (lf 136905372803241) (lf 1876124) (lf 66524279136309))) (node (node (lf 14161240211) (lf 8486466157489772093634) (lf 68727597867123) (lf 14631305306)) (node (lf 8486322024707362447522) (lf 16443416787) (lf 1056887) (lf 131956831289446)) (node (lf 132504104607919) (lf 1761487) (lf 3506535) (lf 132504104607919)) (node (lf 33539064422427) (lf 129758144512170) (lf 14362591318) (lf 33539064422427)))) (node (node (node (lf 1543626759) (lf 139101174472885) (lf 7584211051) (lf 1835171)) (node (lf 102814874558603) (lf 1679437) (lf 7986896999) (lf 16107724912)) (node (lf 129204361732267) (lf 66526426882121) (lf 3522823) (lf 129204361732267)) (node (lf 8929043885775664726162) (lf 1876195) (lf 3252619) (lf 8929043885775664726162))) (node (node (lf 13624254603) (lf 12953518256) (lf 111225898279995991730552880) (lf 12886392886)) (node (lf 417827) (lf 12322920480632667160590) (lf 136905574121688) (lf 128657222615126)) (node (lf 12685025453) (lf 121510733439131) (lf 3506487) (lf 12685025453)) (node (lf 93696104730989123407757334) (lf 127558852591782) (lf 3473791) (lf 93696104730989123407757334))) (node (node (lf 113811198697607) (lf 1876173) (lf 111830139851395719213236274) (lf 15033909306)) (node (lf 1368103) (lf 50033618214931) (lf 70926889558125) (lf 16107962480)) (node (lf 96768768688270) (lf 139103322218653) (lf 3424599) (lf 96768768688270)) (node (lf 106115288719541) (lf 9150634525732254580904) (lf 16241623154) (lf 106115288719541))) (node (node (lf 116560313360530) (lf 14564270279) (lf 136905641320629) (lf 15705047146)) (node (lf 7046832169) (lf 14564368533) (lf 1007727) (lf 131957099724906)) (node (lf 1466419) (lf 15101305049) (lf 3391851) (lf 1466419)) (node (lf 103916399583387) (lf 1941613) (lf 1876126) (lf 103916399583387)))) (node (node (node (lf 13355835527) (lf 139100905906333) (lf 7449960551) (lf 15704809578)) (node (lf 8043492070650799079562) (lf 15906480331) (lf 7986798647) (lf 15034073166)) (node (lf 102816082649227) (lf 136903762043093) (lf 3162411) (lf 102816082649227)) (node (lf 12416622771) (lf 1892455) (lf 3449251) (lf 12416622771))) (node (node (lf 11476885643) (lf 1630403) (lf 132506789224625) (lf 119858981978166)) (node (lf 1466531) (lf 1712209) (lf 136904768684216) (lf 138552827412566)) (node (lf 15906349229) (lf 120410684874907) (lf 3473723) (lf 15906349229)) (node (lf 101717107859607) (lf 66528037642281) (lf 1335452) (lf 101717107859607))) (node (node (lf 927837191354310790) (lf 47834058006599) (lf 133605898215603) (lf 128655343566906)) (node (lf 127005338443943) (lf 133605361377491) (lf 114852675792889672121417788) (lf 15436914790)) (node (lf 3288719405) (lf 9298154428528259072156) (lf 3391835) (lf 3288719405)) (node (lf 136901614297257) (lf 109412288176133265261609034) (lf 1335454) (lf 136901614297257))) (node (node (lf 100615985488019) (lf 15638143177) (lf 139104933028053) (lf 16913006716)) (node (lf 12416589993) (lf 12618104419557713788998) (lf 14093889000144529899582) (lf 133057014022256)) (node (lf 92487031319405306755432466) (lf 1859683) (lf 3342701) (lf 92487031319405306755432466)) (node (lf 102816283967642) (lf 132507057873101) (lf 16241639538) (lf 102816283967642))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8a385c1650c61 0x96a386c4190836 0x12441d1470f84f6 0x1c4e2d885688e23) (w 0x15ac38ac59f0a49 0x1b4c1de86da8e2f 0x1c6e2cf859c8e33 0x16762ce859f0b05)) (q (w 0x148238ec3850761 0x16bc27f45218b62 0x16c42cc45158a2a 0x1c862d885ae8e3f) (w 0x15b2391c7130b31 0x1c842cc47258a1e 0x1c7e38f852e8e43 0x1602393c0fd07b1))) (q (q (w 0x1cae2d787298b62 0x56a2d1c5110b45 0x3640a3472d8242 0x148629085808e5f) (w 0x1792398c5b909fd 0xfb2399c5e10242 0x195239ac241048a 0x1ad239bc4cf09a2)) (q (w 0x1af239cc4910926 0x1ce639c86f3093a 0x1cee24984a10c91 0x1cec35e84950c79) (w 0x179408681488e7b 0x64400a473f8bc2 0x6ac2464741817e 0x58c1df84328e87)))) (q (q (q (w 0x15a63948568877f 0x55c3a2c03d07e1 0x1d260cf81928e8f 0x1d2e098813509cd) (w 0xfb23a6c47308c9 0x161c2a8474f87fa 0x154e2b285528aa3 0x143429947518a52)) (q (w 0x1d4e11385e48a1b 0x1d5632a84c50ccd 0x185634286150029 0x182e334860b0029) (w 0x185e30b86890029 0x182632786090029 0x8cc11b81370449 0x16d62da84fe844b))) (q (q (w 0x193e1a9834f04b5 0x13ac3abc13b0469 0x143c29347598436 0x28c00580a08eb7) (w 0x28e30d80148143 0x12aa297c5b10a5d 0x144429b45a38b46 0xe6c1ce84e48a23)) (q (w 0x155e2cf85568c37 0x16642aac5b10aa9 0x10dc28985888ebb 0x19b425086368ebf) (w 0x178c25085ee8ec3 0x18e430380148ec7 0x149c2c385b68c0f 0x144c295452789fe))))) (q (q (q (q (w 0x1d962ae814b0c73 0x153a2d1c5a30ab5 0x4540ab47678aae 0x1dae0b382348ed3) (w 0x39c0e4476d8436 0xd2e1a5825a8edf 0x1b6a2d5c5ad0b55 0x3523b8c6b10926)) (q (w 0x1424296477382ce 0x3520bfc51b02fe 0x139a284c6b30c26 0x35228dc39b073a) (w 0x1802296c6eb0c52 0x1802309c5ef0926 0x17b2314c5e3092a 0x1472359c5fd0836))) (q (q (w 0x12ea285c0c30a16 0x5ac3b9451d88e6 0x8c409781f88dd7 0xe742314773840a) (w 0x1dde10481fa8eeb 0x1de60fd803f03f1 0x8c23bdc12107e1 0x11cc231477d82de)) (q (w 0x1e061c283ee8eff 0x157a2a6c5b10a99 0x1404301455f8b5a 0x1e1623984b68f07) (w 0x1b6a3c3c5010db5 0xf1c1db47898a0a 0x1c942ac478b81be 0x14ce38a85328f1b)))) (q (q (q (w 0x70a38ac1710469 0x70a3c7c0bb017e 0x134c36347918342 0x179239bc7370cbe) (w 0x1baa3c9c5e10452 0x1bae3c780e70f22 0x56a3c7c0e7076d 0x10942f6479181ce)) (q (w 0xb5436247958bf2 0x10842fd47978de2 0x6342f247998bda 0x180c26084c70bfe) (w 0x18b4214866a8f37 0x8fc12283b88c5b 0x1e7e1de83a68f3b 0x10da3d0c5f90bfa))) (q (q (w 0x10641de87a10ad2 0x1aca2b4c5f90bfa 0x523d0c7950786 0x52302c6050c5e) (w 0x17ea308c6810c22 0x15a2317c5ff0702 0x11822b4c6010922 0x11023d1c397073a)) (q (w 0x2ec07847a5881a 0x110c13e83d681e3 0x5ac0ac47a7888a 0x125c35d47a981ba) (w 0x15942dc47ab893a 0x1e263c486d68b73 0x1eb61cc839d0971 0x1ebe13d827f088d)))))) (q (q (q (q (q (w 0xe2a2c2c50f0b09 0x1ec6007804107e2 0x1ece31884230da9 0x1ed6098813f07e1) (w 0x1ede1cd82a50829 0x1b6a2cec59d0959 0x33c0f347b98636 0x148421947bb8192)) (q (w 0x163e2cf858e8f7b 0x162a2bac7290ae9 0xa94209458b8b62 0x33408284470886) (w 0x1efe2cc84ac8e53 0x15d621a857507c5 0x7ea209c39b0825 0x166a3e0c19f034e))) (q (q (w 0x14cc0d9459b8b56 0x14ce299814c8b57 0x1464283c5a70a0d 0x43c3e1c0c30002) (w 0x11bc300410b8216 0x1f162d6858c821f 0x11543e3c58b0b31 0x43e08786028f93)) (q (w 0x12b23e5c46f08ad 0x4aa38fc1b70e3e 0x16b429147cd825e 0x3ba29dc53b0f9f) (w 0x144c2a040ef8176 0x150606c83a88a27 0xe2606083970711 0xfd2287c50f0a69)))) (q (q (q (w 0xfd23e8c03f0082 0xfba3e9c03b007a 0x167421b47d587fa 0xd261a4834a8b3b) (w 0x16321a5c16f0bf9 0x43432b458d8f9e 0x15e62c385788faf 0x161e27581ad09c9)) (q (w 0x1f66098813702ad 0xf8a287c50f0ad9 0x16b42bb456d821a 0x10423edc5310b5b) (w 0x144c0f847dd887a 0x1f861e284408fbf 0x15da290c5210291 0xbe427545778f9e))) (q (q (w 0x16ae06c85aa8f9f 0x1ab23f1c34d0b99 0x82427447e588de 0x137e1fc84de8fcf) (w 0x10d23f4c1d50cf9 0x167c2b547eb87f2 0x167e3de814a8ad7 0x122a3dec32704b5)) (q (w 0x1fb625b84bf0356 0x7fa3f7c31b0955 0x143c0db47f182ee 0x1fce0cf81e48a1f) (w 0x12dc25d810507a9 0x1fde08084be8feb 0xf8a3fcc12302b5 0x1d7c29547fb8af2))))) (q (q (q (q (w 0x71407d80f08a57 0x69c11a475f8392 0x141c2a247fd846e 0x8ca000c2470002) (w 0x31400a45078342 0x15162df8014818b 0x8d411980ff03cd 0x1ffe165825a8b7f)) (q (w 0x200625b839d0fd9 0x8ca401c18d03fd 0x8140fe480583b6 0x8dc09b8232900f) (w 0xe1e1cb83869013 0x12ea405c2f908c1 0x30a406c4b7020a 0x634235417f82fe))) (q (q (w 0x20460c181c4901f 0x1c8627f87210955 0x2409c48f08de 0xeda000c283050e) (w 0x110a141c27d04ea 0xfe41ef428782e6 0x111a40ac4c3082e 0xc943de48178786)) (q (w 0x1ffe16487fe8f7b 0x156a40cc18d08c5 0xd9c2f045118a22 0xeca40ec6311037) (w 0x3e4078481f878e 0x208e10e82329043 0x5cc412c1db046d 0x13fc2dc855a904f)))) (q (q (q (w 0x16ce2d984fe8b73 0x35420a80e3103d 0x207e01283b281c7 0x156a414c439096d) (w 0x1e4181455b8aca 0x20b609287409057 0x13fc0f985130b75 0x144e2a1853883e7)) (q (w 0x14e627f81b50b76 0x6e2417c1cb046d 0xb1421848318a26 0x13fc2d785b10b02) (w 0x71401080f08b5f 0x1cac27f45b18386 0x1c461de87108e57 0x12fa419c1db0385))) (q (q (w 0x20d61e583b301f6 0x20de1e580e10765 0x9c22a3c547048d 0x20e61d883b3004a) (w 0x1c9e1d887270771 0x139241dc3c3096d 0x3f41ea483d88e6 0x210603b80a6907f)) (q (w 0x1232123c549048d 0x1526230846b034a 0xe8a2b0c5650ac1 0x89c31545658776) (w 0xfb402182948c57 0x193c272484387de 0x211e13082b0908b 0x70a424c3c30881))))))) (q (q (q (q (q (q (w 0xe22425c1c50042 0x3041c34389848a 0x66605f8198870f 0xb92076c0bb01d9) (w 0xe7424442e58486 0x122e1ce848a8913 0x9ba1c5c0c10715 0x8fc138426f847e)) (q (w 0x65e05f819684e3 0x4aa093c0bd024d 0x2f4094412b817a 0xa5612082948253) (w 0x121a079c0bb01e5 0x2fc0ca4487873a 0x64e05f8192832b 0x12323a1c39d0e85))) (q (q (w 0xe6c208448d873a 0xf4e1cc83d28823 0xf621eac39907a9 0xe6c20a43d98732) (w 0xf5e1cc83d6882b 0x1f323a4c0bf0e91 0xe5423847cd817a 0xa2611d8288872b)) (q (w 0xf02088c0b50221 0xe4c1fd43c18722 0xe0e05c838287f7 0x1fe2238c39b0fb9) (w 0x14141df47dd80a2 0x1bae11686ea877f 0x1ec239fc7930e7d 0x2d408547b18182)))) (q (q (q (w 0x611d80008217 0x38a2b4c5690bf1 0x145c00c40e3800e 0x30e28c80c28033) (w 0x13fa28bc5bb09fd 0x150c00c44ff8b6e 0x14662d3851e8033 0x91a28fc5970a8d)) (q (w 0x2ec00a42478ac6 0x31e06380148177 0x52060c0c10029 0x2fc00a40bd817a) (w 0x150e3068014817f 0x522a3c6190029 0x187400a45638bbe 0x169e31280148b2f))) (q (q (w 0x522dbc6230029 0x187c00a45bb8c4e 0x1e00380d4802b 0x352006c00d01a9) (w 0x183c06a40118022 0xe3c11e838281ab 0x28e34780a28707 0xe2a1c3c245070d)) (q (w 0x914060438b872e 0x8e611c85428183 0x3522a1c68d0a8d 0xa9423840d58d1e) (w 0x151e2f5856288e3 0x169a2b1c6910b2d 0x1a5c2db45978d32 0x15162e385448b4f))))) (q (q (q (q (w 0x522dbc69b0b75 0x10741df40158d26 0x16ee01f87b0877f 0xe8a071c39b01c5) (w 0x3ac0c945c78f1a 0x2fc13682e48bbf 0xa14423460d80e2 0x1c05f460f883e)) (q (w 0xaa42224619801a 0x187e01f81288c3b 0x7fc0fd81310251 0x10d639584348c47) (w 0x1896255875d0601 0x11aa313c2ed1015 0x104a346c46305de 0x1a3e22084470276))) (q (q (w 0xb9234cc4751075 0x1c302469b80e2 0x13aa302c00d0022 0xfe421a478d8412) (w 0x1a661928698886b 0x20ba312c07d0c49 0x75425447b182ba 0x202e10984e88ff3)) (q (w 0x20be1fa81350829 0x1892423c01d0175 0x97c000462583aa 0x91c2b9484d84c6) (w 0x8dc0ae84368ae7 0x5d2252c1cb094a 0x213e11b8233026e 0x16042cc84a50959)))) (q (q (q (w 0x8d2252c599094e 0x10c2428c171040a 0x100422148538e56 0x2ac030807690ab) (w 0x18cc3024857815e 0xd641ad825a8c0b 0xd6e285857e86b3 0x15fe222827d0885)) (q (w 0xfb2319c3850a91 0x6741ca4859870a 0xb64230419d895a 0x674253485b88f2) (w 0x217623d8462833b 0x217e1ff828d07d9 0xad415880310511 0xee413c83b28063))) (q (q (w 0x218610481fc8513 0xe1442c829d1085 0x219604b81fc90c7 0x219e14a800b05c9) (w 0x187a434c26105fd 0x1052435c1fb025e 0x21b61fa83ed0236 0x21be12783c50d1d)) (q (w 0x8c2438c18d0385 0x94076487383ba 0x21de20484e490eb 0x21d61d988750761) (w 0x96a43cc3ff07d9 0xc7c12d487b879a 0x9dc41c431f8646 0xa8c38743238762)))))) (q (q (q (q (q (w 0xf343f6470f85e6 0xffc220487d84a2 0x2206201825a90ff 0x220e24081d90971) (w 0x2216202821109d5 0x7e40fe806d032d 0x94413e87ec910f 0x16d42c784529113)) (q (w 0x222e0c581c888a7 0x122a446c1ad0915 0x21a2447c3d50196 0x21fa24bc49705aa) (w 0x16e424b487f8ffe 0x125e24c84cb084a 0x7ea2dcc83510e9 0x61c2324891831a))) (q (q (w 0x102c273489388ee 0x118434d8462912b 0x225e10282308d37 0xf5244cc18d0b61) (w 0xffc12d489b8202 0x227e23684b8913b 0x12ea450c135024d 0xf0c07848a38906)) (q (w 0x101427348a5879e 0x21e61458878914f 0x111a454c47508c1 0x6840c948ab81fe) (w 0x22be0d68232915b 0x8d2458c48d0e86 0xf1c14348b3827e 0x164e1238592850f)))) (q (q (q (w 0xc0245ac2550821 0xb5417f48b785aa 0x22ee3a081fa9173 0x22f623782d50c49) (w 0x15ea45fc47b09cd 0x144c0db48c18aa6 0x96c15484409187 0x231e0f184be918b)) (q (w 0x139a464c1ab0465 0x22cc22148cb8276 0xbe444648cd82e2 0x122a446c4bb0466) (w 0x234625c88cf85ea 0x2ea469c3850e4d 0x191a46ac02100d6 0xe141fa48d7899e))) (q (q (w 0x1fae20b87ea91b3 0x96a26fc4c309bd 0x181a1aac35506a2 0x236e3218011001a) (w 0x236a46ec16f02a9 0xd9c2f148db800e 0xbac23048df8c82 0xdec16648e185ea)) (q (w 0x239609081fc91c7 0x4843bd843d02ad 0x239e1c288e08ef7 0xeae1d5843f02b1) (w 0xb92474c16902ad 0x68427448eb85d6 0x5643e6815a91db 0xc9443f87bc8f9b))))) (q (q (q (q (w 0x23be06f83b290ff 0x7e2253c71b094d 0xa7c14a48f1830e 0x672479c3f507de) (w 0x190c46d419d8b26 0x190e10a82328b27 0x236e10c82150b25 0x1c8e2568723074d)) (q (w 0x1860558061015d 0x20ba47ac0fd01e5 0x96a417c859070a 0x11dc23148f784fe) (w 0x37c0aa48f9830e 0x814101859291f7 0x7f403681f891fb 0x2a409e804691ff))) (q (q (w 0x126445b4901814e 0x1fb444787f4916f 0x223e0d281968fdb 0xee41dd80d70e3d) (w 0x6c05f471f8762 0x14ac0a5490380d2 0x1fac08685208a57 0x1fae03480be8a43)) (q (w 0x11ac23081a50325 0x241e01f87cc920b 0x71a484c2df08d5 0x2ec0ad490b81ce) (w 0x4d4221490d817a 0xee407e80ec921f 0x14ec0f840ed8762 0xfd445083ec8a77)))) (q (q (q (w 0x244613f83b69143 0x1fc2489c17b08ad 0x1eb437447f18212 0x30e28c80c2922b) (w 0x51a22bc7c508ad 0x5ec0d945198c72 0x8f41c787c2922f 0xe3e0b88896847b)) (q (w 0x5323e1c04f0295 0x7c1dc453b8a76 0x2043f54919803a 0x136a48dc1c70386) (w 0x364369459b8b36 0x247e1e183b2923b 0x110244ec7af1139 0x23dc25c4921879a))) (q (q (w 0x23de0c9874901a6 0x6841f981f50325 0x100c27284e7053a 0x7d419984e887e7) (w 0x12e43a4833b07ea 0x96c18f827f0d36 0x118403883f30486 0x7d6470847308c6)) (q (w 0x64c273820903c9 0x34c066839b122a 0x118403884a303ea 0x139a0fac47308c6) (w 0xe6430c84050422 0x203425b8749033e 0x90c03881f50976 0x7d6239846308c2)))))))) (q (q (q (q (q (q (q (w 0xa7e1f7829f07e9 0x17b21f9c3070d35 0xd8419444e5809e 0x118447083070d36) (w 0x9bc013492384fe 0x249e1628436924b 0x1902494c22b0bc5 0x2bc04f491d923a)) (q (w 0x24b612783289257 0xd84496833b10d9 0x1d2447081f505be 0x118403889230972) (w 0x238423083f308c6 0x1ebc07f84b887e7 0xe6c30c825b07a2 0xfb41fa88f90236))) (q (q (w 0x1a6c42f833b11ee 0x90c47083f3060e 0xc1e231846100e2 0x24aa1f9c40107dd) (w 0x7f4020829506e6 0xfbc0a0813f07ea 0x96c17882db0c4e 0x67c30c811b053e)) (q (w 0x1c425d8749101a 0x12dc1cc824308c6 0x3b247bc461060e 0x248e14a800304e2) (w 0x24b6230833b0d35 0x7f41b780410529 0x23dc128892d05be 0xa7c1fa83ef027e)))) (q (q (q (w 0x67c30c87490236 0x12dc1cc880d0976 0x11841218071060e 0x24a42f042df88c6) (w 0x1bbc13082b6860f 0x1f7c28b48f78d4e 0x3400385968fbf 0x59c00345978dce)) (q (w 0x1c304492982d6 0x178a304c65b001a 0x8ac31547538ea6 0x2f405d81548c57) (w 0x24b606a800d000e 0x55c0aa8039108d 0x18260088608908f 0xe5c1ce82590d35))) (q (q (w 0xdb40fd8619032e 0x211a497c0d506e2 0x44496493191fe 0x24c649881fc925b) (w 0x17ac2fb892d0226 0x1c00685469267 0x24d62fb80110bee 0x24de27382f90911)) (q (w 0x18bc08787c90951 0x13cc0bb818d0bfe 0x1f2630084fb09f2 0x13e4279859b0951) (w 0x118c2ff459b89f6 0x8042cd846d021e 0x180c1fc87c903f2 0x166e30083bd0bf6))))) (q (q (q (q (w 0x1c00680110c15 0xa94209460b8ce6 0x19c2209c443088e 0x4c40fd467386ce) (w 0xa2413847c983fe 0x24ee1c283b89273 0x24f633a82610cd9 0x19aa49fc3850765)) (q (w 0xdc41b9866d04c2 0x250e0d381f89283 0x251607f80fb02a9 0x84420289371109) (w 0x24de12e83b8910b 0x221a483c90702b5 0xbb417249478422 0x1f3e3e784889293))) (q (q (w 0x1f360ad81170f99 0x45c4a5c40507dd 0x44c3ec81fc929b 0x250e0cf8942929f) (w 0x111a243c7cf090d 0x4c411a47cf8ffe 0x170e10c85c292a3 0xac24a9c3fd0885)) (q (w 0x78c0034955850a 0x8ac320495783c2 0x1f9435449598c62 0x65e0cb81fe8fcb) (w 0xc6c27d84f31179 0x256e23984e6917b 0x25624aec3810c89 0x8ca4acc30706ce)))) (q (q (q (w 0xaa4208495f8406 0x13a427381210823 0x258e0d5894312c3 0x1f040b58069125d) (w 0x8cc11a81fb129e 0x7f2497c9590162 0x81c497823502a2 0x5464ac80930ce6)) (q (w 0x8ca497c12111e5 0xfd24a7c2031286 0xb142ba49658242 0x13f427c84f3050a) (w 0x259e1b385cc8aeb 0x2514496415182a2 0xd7a4b4c2050406 0x1b424b5c24f04a2))) (q (q (w 0x8d42f3496d86ce 0x78c11b496f82a2 0x25bc10385bc92e3 0x25ce1fc85fa92df) (w 0x1046273841109d1 0x25d60aa81210825 0x258e10189630465 0x25de2f983650bd9)) (q (w 0xd8c1724979858a 0xd942f9497b86c2 0x17c42ba897692fb 0x180c1fc8465067a) (w 0x25de1b185f28aeb 0x22f645e897f8bde 0x17c44c0c3610be5 0x15d42ff88bd1307)))))) (q (q (q (q (q (w 0x1f0430086030bc6 0x4240f081ab033e 0x80c11985fb12c6 0x17f40b3816b126a) (w 0x5744ac85e702de 0x5ac49a894f02a2 0x5442f3895902ce 0x15d439981f88aeb)) (q (w 0x5140f58233033e 0x59c0b589350406 0x15d60a885e712b2 0x1cce48c80e902b1) (w 0x5442f3857512dd 0x6c010815882a3 0x15d609a89348043 0x70c010c0210fd5))) (q (q (w 0xd241ae48bd838e 0xbe41ac82a30c9e 0x324067893286bb 0xfca499c13f0276) (w 0x9fc41f496f822e 0x12fa4c2c4b90976 0x122c17a8251107e 0x107421b4987930a)) (q (w 0x56401d812a9313 0x3fc07d80c9128a 0x26361de84329317 0x17c24c7c2090461) (w 0x21ba4c8c5ff0996 0x21be12882490ffe 0xd76273835d09d5 0x16f24c9c3c30885)))) (q (q (q (w 0x17ca10fc35d043e 0x17dc2f5821f0596 0x78c4c7421f8816 0x26560ef84be8597) (w 0x17c24cbc3fd09cd 0xa141974999850a 0x140c1fc88529337 0x23ae18f88ea90a7)) (q (w 0x17b24cec10d07c1 0x1aca4cfc42906de 0x9dc38e49a186de 0x2c45049a384fe) (w 0x269607080df0326 0x16f24d3c8351269 0x80405649a9815a 0x26941d949ab8b7a))) (q (q (w 0x4d44168935078e 0x17ac42c83f5105e 0x4fc4d449a5870a 0x5624d6c4150282) (w 0x1fe24d7c3b30202 0x11b426985150b32 0x1804282838508c2 0x26c41b485f09363)) (q (w 0xf1c13885fd1342 0x37c1d982890776 0x25f41c28935024e 0x15224d0c5e50086) (w 0x218c14a84eb04aa 0x21d413c827106d2 0x26840648131022e 0x63c2f186290ea6))))) (q (q (q (q (w 0x17ac00280710312 0xfac4be83850bee 0x4dc49a49a18086 0xf1c27584451363) (w 0x26d608281c69367 0x11ec0c989b307b2 0xa6c30685490d36 0x17dc431829504aa)) (q (w 0x20e4011802507d6 0x26842a3826b04da 0xe142f5897d0086 0x7cc04889a89367) (w 0x45c2f087930852 0x26d449a81330262 0x64c301879b0a02 0x118423e82fb08f2))) (q (q (w 0xa3412d862705b6 0x8c41c86131366 0x151c136826b004a 0x17dc2f585e51342) (w 0x18044be85ed070a 0x7ce0bb80430212 0x18342a4878d0bcd 0x2604431829504aa)) (q (w 0xe142fb85eb03e6 0x7ce02183eb12fa 0x1e36138800505c9 0x1e6e13682e10a8d) (w 0x218e12d828d0f19 0x9ac42182e30a8d 0x1a343cd8863049e 0xfac02181f308d6)))) (q (q (q (w 0x25f41c285f70bd6 0xb8c149854683e7 0x52a433c8671087 0x7f40c949a18ea2) (w 0xa524d9c00b0082 0x24d407089b31302 0x15240d2840509c6 0xa24433846108d6)) (q (w 0x17dc128826904d6 0x7cc14f83ef12fa 0xda41384981870a 0xfcc1ec49b3800a) (w 0x9b407188390192 0x11f423c89b30a8e 0x25f414982db08c2 0xa7c4c0825b07de))) (q (q (w 0xe142f585f703e6 0x24d41f989ac9367 0xa7c12d862707de 0x26de1c285eb0bee) (w 0x14542d489ab09b5 0x18a42f083070852 0xf1c1d980e101be 0x13144db80c9082a)) (q (w 0x11b423e82fb0a02 0xb6442d84610c06 0xc01b804104e2 0x189c4d985f1052a) (w 0xa7c1fb898104b6 0x17dc2f581f307de 0x18044be85ed070a 0x118423e89a483e7))))))) (q (q (q (q (q (q (w 0x95434682d910b6 0x6bc4d4485b870a 0x21d40c28463035a 0x6be15480cb07b2) (w 0x64c07089b50765 0x6bc246893508c6 0xffc2018549061e 0xd4138885b04b6)) (q (w 0x2c091803f024a 0x25f42fb85eb0006 0x7cc1fa8859026a 0x22042a441af870a) (w 0x17ac136879b10b6 0x7cc42c83850bee 0x1e342018548861f 0x49a42dc38504b6))) (q (q (w 0x38c21d818702b2 0xfd442c8135105e 0xe1434682551232 0xb0c160819c9103) (w 0x15542c285990862 0xb4418d82ff0ab2 0x17f435984610a0a 0x220426a83fd08f2)) (q (w 0xeec1d6885b05ce 0x17bc309883904e2 0x17dc2f581af061e 0xe1422585f50bd2) (w 0x18044be85ed04ba 0x6760f9885907ee 0x118423e847901c5 0x147a0d7c25505b6)))) (q (q (q (w 0xbfc2a58313062e 0x16042a685550062 0x141416882c50862 0x100c2fe86b30a92) (w 0x6bc12d829710be 0x184c41c82710776 0x17a42fb85eb0bde 0x17b412e83db0bea)) (q (w 0x4d41fb860112fa 0xe140f983f510b2 0x6741b4819d0656 0x676272814c8063) (w 0xad416284470bf9 0x13fa0d7c429009e 0x180c2808297898e 0x21d40c2846308f6))) (q (q (w 0x154c0d780f9126a 0x10a40ce85290eb6 0x4942f087930bca 0x18042f6825d0246) (w 0xfd40848859026a 0x25f413c827503e6 0xa2406b82690c26 0xd02160c3850062)) (q (w 0x11ac2a4806d09c2 0x1892161c2e308c2 0x11ac16882e78636 0x37c2f188a10322) (w 0x17f449a850501c2 0x216409a83fd08f6 0x646236838507ea 0xc6c31281c50bc5))))) (q (q (q (q (w 0x1404168807111aa 0x64430185490e86 0x151c161869b08da 0xa242f786130582) (w 0xc4128826904d6 0x17ac30081f310b2 0x269a018c3850bee 0x219c42c83f5026a)) (q (w 0xe14127827704d6 0xc423b847512fa 0x21641e585748323 0x96c4318839053e) (w 0x17dc2f5879b0322 0x11dc23a897d070a 0x20b409341918062 0xf2c1d9802501be))) (q (q (w 0xc41c285eb126a 0x940c7854683e7 0x9c2160c3b310ea 0x71c0c942c392ee) (w 0xb0c0028023061f 0x45c16083ad0962 0xa7c0f980c90236 0x25f42fb85eb04b6)) (q (w 0x11ac018847708ea 0xd0c4d441f3870a 0x50409f85a909b2 0xfbc281851507ee) (w 0x25bc08b85fd0d66 0x25f41c280c90582 0x1d4c25089a7098e 0x1b403185e50bc6)))) (q (q (q (w 0x17bc2a38741031e 0x9dc1e4826904d6 0x11dc0c8846b03e6 0xc41c285eb08da) (w 0x61416f40638c06 0x7ce1c2819188c6 0x218c19d82550529 0xe1423087cd1142)) (q (w 0xb040c682de8583 0x20e41e581f3126a 0x151c1358919004a 0x1184231879b00e2) (w 0xe142fb85eb00c6 0x1e02031c03112fa 0x20dc49a84050e96 0x11cc0fa8463030a))) (q (q (w 0xf2413841f3870a 0x118447584b7061a 0x2c00185f70bd6 0x4741fa8293053e) (w 0xe1401881f300c6 0x6ec25f426b92fa 0x96c13b83c90512 0x47414f826b08ea)) (q (w 0x17ac0c28837126a 0xc40f980630bee 0x24cc49a426b870a 0x9dc1e488350b72) (w 0x20b41f7829f04b6 0x17ac23a84770326 0x2c00183850bee 0x9ac01881f300c6)))))) (q (q (q (q (q (w 0xc41c2826b05be 0x6bc3a8819c84d7 0x1edc2f0879301f2 0x4d40918125126a) (w 0x35c35985ed0212 0x96c1348866835f 0x17dc2f583f5053e 0x7cc031800312fa)) (q (w 0x9ac346846b0062 0x9740d74293870a 0xecc021885912fa 0xa4c08e89350796) (w 0x118c23b81f300c6 0x6be1c2803104d6 0xffc12d87af1069 0xf2c1d980f9035e))) (q (q (w 0x10c08e8859126a 0x118c34684770526 0xc40f9806304d6 0xc61c285f70bd6) (w 0x18e1ff83c504b5 0x18c1ec824f105d 0x1a3423b81af88f6 0x3b449a818508c6)) (q (w 0x10c091811d10b2 0x3f42fb85eb0006 0xc438e83850772 0x1c4074854684d7) (w 0x23e42308463024e 0x3a4093429388ee 0x118c03881870a8e 0x11f40d742c188c2)))) (q (q (q (w 0xfac49a82930582 0x3f42fb85eb026a 0xc438e83850772 0x1ec0bf41af84d6) (w 0x6dc0d9816102c6 0x169431c8513028e 0x75420e81eb0952 0x18a42f08127060e)) (q (w 0x177407580e90bc6 0x180408480d70bea 0x267c293819c82c7 0x17ac1e2825b10f2) (w 0x58c2fe417f8bee 0x17c417284c502fe 0xc1c00281fb067e 0x112c2f080ed024e))) (q (q (w 0x42406b871d0776 0x11b40cd81af10b2 0x18043018501035a 0x152446a81c50c52) (w 0x17ac23d85f708fa 0xa4c16081a50356 0xc41dc826b019e 0xb9c2f74163870a)) (q (w 0x58c074854705c2 0x14040e285e30c52 0x152430182d111aa 0x11f40d281ab08f6) (w 0xa4c160860108da 0xee42fb85eb019e 0x58e1358031070a 0x1425881c501d9))))) (q (q (q (q (w 0xbbc22e82e5091a 0x3f40b18935022e 0xc41dc88d50e3a 0x5fe2f5826b070a) (w 0x1c40cec5df0a8d 0xa344bb817e8527 0x1a3424683c904b6 0x17dc2f5829308c6)) (q (w 0x46c0d7885904d6 0x3f40b1893509aa 0xc438e83850772 0x140c780ec82ff) (w 0x13aa0cec3b9033a 0x1cc42b0832d0686 0xa042fe8505083a 0x178409881af10b2))) (q (q (w 0x184c30082d10f26 0x5fc301847305c2 0xb8c2f884d308c6 0x9ac08b819d08d6) (w 0x58c49a811b0bca 0x1c741c283b901fa 0x87c222428d8062 0x149438d87f8843f)) (q (w 0x178c3148165028e 0x141420e854701d6 0x180410f85fd051a 0x11b40bf860308e6) (w 0x1e4c0ce846308d6 0x4bc08b811b0bc2 0x9ac0d78163126a 0x3f406b83bb0212)))) (q (q (q (w 0xc438e83850772 0xc742ca839482c7 0x12b425481610a16 0x16142cc8433077e) (w 0x7540d985350a5e 0x35c2fa85dd083a 0x5862f185050772 0x17b435984d30b5d)) (q (w 0x151c42182910be2 0x1d4c0b085e101d2 0x6140c386290bca 0x11ec230846302ee) (w 0x17f449a85050336 0x7cc1fe84050c02 0x3f41dd844b09aa 0xfd4018871d0772))) (q (q (w 0xe140b183ef07ee 0x39c499819282c3 0x5942cf417f819e 0x6743c9829109ca) (w 0xee406b871d0776 0xfbc1fb83f50062 0x178420e838502c6 0x73c0e980c28337)) (q (w 0x52c0d9802f0222 0x162431c8513028e 0x18a418381650866 0x66c0f5818d0bc6) (w 0x5dc0bf85e1083a 0xf64128848d08c6 0xf6c2fa85dd0c02 0xee407e80d70776))))))))) (q (q (q (q (q (q (q (q (w 0x140c1fb80310e3a 0x4b406786030bfa 0xfbc0b0829f082a 0xb7a017c38502c6) (w 0x1c741e4825b08ea 0xe140b1829f0062 0x26b2061c5eb0bee 0x30c0c6819d0082)) (q (w 0x1a34230817f05e2 0xf2412d84750c4e 0x17ac20a80cf005e 0xc41dc871d0bee) (w 0x58c1fa829f07de 0x248a017c161070a 0x10405640c392fa 0x30c0748547006e))) (q (q (w 0x118416c82db0b7a 0x11f40c281a10346 0x18c49a86270d1a 0x17ac01783c507e6) (w 0x1c741dc80fd0bee 0xfbc1fa829f0062 0x1a32017c38502c6 0xfcc03189350312)) (q (w 0xee407e85f70bd6 0x58c1f780310e3a 0x234a061c02f070a 0x96a088c25108ea) (w 0x101408885490792 0x1c40c48461126a 0xee407e85f70bd6 0xa7c1f780310e3a)))) (q (q (q (w 0x30c017838502c6 0x24d4202848c805f 0x33c23d84148223 0x1a3412d83c90222) (w 0xa7c061802f08c6 0xee407e816307de 0x17ac1c280310e3a 0x104052402f8bee)) (q (w 0x30e3c386dc8063 0x7ac3a983670c81 0x77425f4111844e 0x8dc0d689b0825b) (w 0x18040ee84bb0466 0xd9c1b185ef0636 0x246a0b0c1110622 0x35400680110176))) (q (q (w 0x6b409b8929126a 0x1eb425d8233046e 0xdc42f9416383ba 0x58c3dc86b102ff) (w 0x586088831102c2 0x5840cdc16b1049 0x19cc2f341618222 0x55a0b0c161033b)) (q (w 0x68e13e83d5087e 0x6be1288255059d 0x8c20e7c7b90d61 0x5520e9c1670436) (w 0x1a40cc403b8076 0x18c20f9c1c70386 0x89e3c9821f86ce 0x58611481eb02c2))))) (q (q (q (q (w 0x9ae10c82151269 0x562146c1230e8d 0xaac023403b8076 0x2a405784eb0066) (w 0x5cc0b889348527 0xb0e16384e48583 0x104c25c82f51139 0x3f40ac42c7897e)) (q (w 0xf3c20942db8202 0x34008801485c7 0x78c0f086e112ae 0xc4425f81ce85df) (w 0xe1c06f892c85eb 0xca425b430d872e 0x94c1ce82590732 0x5cc0b885928627))) (q (q (w 0x93c12a8328862f 0xcee122838a863b 0x20fa19fc13b08e1 0x4430c438b8732) (w 0xefe28184de872b 0x1832238c3970b75 0x94c43e44798486 0x137e24c88b889b3)) (q (w 0x221205cc0b90479 0xe6c031423d819e 0x142e20d892680c7 0x258a28fc4d11339) (w 0x1eb44c24527819e 0xb9e25082e68a5f 0x204a171c0c905c5 0x105c42945498a02)))) (q (q (q (w 0x148621185208a97 0x1c7a252c5050949 0xc02f4575892a 0x14044405d80ba) (w 0x10c14a405f810e 0xe52043c3ed07de 0x108c28f408981aa 0x147e2608548872b)) (q (w 0x14822a4c4c30a95 0x196c30445218a06 0x1a3424684628a97 0x137c23785a28b13) (w 0x167e46d85c08b2b 0x78411982150b81 0xe1440f82708b47 0xe041d245a58e3a))) (q (q (w 0x941d688f48b5f 0x4fc4968604875b 0x76c22384450732 0x8a411b82350ffa) (w 0x4aa2dcc2bf0222 0x16ee0aa803b026a 0x24b22efc1d70461 0x179a304c1db03ae)) (q (w 0x19c42dc860d86ce 0x9841d345b98b72 0x204230cc713074f 0xafc223462580fe) (w 0x1c7e14d82948c53 0x1d0e12b839b010d 0x21cc3d34747872e 0x55c06881350fb2)))))) (q (q (q (q (q (w 0x1d2e0ac80e70f52 0x6660cc800501e1 0x1d4e1cc839b0885 0x8da3c3c7fd0339) (w 0x39c1eb879b83ba 0x4fc0aa84430afe 0x1e1c49681110262 0x1bd21ebc19d0ea6)) (q (w 0x8d2356c6ad04c2 0x444412819d07ae 0x87e114821f033a 0x18bc23682d108cd) (w 0x15ac1d484ab05fe 0x35c0dd871b0aae 0x10042dd854f070e 0xe7c13087a7056a))) (q (q (w 0x58427e84fb09e6 0x76c0e586010b72 0x17dc304874b0092 0x6740f5821f0f26) (w 0xec02d43d78222 0xf5c2fc854f81ce 0x17dc304874b0bda 0x6740f5821f0f26)) (q (w 0xaec1dc43d78222 0x4d40c784450676 0x39c0aa81c9022e 0x16e645987a68577) (w 0xf5c02985470576 0x18243a581db0bde 0x7ac10f87930bee 0x1822029c111033a)))) (q (q (q (w 0x1e4c0ed85f70b72 0x7ac088819d043e 0x1d2c029836f0a9e 0x87c3c985f70c12) (w 0x14e088819d03d6 0x39415dc95102a9 0x1e4c2fb860900a6 0x7ac088819d043e)) (q (w 0x14c0df82ba80a7 0x17dc0ce81110c12 0x8dc10f81eb0f26 0x4440ce879b033a) (w 0x87e13585bc80a7 0x672135c0e70a5d 0x211a15dc1110f36 0xa241ec436f807e))) (q (q (w 0xd842f843d78766 0xacc14289828a9f 0xb1425685990a9a 0x18042fd85ed0776) (w 0x15402b878f0bfa 0xcec0c780bd003e 0xf5c1cb8609022e 0x71c0e481cb03b6)) (q (w 0x58427e84fb09e6 0x1e740ce82bb00a6 0x12401d81550222 0x8d40ce405782b2) (w 0x24d42a6c131095b 0x70c03f81db03ae 0x15c00d87eb017a 0x1e740ac81550076))))) (q (q (q (q (w 0x70a02bc19d0222 0x45c30481c71206 0x5641228397070e 0x2222dcc03b02aa) (w 0xac11781070262 0x1fac051824907a6 0x70c00d8069030a 0xec0aa8159038e)) (q (w 0x24d402a80a28037 0x15340eb81db0c12 0x11aa015c19d0222 0xac0c781c900d6) (w 0x56415d80530036 0x15c2dc803b02aa 0x55200dc111033a 0x25b449a402b8a9a))) (q (q (w 0x75c015860900af 0xae0ce811103b6 0x70c0f981a1045d 0x4440f5801b0056) (w 0x87c11a401b833a 0x44400d80dd033a 0x28e31280108057 0x1ac434f86190949)) (q (w 0x1b5c38c86d30db6 0x58427e84fb06ce 0x35c0ce82bb00a6 0x39c015837306e2) (w 0x1aaa083c1110036 0x1c8a10fc701058a 0x8be27e84fb09e6 0x1a7a1e9c3670dad)))) (q (q (q (w 0xd9c35844a586ce 0x8bc25282610a9b 0x35c0b083d3077a 0xdcc10f83710396) (w 0xac083801b046e 0x14e02982bb033a 0xac02983670da5 0x6e088801b01ce)) (q (w 0xae27e84fb0f3d 0x6c0f583670f25 0x6e114801b0c62 0xfbc1f68043024d) (w 0x41e11684e680a7 0x87e11481eb044d 0x89e06580cf02e9 0x8a648d80e50175))) (q (q (w 0xd9c117c3730d3d 0x6b425c42bb858a 0x16e6162869e894b 0x17dc2ddc6eb0465) (w 0x5ac0b3893503ae 0xaee15d89788c33 0x35c0d2852f0ad1 0x57427981c7038a)) (q (w 0x75c48582bb0856 0x6c0b58167126a 0x15a6088821f0bce 0xeec1de84b90c01) (w 0x1c660c2833a8c5f 0x44400d8619043d 0x22bc31746198bce 0x24d40eb86190bf2))))))) (q (q (q (q (q (q (w 0x6c10f816b02ce 0x15a230cc5e70222 0x6140e145699056 0x1c8e10b82328c5f) (w 0xd8c2f782610ad1 0x17b42f9816109f6 0x10dc2c0855512fa 0xaec00d815d0c32)) (q (w 0x17e22b4c4f309fa 0x75c2fb85690b76 0x87c0b58167126a 0x15a62f381110036) (w 0x1052253c4a70b05 0x24322c1c3ef053e 0x354494800d0022 0x10da30cc16702d6))) (q (q (w 0x13f427d84f3094e 0xaec00d815d02c2 0x340088562894f 0x1d2e0b581671252) (w 0x13f427d84f30b39 0xaec00d815d02c2 0x19d40eb874a8b3b 0x442db474b8dbe)) (q (w 0x1e3e3748007001a 0x3fc0b381d703ba 0x1ea633985688f4f 0x1ea23dbc9390771) (w 0x87c00d81110f4e 0x8a400485b68f4f 0x15122dbc6e90146 0x8a400480d50c86)))) (q (q (q (w 0x4442db87ad0146 0x5ac0b387a70ad2 0x28e00d821f0f52 0x1ac22dbc8af0971) (w 0x1b643dcc6c1116e 0x16dc2dd83d48fd7 0x28c0b387ad001a 0x1ea43d3801b02d6)) (q (w 0x16ee088821f0856 0x58c119827f0949 0x4443d6800d0b76 0x1ea40b581670f4e) (w 0x58e051801b043e 0x343d386430bb1 0x28c0b381630dd2 0x6c10f87a902d6))) (q (q (w 0x75c28381c48147 0x1b4400641638222 0x6c0b5816702c6 0x58e2b4821f06ce) (w 0x7241d983970111 0xeec1de874b01ce 0x28c08881cb0b3a 0x6c10f816b02ce)) (q (w 0x7144b680888b77 0x59c2b481110b76 0x16ee00d821f02d6 0x190c0e380e50a89) (w 0x58c2dd81d70c4a 0x58e10f85690222 0x160438989410055 0x19d406b83bd086e))))) (q (q (q (q (w 0x13f4279890b038e 0x87c00d815d0222 0x28c0b185690576 0x72407386748057) (w 0x7a42ce819f077a 0x58c01581cb01fe 0x128c10f801b0222 0xdcc354402b8146)) (q (w 0xe941bf844d08ce 0x35c2b484fd04c2 0xb4438981110382 0x16042aa83030602) (w 0x584015807909f6 0x58e05184a708da 0x18640f4c6430ba1 0x1ea40b1844d8dbe))) (q (q (w 0x87c00d80e702a6 0x58e0158111037e 0x58c226c3bd0899 0x39c0a987a90146) (w 0xac0df821f0036 0x113421b41638222 0x57427e84f302c6 0x54c3d480a30576)) (q (w 0x6fc10f801b01ce 0x17220b1c02b0222 0x6fc0b185090c86 0x15a4088802b0106) (w 0x87c3d4816b02ce 0x141c3d441638036 0x28c2ce81cb0386 0x1a820dfc1630222)))) (q (q (q (w 0x1b7c181826106e6 0x13ec0df80890a12 0xac041807902c2 0x1ea40b581670ad2) (w 0x10dc2c08555043e 0x13f415d801b02ba 0x16740e581c309e6 0x5860b181110146)) (q (w 0xe5c3ee87190019 0x5843ce83d70452 0xac03f84a30856 0x1ea40b581670ad2) (w 0x72c0e1801b043e 0x58c08880a30b3a 0x1b7c283800c82c3 0x70c3d4816b02ce))) (q (q (w 0x158c0b1801b0e96 0x87c015807f0102 0x5841de81110ad2 0x18bc19d41618146) (w 0x30400687dd03ae 0x58c0b083d7072e 0x2043d4816702d6 0x28c251802b00fe)) (q (w 0x6c088842b0ad2 0xa141f2402b843e 0x19cc0b783d28147 0x446015801b043e) (w 0x179a0b0c1d70465 0x87c01581110696 0x2144304401b8036 0x5bc3a98151046e)))))) (q (q (q (q (q (w 0x7ea015c01b0bca 0x187c0fd411180ce 0x586101816082c7 0x6fe01583070f26) (w 0xfa4221421f8582 0x21440ed89348453 0xac1838793046e 0x2252015c21f037e)) (q (w 0x3020dfc40b090e 0xe5c003800d0022 0xaee0c08088843f 0x225a160c0110175) (w 0x11bc37f430782ce 0x5ac118434b8e06 0x27a226c1e307a7 0x27e47f81fd0082))) (q (q (w 0x914120824b10d9 0x141e0c681f8894f 0x8ca2aac2050465 0x76c2f3456983ba) (w 0x16ee24384e68b3b 0xf5c2fc859b0eae 0xac2fe81cb0676 0x7e40dd850703ba)) (q (w 0x17940eb8935040a 0x594219459b8036 0x43c25485a10b0a 0xe241f783f7080a) (w 0x13ec279839f077a 0x10ce2ff860109fa 0x1782254c31b12fd 0xfbc2fc89330866)))) (q (q (q (w 0x162c22a837f07ae 0x43c25484ab0b32 0x5dc0dd859b047a 0x13ec27c84f303f2) (w 0x180401585fd0396 0x81428385ff03ba 0x6c2f281d7126a 0xac09782348057)) (q (w 0x17940eb8935040a 0xc6c45b402b8036 0x167401585e68867 0x12a619b82e48057) (w 0x10442dd88b50911 0x179401581508957 0x9ec25f402b8036 0x60424544fb84fa))) (q (q (w 0xe43ec44fd831a 0x179a01cc1f903fe 0x16f400d85e5040e 0x16763e9872c8b37) (w 0x12ae255813b0b75 0x179c2cd802b0465 0x160c09d83ee8057 0x168607381c28b37)) (q (w 0x7140e380e10575 0x1786468812c8b93 0x17b2304c16b11f5 0xbc2fd462584c2) (w 0x12fa354c5ff0c5f 0xf2c374c4b9119e 0x48430446ff83c6 0x1c4e0f184b88c13))))) (q (q (q (q (w 0x87a38cc17b0369 0x1c4e25c871303c2 0x1d2e0ec81df043d 0x523abc20d03f5) (w 0x1b84008800d000e 0x4400380bc8f27 0x1ea610f85888f4f 0x4400680070c21)) (q (w 0x36431d46118d42 0xf0c43a46a18d46 0x11542c681468fbb 0x11541dd889e8b1b) (w 0x364392858f074a 0x158c29f853d0702 0x108c08687dd03e2 0x6c4266801b028a))) (q (q (w 0x18123fcc17b0936 0x1f543c987f911ba 0x2f4104854b0402 0x87c044877f0b2e) (w 0x4400680070176 0x86c06a84a3122a 0x164a3fcc233042e 0x1c05d87f90386)) (q (w 0x245400680890022 0x85c10d80d50946 0x11cc25c47f98466 0x1a7c14286c09023) (w 0x207e0b989709027 0xf3442247f98ff2 0x35422183990962 0x78c0f0821b045a)))) (q (q (q (w 0x12c427348258ff2 0x13ac1bc84409057 0x20963fc88251056 0x11fc27087ff06f9) (w 0xe6c20487bd096e 0x78c412840b01aa 0xdf223fc7f903c2 0x11fc1e684390c9e)) (q (w 0x102c20480d50f7a 0x78c0f088250736 0x1f6c0d9447f8ff2 0x185a270c0d9072a) (w 0x34008800708fe 0x7840f1840b0736 0xe04270447f8ff2 0x13860bd822b0936))) (q (q (w 0x15ca3edc20903f1 0x3dc1e0829905d2 0xf9422c845504e6 0x13840a383a50752) (w 0x109c2648381021a 0x14d42bc87250eb6 0x5ec0d985310f8a 0x3de115849f01b2)) (q (w 0x6ce07b87d505dd 0x1dfc2cb87db0a96 0x2f42a182390ac6 0x72c251842b017e) (w 0x35410f81dd0b26 0x8e63fc81e103c6 0x49c3bf81b30b2d 0x128c21581eb0e92)))))))) (q (q (q (q (q (q (q (w 0x87c0ee85930396 0x5143fc81e103c6 0x9ce10484e68367 0x1a2c36f81b30cb6) (w 0x8e4003839d071a 0x11fc3fc81e303c2 0xbbc08389528367 0x1d243bf859701ee)) (q (w 0x1a2c36f82730a96 0x341ce838d0732 0x72c251842b0366 0x87c0ee859308fe) (w 0x41e3fc81e103c6 0x441cc822d0885 0x7840f1847f020e 0x441ce84e70ff2))) (q (q (w 0x78c0f0847f020e 0x7740a287dd0ff2 0x1fe40f081e3043e 0x6ce3a9892c820f) (w 0x784083860502de 0x1c52083c7f903c6 0x41e083822d8436 0x8e631a810d0c8d)) (q (w 0x3400880070c2d 0x44003854484e7 0xcc02342e9801a 0x245a177c0af0152) (w 0x10844aa438d8036 0x9ce36882728783 0x3400880070ac5 0x442cb442b8dbe)))) (q (q (q (w 0x5243a882b288ff 0x146628c851689c3 0xa5e00d8503052d 0x1052298c11b1295) (w 0x7740e145438556 0x158e1b985f28a8b 0x244a2b9c36d0be5 0xe6425b459785aa)) (q (w 0xa143764605873a 0x1a2e15a82b304c2 0x1d4621484230d49 0x17b23fcc00b0325) (w 0x6ec0aa482586ce 0x109415a482b83f2 0xb1421a482d84c2 0xb6c1eb483f8a06))) (q (q (w 0x47c01c42db8766 0x130c20b84348073 0x210e48c87b6886b 0x1112422c3c30971) (w 0x1a34172406380c6 0x78425d484788d6 0x15342f7485388ee 0x216e1e687ce8a9b)) (q (w 0x262a42fc47309d1 0x17ba431c10512a6 0x784119486786ce 0xe561bf839490db) (w 0x1f7a43cc1d5036d 0x1f7e00d8423021a 0x7d243ec40904b5 0x72c4114881870a))))) (q (q (q (q (w 0x22560388192910b 0x5d244ec3fd0889 0x8cc11a80ff0f76 0x22be1c287b6913f) (w 0x22ce097813b07e1 0x1114223840d10f5 0x70c01d802090f7 0x261a010c0e71216)) (q (w 0x139a45ac52f034a 0x5b443148b9834e 0x22e60d588b890c7 0x1aea45ec03b1179) (w 0x9fc44d46bb891e 0x12ea44dc51d1022 0x220c24083d504fe 0xe140c2885c9107))) (q (q (w 0xd6e1ad83fa91a3 0x70a1fdc2fb0911 0x15b246ac1a1034e 0x15b621484d3050a) (w 0x16c2163c2c70885 0x236e0ee83c302de 0x237626184c50d8d 0x1c12475c4c10d95)) (q (w 0x2192382c4930932 0x2ec0e44865823e 0x3540088007001a 0x101c1f848f58576) (w 0x23ae26288ea880f 0x1e522a0c2610a81 0xb7a017c799005e 0x264a22ec45d08be)))) (q (q (q (w 0x101a47cc13f026e 0x10a434f44078236 0x108420b86a69207 0x1b3c26587069217) (w 0x109c351470791d6 0xf2c1db48eb8852 0x244e28186d6921b 0x245e250849d0c89)) (q (w 0x12e4179827f0651 0x343d349238976 0x11cc34d47a781aa 0x132c26786f8924f) (w 0x24a639589888df3 0x1b52499c0f910e9 0x58c0fc4939899e 0x11fe373847e82c7))) (q (q (w 0x1b9e214841d0d4d 0x1c00680bb0385 0x3644d0882c9283 0x254626386ce9297) (w 0x12fa4a9c0e103e5 0x8fc1d849558786 0x13243654957848a 0x7f2363c6f90d8e)) (q (w 0xaec3ab46f98232 0x83c37c4757801a 0x258e0d280888df3 0x25424a0c0891281) (w 0x14cc0dc495189a6 0x13f627e84ba8a67 0x17fa4b6c29507e1 0x1aec35e44c98992)))))) (q (q (q (q (q (w 0x3641d346bb8e0a 0x1b3c26786fc874f 0x12842a046bd91ba 0x83c10589348a83) (w 0x1ad424f863c8e0b 0x1264378463d922e 0x169a35ac7ab0d6a 0x169e00680070022)) (q (w 0x1bc6221813f0825 0x1eae1f7813100a5 0x237606b8079036d 0x118c48bc0710e91) (w 0x2254231497988c2 0x11dc25c489588c2 0x260612788d292ff 0x16ba4c1c12f0f4d))) (q (q (w 0x86c0df45af81b2 0x2240088846837f 0x33c10b8410930b 0x26260b285fc930f) (w 0x26124c5c089108d 0x118a4cec36d06e2 0x26860d0899f835a 0x199a4d2c4c70cbd)) (q (w 0x26724d3c4d10986 0x2243d4499d843e 0x17ec26186028f53 0x16e402785209353) (w 0x444a045218d3e 0x43429d494181aa 0x26ae26685fe8a77 0x17c23aac9510ea9)))) (q (q (q (w 0x1e9a4a8c5e509a6 0x1d0e10f88f30e86 0x198e26584d30cc5 0x198c32a84cd0d95) (w 0x18fc2698634899b 0x4410f898a8c6b 0x3400386148cc7 0x20440f946158022)) (q (w 0xa1a365c0e10796 0x1b942d3498b87fa 0x132626485fa8b4f 0x18524cdc4cf1335) (w 0x1e9c3ed46158d86 0x26c628d82bb135b 0x17824d9c62f0bf1 0x32c07c810110e2))) (q (q (w 0x26de4b889b583b6 0x2224dcc8d503e5 0x269c4d249bb922a 0x26f6044877e934b) (w 0x147447083d10651 0x33c0df43d19022 0x26fe1fe8052837f 0x26964d389a50df9)) (q (w 0x1bf6333810d0df9 0xfd24a9c0cb12a5 0x1c16049a7824a 0x1efa160c00d01aa) (w 0x232c20847bf8a2a 0x229e10d88a69197 0x121e10d8405090e 0x3240b983c70825))))) (q (q (q (q (w 0x5d609d81749383 0x21ca4e1c2190465 0x24a24e2c227035a 0x7ca1dec491077a) (w 0xeca0ccc5b10332 0xba24e3c0e10202 0x86438a42e98b9e 0x20961b288248b9f)) (q (w 0x1be22a1c1410a85 0x6c0f846f9812e 0x21be129886e83e3 0x6fa1c6c49b0719) (w 0x33c24341bf820e 0x4460348110890f 0x1bfa3f7c4930fdd 0x126c38c46ff8196))) (q (q (w 0x1c661e788da8937 0x150246dc5051319 0x94c4444541884a 0x165e26585969113) (w 0x216a3efc4d10fbd 0x10941d3485b84a2 0x1b2e0ef86ca874f 0x16521adc39306b5)) (q (w 0x10a427044938926 0x1656068887a89c3 0x14ea299c22b0a65 0x7742f0453b8846) (w 0x20fe210883e8bc3 0x252a43dc7ad1169 0x6c29048b5884a 0xb1e3a982c68a43)))) (q (q (q (w 0x1c424a5c38508c1 0x6c24d47118832 0x236e20c88da8937 0x165a13dc27b1111) (w 0x92442d45978942 0xe9e24e83a68493 0x124a365c0cb0d95 0x140c21a44938a02)) (q (w 0x14ee268853a886b 0x22d241fc4c3107d 0x4d43d3485b8456 0x22d604489ac9113) (w 0x1c8a4c6c12f0251 0xfe436a472383ae 0x189631285f8935b 0x17324e4c24308c1))) (q (q (w 0x80c3c749cb8c86 0x2ec2a249cd840a 0x26ec003800d0022 0x128c10189b501aa) (w 0x26d609b81dd0f5a 0x178606581010bc1 0x20b24e7c2610d89 0x8542e649d1858a)) (q (w 0x170c2a549d384e6 0x160e09f85828b87 0x1eda4eac5cf0b99 0x1c00680110176) (w 0x26c24ebc21f01aa 0x8242838235025e 0x39c1eb49b18e46 0x1bbc21286a693b3))))))) (q (q (q (q (q (q (w 0x129c49846a78e1a 0x6c32b44a78242 0x39c3ce80208e1b 0x1b4c212869e8043) (w 0x276e0eb82728f3b 0x6ca4eec1db04e5 0x209c40e816f0ffa 0x1dae10c876a93bf)) (q (w 0x254a4f0c70b0dad 0x148436a495383b6 0x75c32145218cae 0x279621086a293c7) (w 0x279e32e84d30d89 0x17922efc2170bbd 0x134436a49ab9356 0x76c4d849e98cae))) (q (q (w 0x82411a82330956 0x81c2e644ab8e46 0x70c0a781f89363 0x27b608987a693d7) (w 0x1d5a4f5c2bb13d5 0x19ba4f7c1fd0422 0x4643ab49f1899e 0x134c337475793de)) (q (w 0x3740aa464b8c96 0x4c44df49ef82da 0x69447649bf8faa 0x24f649e866a91db) (w 0x1a924f2c9e50dd9 0x27964f2841f084a 0x27ce036806f08d5 0x17b215cc2b90529)))) (q (q (q (w 0x27b24fac5fb1336 0x56e0ac815b01fe 0x1da630c87690019 0x27b61cc839b0881) (w 0x1e9a4fbc07d0bdd 0x27c1fa49f982e2 0xecc07c82e2813f 0x12fa3eec7dd0786)) (q (w 0x20d41e1848303ca 0xbe423349fb9076 0x4c482446785da 0x18da4fec2450486) (w 0x140438147e98fd2 0x106c37b49ff8a0a 0x140c38046f79216 0x17dc3ff4a018a02))) (q (q (w 0x28160f082729407 0x16f2503c21510d9 0x7bc1df4a0986aa 0x15842d483e31336) (w 0xa5c39885150af2 0x7be1fc85030036 0x18721dfc4771075 0xdc44bb42a38546)) (q (w 0x173c503827287f3 0xa140f7461d903e 0x242c37b86a483df 0x1bde30287f48d4b) (w 0x25c23fac9730bf9 0x1c223fbc1e30fee 0x26b436b470993fe 0x25ce0b589709217))))) (q (q (q (q (w 0x20524bbc19f0465 0xe6443a4815850a 0x1b524cdc397019a 0x15fa4d6c69f0842) (w 0x9d438e457f87fa 0x5cc0b8827293ff 0x180428285fc9417 0x283e0b88448941b)) (q (w 0x28462ea85050bb1 0x8d2388c7110bf1 0x102c5074a1382de 0x28561e58712941f) (w 0x28043844a17870e 0x22ee43288ba8e13 0x2432311c7410c45 0x2f40fc490d81be))) (q (q (w 0x219445d8741012a 0x17ec40a85fc9177 0x242c36e4a198c06 0x286e37c800c9217) (w 0x18fa489c9130db9 0x26642fd48d791ae 0x27e60b989f89333 0x26f250ec0ff1135)) (q (w 0x1f9435549bd843e 0x1aac21086fa8fcb 0xaec4a181c4943f 0x25140e342bb91ea) (w 0x11fa15dc2bb01ba 0x175c40f85cf140e 0xf3c463447f8cf6 0x228e0f088a28baf)))) (q (q (q (w 0x96c463c2451391 0x186c41e84730812 0x1d2c07f87f291eb 0xf0c42284470e26) (w 0x1fce20683ff070e 0x1f4418c8310ae1 0x18dc33a83a301b2 0x13c4277893d0cda)) (q (w 0x2b42e249c989e6 0x1dc1b380311443 0x206c4e48899031e 0x4dc09c88b302d2) (w 0xdfc0bb8321043e 0x156c1814031870e 0xe8c03e856f1133 0x13bc49e86370cea))) (q (q (w 0xc40c2854d09e2 0xc61bf83210622 0xa3c156803507e1 0x17402f80270182) (w 0x6140c480ef06ce 0x5bc0b8802d0112 0xd841b2826f0062 0xe1c1dd83cf096a)) (q (w 0x1fcc22288490882 0x119423087ff0f7a 0x231c19383210f46 0xc64fb85e2805b) (w 0xa0415b82610bf1 0x52c08486a107e2 0x156431c85510292 0x13c427783010aba)))))) (q (q (q (q (q (w 0xc42f784e509e6 0x5bc1b387191036 0xd60ae83210622 0x24f433a85c705fd) (w 0xeec22280350cda 0xe1c43f836507fe 0xc8418884f109de 0xe5c3de87ff06fe)) (q (w 0xa141b0866e806b 0xc042ac857907be 0x19dc335863700fa 0xd9427884ef09da) (w 0x1034389874b0cda 0xf0c422838507ee 0x1ffc3de80351092 0xc441bf839708be))) (q (q (w 0xb416888c70642 0xb41b0869a805b 0x5c411b402d8642 0x3060c289ba806b) (w 0x1ffa077c16f1039 0x1832147c245072e 0xd8442342ad82e6 0xab40088089043e)) (q (w 0x104c23b839d0642 0xc9c47a802d095e 0x255c3ff87bd0f4a 0xbfe01684af073a) (w 0x1f406c87650605 0xe8e27984f109de 0x206c2a2804f0c0e 0x18440b780bb04c2)))) (q (q (q (w 0x10ac008800d0112 0xab43058509000e 0x1104206836502ba 0xc443ff87bd0f9e) (w 0xdec34742ad8642 0x23d417f82ad0496 0x12bc23b839d064e 0xdec22342ad805a)) (q (w 0x90433483f513f2 0x12bc156887f048a 0xb6016839d08ee 0x3c20084770e85) (w 0xa3c3ff80870d36 0xdf41b183610592 0xab62eb83650c0a 0x261217fc1710b29))) (q (q (w 0x87a193c69b08ee 0xbfc1938387077e 0xbfe3ff836306c2 0x5c446684b1046d) (w 0x175c463847701aa 0xab42eb860505fe 0x19a43ff40d5805a 0x35606a802d0c0a)) (q (w 0x12fc23b80ff0cc5 0x24841e6813b096e 0xdf2124c6050492 0x16f2016c02d01aa) (w 0xd9c33180d58b9e 0x2034451825906c2 0xb4192847506c6 0x922016c47f0c1a))))) (q (q (q (q (w 0xe5c147864f0f7a 0xd3c1a983470d36 0x193a124c473118e 0xc8430284b7079a) (w 0x92623988c70492 0x16f2156c8c30ab9 0xfe433142ff86ce 0xb41a882fe864f)) (q (w 0xd442e7835e86a3 0x181419381710546 0x92430688530bae 0xddc1b0847f005a) (w 0x13c1d1402d805a 0x7600e80f28493 0x21a079c2610491 0x24b2124c2c90872))) (q (q (w 0x1ada151c1e303c2 0x14b2193c2850d16 0x7841a8c5a70a06 0x48404f435383c6) (w 0xd7e0d581e4813f 0x17fa1d1c2091369 0x2c04243cd86ce 0x4ec40b43df8006)) (q (w 0x10044c943ff9092 0xf361e686d8881b 0xae21b7c00b06dd 0x19c0ff42b98536) (w 0x6ec01c40678316 0x11bc3ae87ee8073 0x39c1dc41ff8866 0x110623787ee8867)))) (q (q (q (w 0xd9c4978865013d 0x92204fc36506c2 0x264c22184450712 0x1b4a124c36506c2) (w 0x11be12e8261076e 0x9740da85110605 0x11fe0d384e8836b 0xa52284c4810976)) (q (w 0x243c474429d853a 0x250c443455982d2 0x1f415683008abb 0x5ec2c642ad81b2) (w 0x13c427784ed01b2 0x2c480456f89e6 0x8860c9806d0442 0x65a2c6c3c312ad))) (w 0x20e20cbc00b0086 0x171e1e1859592ae 0x2ebc3470be5 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2028466290842674116885172300431366),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(12,130868802688602808906743815),(13,516155),(14,1035927981128999055),(16,1040432681274704047),(21,1294399),(22,1121528813466951794),(23,133604488495215),(24,117659959279639),(26,132504104665261),(28,56524108186546137139044491),(29,96768768655499),(41,8707921672960638042284),(43,125906162385064),(46,113261375897743),(47,117659959279767),(48,990895282651816076),(49,596758131924678838390158278832),(51,842273747041968275),(67,8707921672962785788108),(68,1026919683100868776),(79,8670987651866951114927),(80,981886983952629915),(81,896305464738879200475201789994),(92,29922832695026112912244742),(93,873790146729820294),(94,873792345753075846),(95,873796743799586950),(96,73449032767664997121982584),(97,138555109933185),(98,873791246241448070),(99,873797843311214726),(106,132504104575134),(113,623993417178057513059625566343),(118,8523413684433464967302),(119,132504104607790),(120,1035923583082487942),(121,319419663222502001200085729327),(123,163354646046384696539016463816118745096239),(131,139104932995265),(133,2170465435547780508135207559380998),(135,1135043456143368307),(136,103366643605651),(147,837765199746654346),(148,1053937981860438154),(149,1053944578930204810),(150,1121523865061171383),(168,12550848575),(173,68915671633582329186009230),(176,106115422937269),(177,8633923006042299809964),(186,1080994214576505000),(191,1835223),(200,9187577560622870315189),(201,837769598330101906),(202,1089973376620331187),(203,73147502307052189104947339),(204,599232499111769452597506064552),(205,106115154436265),(206,192),(209,70428415436174596618125454),(215,131955691233486),(217,8892141388229699272872),(218,4036491691575531808355013418696726),(223,1139543762806513837),(231,136354475982937),(233,1139516820946280621),(244,1035934029516808294),(247,20771662180298961502433196991788474427),(248,11585104750433446281258),(249,8929061902373466046630),(250,9335174031210683580598),(255,316950433453550337364362461206),(271,124806650757288),(272,36557907971070435139192545706935419028),(274,9298028310144627409052),(275,131953543487662),(276,8892389116999019921579),(278,139104395731117),(279,15033688142),(284,8633913996085943459883),(286,9335169527061300076717),(291,14942313105852063088706),(292,75264561580639609889235120),(309,75264635363083714307678375),(311,1035945575865450695),(312,963883583378350214),(313,123157383315624),(317,1135044011537080521),(321,127007620407462),(323,1085497268072095913),(324,127008761258150),(326,1062978716488294539),(327,1085492319867273425),(329,9335043396580691648660),(330,981897982156300426),(331,15643401989337891323963),(334,995415378242396298),(335,129207784546474),(337,75264044855604722401665196),(342,2393579375478568032682330240245807),(348,981899631356141706),(349,68915671624572380950904982),(352,1026919682631073959),(353,8892344068353730928655),(355,623997044324478254521815269548),(357,9335174003719671251113),(365,74962256293718159898493070),(367,9187577560622870315190),(369,9298280541963685331113),(370,981902380739747986),(371,4722911482202070597687),(372,98967590600860),(375,8117486230121823314068),(378,1044958273215070297),(383,1843356),(387,869297544769167533),(390,70730536080009972552138919),(391,56221839824645732097507474),(393,136904567423190),(395,8892199938323725557814),(398,123159866687693),(399,9187505488733838868674),(401,70126220951343373106135234),(403,55500015477384591845931025305908633614),(413,16242262243),(415,130307833077937),(420,9335079443522806939842),(421,9298249016208954138736),(424,9298239976027773534337),(425,76171514195240371220742273),(426,8412728729037172129949),(428,9335079443521531822237),(429,307042983687456028022492430370),(430,76473265980763713637466300),(431,1103487474238668968),(439,873795096478441611),(449,194621209362531),(451,15705358563),(452,16242229475),(453,1080992019110232231),(454,11437499272096421175334),(455,1085473625619234989),(458,13356465085861937504303),(465,9187347847351838892209),(467,108202698242195238399959087),(469,72846377854976078946623630),(470,128106460790951),(478,21270122686145945190466385291262689327),(479,9187573055923462799541),(480,12322906976431257542726),(486,1982578),(488,626472924476808986263375249577),(489,869298094524981417),(490,1080992019110232232),(491,9150666051479267508390),(492,1117024664621220008),(495,117658348609675),(505,1085496717980573866),(508,215),(509,1117027414004105365),(511,1121528813870252205),(515,1058458625931436205),(518,9187564045425672847533),(520,9335151511563211866284),(521,9298244509318241452204),(522,1135039063399170220),(533,1035926881885814886),(537,1040455772025577647),(538,37783285803524144297918512),(544,113643749973274493660618808),(550,1121502422705234089),(553,2596450522304591288283421685203006),(555,126035018231867612016033842),(558,9187573052623585460403),(563,1094498969097773234),(567,8560298147783067164743),(568,1090000867430719627),(572,69823509818040105039192202),(575,1139544860908789941),(579,9335169527061300125869),(580,1117027414004367540),(581,1135041812513849524),(582,1135043461982617780),(585,309521584070549424160954171448),(587,316947410474810426097557692478),(589,11437499272096421175318),(594,1121523863249158325),(595,76171182131326297667141807),(596,8154424767462272884882),(597,76473708756678421620678839),(598,1540272),(612,133056611729531),(614,133055538217083),(620,9298280542513911234761),(623,12618090910408166268998),(624,198094285300995605387404460046),(626,113260301246479),(637,136903225057464),(638,623997043402050974995499638963),(639,15643415502336132235326),(643,1094478076094898346),(644,1139547609688113333),(645,13577380161131920351280),(646,3449143),(647,108505446021268330797907990),(648,2810167),(649,3547447),(650,15237587132714522099774),(651,15938563407515485061182),(652,2596450522304369688629668636606502),(653,16980418748),(654,1139547611231617208),(655,37783396492997435614281784),(656,579423645832352684512660291631),(659,9335133471323024957615),(661,21269940117222110271070761202089246734),(662,1135006073687965820),(663,9187577558973266985127),(664,1139539913509134509),(665,2393596696664114799487050347364366),(668,2596450522304369688634067220054038),(669,264937908971150434294726705166),(672,108202661326189092844003375),(673,138554573168781),(674,1121502422369714342),(675,86871217619078),(676,37783285803524145908678718),(677,837768498281513018),(678,1753174),(679,15100788826),(680,3481935),(681,3514703),(682,106115422945453),(683,3449175),(684,1085495065290580110),(685,3514711),(686,8929070911222122463402),(687,3416411),(688,3514715),(689,1835215),(690,108207457569732895869517894),(692,136902151209143),(693,3449191),(694,109411771653779054783848495),(695,21436154476303134535663187721095340074),(697,1835227),(698,38386042693122816755359914631568482326),(699,2973999),(700,3481963),(703,1139543212648112304),(705,76171182140359338062487722),(706,3481969),(707,139104060407989),(708,9298276039463032750258),(709,3383667),(710,136905372786883),(711,3449203),(713,819754099772031030),(714,8560329705974331457736),(715,111829918476942290041921591),(717,9298240006267967250602),(718,8670987630975357599883),(719,869298644146520118),(720,1040432681274720431),(721,1121502422302629942),(722,73450914556265487358607560),(723,1080962878159519856),(725,750227330918927611300604690479),(726,3416427),(727,7261394826717245441077138673819695),(728,8486331036855090659496),(729,15348267597156779409470),(730,15495841549746455822398),(731,1121523863517593781),(732,123159127662673),(733,9335169527061367193780),(735,1116998823077920948),(737,7121294495048122302522),(739,75264524642109967228846280),(740,69823878640316744065187990),(743,132504104575133),(747,139103053766814),(751,1139516820879220912),(752,76171514204247570341306537),(770,16711983320),(772,8671010152272834715817),(774,1843392),(775,100949254004974105169363023),(776,927840490828922958),(777,136353804435575),(778,981883686357368922),(779,123155101335686),(780,8412584591307564245134),(781,16980418780),(782,1121528813400367261),(783,1053937981860438171),(785,601709588411321238805166506118),(786,1035941174596788295),(787,133605831188693),(788,132506721845329),(789,102266258841655),(790,113262583988335),(791,133606166216810),(793,623996742166823858302160109778),(794,981886985562972214),(796,3547439),(798,126458199982199),(801,106115221594269),(805,119859653853307),(807,9335079445721964413122),(817,73450656238788712510881960),(825,1573023),(838,133605831123122),(844,9187573055923462873301),(845,9003105606939157643476),(850,131957100494959),(851,131956832059503),(852,127004197142634),(854,9298194954321929101383),(857,131955221053551),(858,133056343752823),(861,136355683942519),(862,138554170359931),(867,133056612221051),(869,9335174024610325127337),(883,131955220668463),(884,9298280542513306992820),(885,69823878667341090608521391),(888,9298244509318241558704),(891,9187577558973267247304),(892,102815948316811),(894,9298212957725321977899),(895,9298280542513239957673),(898,851283145185804445),(899,138554707230843),(900,138555110064257),(901,123156980178993),(902,15033909311),(903,1026942225639678146),(904,108207347069418486692069446),(906,132504104698029),(907,2941231),(909,3449209),(910,1094503917638443206),(911,981899631557959818),(912,2596450523211359444474287360557112),(913,139101174423733),(914,3481959),(915,74962256293719262832951494),(916,76171219020309195453202601),(917,13614273654228081557566),(918,1058448728514674830),(919,747749032988717620942231429162),(920,15790989454925808648254),(921,1040455770549117063),(922,15839617219),(923,128657491705979),(924,136354878636151),(925,136351656632407),(926,136353804632183),(927,747772005199160333168063938574),(928,8965991420966902775942),(929,71032435610616092207415434),(930,1062978716085379211),(931,129207985979598),(932,837771247731761298),(934,1139547611231568050),(935,1139543212648317130),(936,128656685785135),(937,16175112368),(938,138553096355963),(939,76472970648196653763477643),(940,139102986444973),(941,3481903),(943,8486326530506415587462),(944,117660630564983),(945,117659959279735),(947,2810191),(948,68915892971990466314748043),(949,106114617548957),(950,139101174358189),(951,1040432131183337622),(952,136354475982967),(953,869297544769192109),(954,133606032556210),(955,1139516821147631770),(956,103366643826827),(957,72846451542859436610936974),(958,1085473625686343855),(959,1139547611231699122),(960,1094504467595583658),(961,138549069357177),(962,1139547611231748312),(963,1482928),(964,136355549806721),(965,1085494517078286505),(966,65894353330339971014918343),(967,1116991675178483832),(968,1040432130981970062),(969,1053941280395296874),(970,126457662914671),(971,8929260079443331440723),(972,128656686170223),(973,136902151168176),(974,126458871267439),(975,886401642488316187993707167782),(976,1121524414145609839),(979,1026919682631098536),(980,76171477315282263801692328),(981,8707921672960839467182),(982,16711983288),(983,132505715417264),(984,12952477745),(985,128657894260847),(986,129206173802669),(987,8523413693231168536710),(988,103371422700298190545682454),(989,136351858475181),(990,9187505493132019597506),(991,2596450523211359417449391061450808),(992,102816753819802),(993,91277958020419177436012582),(994,3416435),(995,3088755),(996,102816283992218),(997,916113412504594915006008148018),(998,6862977020473640075402),(999,72846340947976033335263408),(1000,129207784136843),(1001,129207784038539),(1002,1139543212648317098),(1003,1008908578293407787),(1004,103915594293390),(1005,1139516821147631786),(1006,623997044324487282064853745838),(1007,38689980141187678482087983),(1008,1085497268072218825),(1009,139103255109851),(1010,9298276038911934242894),(1011,1139544860908855483),(1012,136352328237113),(1013,103372086810108647520796694),(1014,5111783787408652626005325860470984),(1015,13872528070710125060152),(1016,102814672379947),(1018,1080992564033593453),(1019,136903694753961),(1020,837769598330101899),(1021,128452869835063674763034666),(1022,12953493680),(1023,8892357587952331268290),(1024,9298280542513307254996),(1025,1094477526070542490),(1026,106115490046121),(1027,869297544030929050),(1028,12953518253),(1029,1139544860908806301),(1030,136905573990569),(1031,1094498968359362743),(1032,1139547611231748280),(1033,1008926177123721291),(1034,109412398870107956041179215),(1035,1121528813870252208),(1036,1099011914909311159),(1038,1425454),(1039,136905372475561),(1040,1035925232752582790),(1041,139101174431901),(1042,1843278),(1043,132504104657065),(1044,9187577559523492823249),(1045,56826413437437686773571754),(1046,12322888959833724805134),(1047,76171292834334579537576138),(1048,108505446021267780706549782),(1049,869295345343209638),(1050,1121523315976634537),(1051,1121523315976364201),(1052,70126220951341723301773506),(1053,1121530463808970968),(1054,1139547611231781084),(1055,37783285803524144230809648),(1056,66498742309026112384155788),(1057,8523413693231168536719),(1058,1121530463808970936),(1059,8966135553199758000274),(1061,101167352135815),(1062,2028466291749552967052931537059858),(1063,1080970025790455976),(1064,132504104689837),(1065,1121529912375124149),(1066,1085496718383251629),(1067,8117522258919379148940),(1068,1094504467595583690),(1069,255041945181199821217651351566),(1070,1139544311555596466),(1071,1139547611231649980),(1072,1139516821147566234),(1073,9335137971074227364009),(1075,15101247574),(1076,103367511472571335861485647),(1077,70729097265498520244568235),(1078,136902151209141),(1079,9298244509318174744777),(1080,1094477526137757862),(1081,1121502422705299632),(1082,8560329705972183711912),(1083,1139544862318362829),(1084,93696215663658443332698134),(1085,623997044361407791257462661287),(1086,76473450488747293545136322),(1087,616566986015765833424005963970),(1088,9335174031210683621558),(1089,626472924366146514227314466984),(1090,139101174210617),(1091,8929070911221921120426),(1092,1067478468093370536),(1093,842273746773524627),(1094,76171514204262965718819000),(1095,1103514961828012178),(1096,1094478076094898330),(1097,1121529911972421813),(1098,9003105606937009897652),(1099,869297544769175725),(1100,15827837888383175671830),(1101,76473745663680668939780273),(1102,1139543212648169648),(1103,9150666030585996558510),(1104,8670987639222433071242),(1106,9187564044322335940742),(1107,1139544861915488429),(1108,1121529913046376658),(1109,1085495067505270953),(1110,851282596369686674),(1111,73450914551752541345202310),(1112,1135043461982617793),(1113,129206173704365),(1114,76472970675220451356410024),(1115,12618090910408166268950),(1116,139104060121269),(1117,73449401725068867697614982),(1118,7158165463547868733606),(1119,1139544312226742453),(1120,2974031),(1122,596757225045801650684908077250),(1123,16376553667),(1124,134703127953589),(1125,9335151511563211866289),(1126,132506721984685),(1127,1135041812513890484),(1128,9335147005214604058805),(1129,614091710584585833374241325254),(1130,103916131229862),(1131,1053962171786944566),(1132,1094503917571096746),(1133,13577348635934797389872),(1134,93697912912762799110160439),(1135,1490998),(1136,133605831155925),(1137,977396031930597576),(1138,1058449279075868826),(1139,1094503917571219669),(1140,1085463729074946190),(1141,126457662529583),(1142,139102986346675),(1143,1044962122311000233),(1144,1094478076094881962),(1145,8670987648019868237962),(1146,76473745663681218024734920),(1147,6774919088359350094993516634128398),(1148,1121528813870096557),(1149,1040428282691272873),(1150,7121294495598012334134),(1151,103366643761299),(1153,123159127646255),(1154,8966135548799832473746),(1155,8633913992245169840270),(1156,1094498968963571890),(1157,1135039063198007405),(1158,1121523314097250473),(1160,1040450824424702118),(1161,138554573062273),(1162,15369437304),(1163,950361788373188787),(1164,127008760782983),(1165,7158165463547197513866),(1166,1035951071811723303),(1167,1121528813870399654),(1169,9187577550176570228920),(1170,4665484109443757495728421985124487),(1171,76473745663672971553325268),(1172,21270122678718304954758607241495314479),(1173,4462669911485839310222430632509578),(1174,8412526042313250930856),(1175,71032730812578761746538634),(1176,7158183480145401471146),(1177,70126220951324129169359015),(1178,98967590600862),(1179,127008760971335),(1180,128657893843035),(1181,1094503917571063974),(1182,1035945575865385031),(1183,1094503917638443174),(1184,8412544060560386654376),(1185,102816753819818),(1186,101716571013289),(1187,76473487157030168680571050),(1188,995415378779332754),(1189,1099011915513651410),(1190,1139539913509036205),(1191,106115422920874),(1192,119859250970747),(1193,8929264569304701395113),(1194,1121528813870317752),(1195,15571148995),(1196,12215238719),(1197,1139547611231781052),(1198,8486321992267675230262),(1199,106115422945461),(1200,626471413208682846405227020459),(1201,1103507265045233832),(1202,1058470170803527855),(1203,1302684),(1204,564558995558641345920847175850),(1205,1135028616763613340),(1206,71335294308875746952953994),(1207,1085496717980590253),(1208,136902151110825),(1209,136902151102633),(1210,623994626140594960057253593254),(1211,106115490029747),(1212,9003105606937009922230),(1213,123709286932626),(1214,1695902),(1215,1121529913448792245),(1216,614091710584585833374241366214),(1217,1026919682966642856),(1219,9335151511563211907253),(1220,131951998935087),(1221,9335137998015349399721),(1222,1053939631262097546),(1223,1139516821147680944),(1224,133055537987707),(1225,1121528814205984944),(1226,1121523865061089449),(1227,1139544862318485692),(1228,1053962170175971403),(1229,127008962429102),(1230,8966144539505473159327),(1231,1094498966950027442),(1232,133605830926517),(1233,1094503917571219657),(1234,138554170097787),(1235,1058470170803527819),(1236,138554169868411),(1237,133053390504059),(1238,128657894522991),(1239,8523413671788208767118),(1240,123158255870139),(1241,133601266843750),(1242,76171513983568989845381297),(1243,9298280515572252205225),(1244,8929075414271926919334),(1246,76473745663674068514472104),(1247,76473450479738993235148974),(1248,9298244509318174482601),(1249,106115221528733),(1250,75264672256576809529155758),(1251,1040455771018895529),(1253,123158255829173),(1254,9150454359204419666040),(1255,8486484108109022879815),(1256,12322934004626561294350),(1257,1008912432088055976),(1258,132506185113773),(1259,69823878761926028430770344),(1260,74962256293718160435437736),(1261,8265010641467069530280),(1262,8265010641467069595820),(1263,1085473625350701102),(1264,131956429144113),(1265,106115154485405),(1266,128658297176175),(1267,1035947773545898086),(1268,128657894359163),(1269,4624854911611423452702424729747624),(1270,16175112400),(1271,1085468127255675049),(1272,119859653337195),(1273,133605830647955),(1274,104580717400720310513917978),(1277,616566985868164852638690050230),(1278,133603750527158),(1279,8966176093294126833865),(1280,136355549028477),(1281,8892344070006422126750),(1282,9187487461139176325288),(1283,136902151151773),(1284,8412728729037172129950),(1285,1085490668452085937),(1286,136355549266049),(1287,9335137996364538454189),(1288,136355549249665),(1289,132504104698031),(1290,75264635322574957832405161),(1291,75264635336085756714516649),(1292,896344759624742125226357907535),(1293,8412557569709195894923),(1294,76473745663680668939722921),(1295,1117021364273741935),(1296,8117432186925086834828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2047656,get4 s2047656 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2047656 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc12303c09b0ead 0xb54229460b85aa 0xff439a835c88a7 0xfb414d80868c6f) (w 0x20e413a83b08cd3 0x268406f800c8cdb 0x27c01e859d0fb2 0xd941c288d911e6)) (q (w 0x26ba04fc12106c2 0x1a9a2cec3d71086 0xc12345c6a5070a 0xd9c301468f8ab6) (w 0x153e1b3854e8d43 0x1d6235bc3670055 0xc9c159471386ae 0x115e22b85b2864f))) (q (q (w 0x1c660d681a108c9 0x8c21e9c1db07a5 0x80c18383d313d6 0x25a411b43d381a6) (w 0x1d2e090816f1262 0x111a3abc7fb09fd 0x69c252475d878e 0x1d960f0897e894b)) (q (w 0x12fa3d1c01f04e1 0xb921afc4b706be 0x11ac346806f067a 0xcf60c389a103f6) (w 0x4fc298813b094d 0x55c00e81548a63 0x4ec4ad855c803b 0x1204208455d825e)))) (q (q (q (w 0x9d43d14481819e 0x37c3ae8159076a 0x154c39843b5878e 0x25523f9c2b30f4b) (w 0x187a3fdc845119e 0x22e44a187c107fa 0x133c14287568c3f 0x27cc25447578842)) (q (w 0xb92254c1fb08d6 0xcde176833700de 0xbac22187af10f9 0x20443c2846501fe) (w 0x1cba3d7c473079e 0xa0c3d14427884e 0x24b4186878b02b2 0x1cbe3c18600861b))) (q (q (w 0x19ee33d84cb0cdd 0x183e26787a50c1d 0x260a3c1c8b70c7d 0x1e8e11a823301fe) (w 0x109413088990e61 0x2026404819c9037 0x1b5c41cc3670bf9 0x21261c288f2908b)) (q (w 0xd6a432c2090469 0x6b413542998532 0x15a44da823684d7 0x5b447d435b83ba) (w 0xf4e0eb83d290fb 0x59c08982051055 0x144424d4307860e 0xbc4056482b8606))))) (q (q (q (q (w 0x208c3e087a29133 0x228e049821303fa 0x4840ab80f90e59 0x1b641b389908e5b) (w 0x230e1b386c09173 0x172a01ec03d0571 0x1c1c266867b1146 0x264445c84cb0d86)) (q (w 0x94413f84fc8573 0x6040c686e907aa 0x5540b480888997 0x151a266c18113de) (w 0xd9c34444fd8316 0x2fe27e818b017e 0xf3227ec107109d 0x6f411b45478932))) (q (q (w 0x172c1d185688b97 0x20605f80810bce 0xf3c044838f0339 0x6f43d681810dd2) (w 0x47c26640bf831a 0x206c3cb83008747 0x2fc083819c899b 0x181c3db84ca817f)) (q (w 0x2fc00181c1037a 0x201205fc0810106 0xcec05f89b70412 0x2fe1b98671031a) (w 0x9641cc83290979 0x6f405f8253073a 0xd6a041c3670106 0x20c092819d10c2)))) (q (q (q (w 0x17cc041c0810136 0x204001808506c6 0x1b5a040c18b0106 0x1fec07840838b72) (w 0xf3c37440bf838e 0x286c2e240f183be 0x20405f81dd0bee 0x6340c080f10006)) (q (w 0x181447189ec817f 0x1712092c25304ae 0xaec50d81bb071e 0x2fc08f81250746) (w 0x2040c0818d01e2 0x77c49a40bf92fa 0x47e0408181038e 0x1eb4092c5c910f5))) (q (q (w 0x2040c6811f0376 0x1be41ad85c4823f 0x19cc05fc0bf023e 0x3c409281c6823f) (w 0x6040c6808903be 0x201c08f40f18102 0xd9c18980f10232 0x26e05f809b06e2)) (q (w 0x12aa05fc0930b99 0x6340df81dd047a 0x4ec27e85ba81e3 0x6040c680f1112e) (w 0x3c618382050192 0xb5422087c70f95 0x1b6436e86c10d62 0xae435d80c30db6)))))) (q (q (q (q (q (w 0x7742f9837106da 0x6340bb85550396 0x26c411940f181e2 0x47e09083ee8233) (w 0x3c40c089dd0231 0x1de4088861681e3 0x466078884b038a 0x2504092c0f9046d)) (q (w 0x70c3b981190406 0x276a08cc6d101e2 0x1e8c0fc418183b6 0x1b440c081bd840a) (w 0x3c6078811903ae 0x189c23083330d35 0x3740ed88bc8233 0x1cd4095418182d6))) (q (q (w 0x76c01d8155117a 0x1cc201dc16b01ba 0x173206ec9a513ca 0x7060b382350432) (w 0x704078803b13a5 0xec13981d70466 0xa5a01dc0f10382 0x106424888db0b0a)) (q (w 0x1bac29786d30db6 0x1b5c0ae88d5035a 0x277c11b82330dba 0x3c432b81450e46) (w 0x75c01d83f70da2 0x704344818104e6 0x1eac3ef86d48077 0x93c3698415093a)))) (q (q (q (w 0xca432b86b1138e 0x11d40bb830b08b6 0x244c41981c70972 0x3e408085e10402) (w 0x1fdc4b88569104e 0x250401d80f1103a 0x6060ee84a3122a 0x70607c8a1d03e5)) (q (w 0x60408382370d96 0x128c48a80f11282 0x774427418183ba 0x60401d80c9047b) (w 0xd60c081dd006a 0x6064ea882704e5 0x94e1dd80d708dd 0x13c28582b50296))) (q (q (w 0x161434f870b0b72 0x1cc427f86390aa6 0x1b5c00d84d30a2e 0x195c35887710d82) (w 0xdcc0c086e70f12 0xec40e837106da 0x1b020a5c03501e2 0x52c2f9418189a6)) (q (w 0x52c0eb89ca8297 0x95e1c480528297 0xa5e07d87c10f4d 0x1edc00189190f99) (w 0x163434b42bb81ce 0xc2e03e8302860f 0xc4e2b4820906b5 0x213a199c4731195))))) (q (q (q (q (w 0x1e3a1adc23701f2 0x23521c7c5a70a0a 0x15a2135c84f04d6 0x8ca010c0210dd6) (w 0x14b21ccc1d711aa 0x11be3c783a38a02 0x71a255c8250295 0x2060ee85450102)) (q (w 0xe8e10183a31399 0x19e03381310221 0x18bc30186130869 0xa5c10f87748223) (w 0x3ec0c688030262 0x7140e48891034e 0xdb42644297831a 0x33c4a344bd8d8e))) (q (q (w 0x132e3d188868993 0x1cda1cdc39b1111 0x16fa269c9e906c2 0x2640fd44fd8356) (w 0x134c1b085cd0426 0x142e49c86c08427 0x84e10989f10ced 0x26343d1816f0a4d)) (q (w 0x8d428d81fb007e 0x134c10982090fb6 0x26404e85bc807f 0x81c2e9409983f6) (w 0x27426185da813b 0x2642698207007e 0x266269803f0d7a 0xfe04c803f0cfd)))) (q (q (q (w 0x26401f84c30ced 0x2662398460807f 0x46204ec11b07e5 0x3c1b7411987f2) (w 0xd4e1a9819c8427 0x14ea115c22b084d 0x10643cf436f8036 0x109e24787ca8833)) (q (w 0x1102051c4cf0145 0x14c408f44418a02 0xe8e10483a2823f 0x23da191c9570645) (w 0x146c1ae448f8d4e 0x130e4ab866c86bb 0x65a0ffc50103fd 0x107c2d741978082))) (q (q (w 0x14c624c882a883f 0x187a29dc49d1035 0x4dc2ae4585819e 0xef628283bc8abb) (w 0x14aa0f7c42103dd 0x5b41da4505883a 0x119e23384a8876b 0x1fb2254c4210c1d)) (q (w 0x684110452b8c0a 0x10043a288e88443 0xd4c38445af822e 0x1066248841886a7) (w 0x28a213c4c1084d 0x27408f40a38842 0xe8e1d1819c823f 0x220a20fc49f083d))))))) (q (q (q (q (q (q (w 0x10741de449183b2 0x7be26281ee877b 0x1eba24fc49d0951 0xf0c16344a9819a) (w 0x13061e58386858f 0x7ec3f3833708c9 0x133c34941fb8412 0x83410f44cf8d0a)) (q (w 0x846274820d8422 0x17261f185770299 0x8d40eb817108dd 0x52a0ebc7090466) (w 0x273c35745cb86c2 0x277a193c327056a 0x2072303c4ab009e 0x75c027813111d2))) (q (q (w 0x12ac4138607045a 0x1db41c741d78092 0x13c391881d0336 0x75e25581d70e12) (w 0x17f42fc86250831 0x13fc39285ef0c02 0x39c3aa87390d4e 0x1c8c1cc83d301ae)) (q (w 0x66c1b185cb126a 0xabc1b384e5103a 0x52c0eb86b70956 0x59c3ec823483af) (w 0x8b44ef81d6845b 0x12ac15784e5103a 0x75e0a583670092 0x1c04480850391)))) (q (q (q (w 0x199a003c0110582 0xbfa008c6650a02 0x52a042c14b0b9e 0x146c45a41c985fe) (w 0xd9c49a43d38412 0x52c0e489e30833 0x32042c085104e 0x52a006c7430e8e)) (q (w 0xfc437d41c98832 0xcc42138281050a 0x1104366433185aa 0x17fc30182b90662) (w 0x157c3e2871b0a9a 0x5dc21485b30b6a 0x7e435d881d0122 0xd8c1b386b703fa))) (q (q (w 0x72c15c85bb0e12 0x8cc283813b02ce 0x34410287a3046a 0x2142e5814b0956) (w 0x81c17f413b82c2 0x4ec0e481db0466 0x26e209dc14b02c2 0x4ec042823306b6)) (q (w 0x180408787ee82c3 0x1d542a685b50e36 0x280421486bb09aa 0x52c1b183670d6e) (w 0x12ac2e580850276 0x17fc0a281610396 0x17e2198c14b06ce 0x262416283bd0222))))) (q (q (q (q (w 0x12ac19886010bfa 0x1adc1b38363010a 0x4ec26a87550296 0x1dac49a41118b96) (w 0x66c0a5836713c6 0x52c088881d05fe 0xcc60a586a10223 0x320b0c1db02c1)) (q (w 0xcc439185d3090e 0x5842e584ab055e 0x122446541db828a 0x1d6410d834f046a) (w 0xd9c0428331126a 0x14621a7c3db0296 0x57438486fd01ae 0xd3c3fe87230732))) (q (q (w 0x1aec0b081db07b6 0x4ec04285cb0572 0x4440a586b706c6 0x5862558429028a) (w 0x17f439f842f0ad9 0x51414282b30bca 0x75c2e585f10852 0x16b41b3813b010a)) (q (w 0x13fc2a8875b0b66 0x52c35b84ab0852 0x4ec1b387370bf6 0x2834309814b0b96) (w 0x52c1b38363010a 0xb141de85f883af 0x25442fe862f1312 0x2142e584ab0c02)))) (q (q (q (w 0x52c35b83670276 0x4ee0eb83db02c2 0xd9c198876d1269 0x52c09d881d0336) (w 0x4ec39186028277 0x4ee088814b06ce 0xa4c07f866307f5 0x8d4119851b09d2)) (q (w 0xd8c10e83570e26 0x4441b385cb0c06 0x4460a5813b13c6 0x32c08881dd0381) (w 0xf2c40889528277 0x4ec0a5c11103ba 0x8dc39181c90277 0x17520b0c11103ba))) (q (q (w 0x278c0e0c5db0a06 0x202407c81610392 0x4440ee8313046e 0x8c40ba895a83af) (w 0x32410d81d303e6 0x44404081dd019e 0x76e040817582c2 0x75c04081751225)) (q (w 0x75c0ed41758222 0x1d9c18141db8222 0x13c356823193a2 0xabc28186bf0dea) (w 0x116c41b884509de 0x12e440e83110642 0x12ac080819b0fee 0x8dc0e380790a8a)))))) (q (q (q (q (q (w 0x76c0e089e303e6 0x7740eb808102ea 0x20240e440818222 0x76c0e089e30102) (w 0x722040c11103ba 0x77411b813704d6 0x14ea0bac1110ad2 0x1ae4377801b098e)) (q (w 0x17e20ebc6610e06 0x12ac188853b06ce 0x7ce1b0875483b7 0x20dc0f981db10cd) (w 0x151408084b908b6 0x3e40e380790bc2 0x1fdc19081dd046e 0x204088831302ea))) (q (q (w 0x1274130823083b7 0x7ce32e8653009e 0x75c0f9801b03b5 0x12e403c845b106e) (w 0xc441908545038e 0x3e42f08101103a 0x8dc0ba819b0fee 0x4440ee84ab0626)) (q (w 0x1e6c08841758102 0x7240e981988337 0x77444d813b0922 0x5d40cd83130222) (w 0xc4c08841998222 0x4ec11e8110838f 0x5820ebc175038e 0x7740e381d703a6)))) (q (q (q (w 0x7220b0c1750222 0x177c4c7821b0296 0x5d40cc816110e6 0x1f0a0a5c11103ba) (w 0x86c2b441618e16 0x44409d87230392 0x3c60a580f10336 0x4440a580cf0069)) (q (w 0x16c4060887a8277 0x3c408881dd0946 0x4440ee813b024a 0x49648d85f28183) (w 0x1a2408881dd0182 0x77409240c18296 0x4960a586890222 0x4440a581830069))) (q (q (w 0x71403f85f28277 0x49407586170276 0x52c08881dd0182 0x1fc0a5803a80ff) (w 0x1b7426386568077 0x3e40d6876880ff 0x2454297882102a6 0xd2060c0030946)) (q (w 0x15a411b80c10732 0xec0a5811103ba 0x44411380348077 0x235401a40c18296) (w 0x4440a580c110e6 0x77425189150042 0x233a010c03b0222 0x4b412e89c50e3a))))) (q (q (q (q (w 0x154c1dd82b50972 0x58402785290a0a 0xabc38585b90a42 0x10a406b811103ba) (w 0x6c36e86d70956 0x8407386310cae 0x52c04080f10076 0x23e41634021838e)) (q (w 0x860428020806b 0x19c201ac58d0069 0xc9c335403b8042 0x21601085e68103) (w 0x30604283670075 0x3c649787d30e59 0x25bc00683c711dd 0x21243fc85888223))) (q (q (w 0x276408b811f129a 0x4961c28111001a 0x5a4222871f07e1 0x4b620081170b5e) (w 0x55a09dc415010d 0x7f20a5c7d30b36 0x2ba0a9c8f30fa2 0xce05280a10066)) (q (w 0x28624a81d50e41 0x21220bac21b0ce1 0x45c00e4183822e 0xaac15083ec8333) (w 0x7163e880a48337 0x16a0a5c14b11e5 0x71e03b80050016 0x1a7c36a890b0ead)))) (q (q (q (w 0x2220e4c9130d82 0x1dfc42f883d027e 0x102413a82cc83af 0x20f20edc443088e) (w 0xaca0eec85f027e 0x230415941f38b72 0x17c426286028463 0xce01980a8847b)) (q (w 0x2a61f6839b07e9 0x9ae0dc85110609 0xe2422c81770edd 0x26aa149c44b06fe) (w 0x2312150c2b906da 0x2202155c2f30e1e 0x32c25283d511a2 0xb363de84be858f))) (q (q (w 0x1fe3aa836100fd 0x195c179c36712a1 0xc4c1a386568627 0xbce179818100fe) (w 0x1fc179836d0bad 0x64623b819085e7 0xfc13f83fd058d 0x20f428488ed094a)) (q (w 0x20c41d242c790be 0x279c31a807d01b2 0x13e40c9806d0682 0xec0bb84f509ee) (w 0xfa43a68155103a 0xf44175837f07ce 0x4041e580fd0652 0x15341dd827f096a)))))))) (q (q (q (q (q (q (q (w 0x20f420187bd07f2 0x77416389bd101a 0x11cc46382f30c36 0x192a189c2a100fe) (w 0x1d343a4806d0682 0x77c0fa83e703c6 0x26f41898811107a 0xbcc30d81dd058e)) (q (w 0x18d2190c2a100fe 0x13d427c89e7055a 0x207419082d10ae6 0x24fc0fa83e902aa) (w 0x72c07f80fb03be 0x100c3de83131022 0xfe42a688c7107a 0xb1c4de880d0622))) (q (q (w 0x11cc179861b03ba 0x1fe26982a100fe 0x77e30081d50bc5 0x2822150c2d505cd) (w 0x19a2156c5f70bd6 0x59442d42c786fe 0xd8c34142f3809e 0xc861b1854c8627)) (q (w 0xbfa198c2850565 0xf24327434186ae 0xd3e239880c868f 0x23bc0b6830d088d) (w 0x1d444f2881d078e 0x1672186c0c90196 0xafc1be435b81be 0xe961b380848733)))) (q (q (q (w 0x178a1dec3670bc6 0xc3435243d1810a 0x8cc27e84e8861b 0xbfc1a0819d043a) (w 0xdf20d8c3bd0362 0x12cc0f0800d067e 0x8cc27584e901fe 0xd94389821d046a)) (q (w 0x6c40ce834106c2 0x1e9419341b185fe 0xcc441689b2867f 0x3421087928683) (w 0x189430543bd8c22 0xf9e2a385f10bfe 0xae42f884530bfd 0x189438843ed8a8e))) (q (q (w 0x7e422d815287eb 0xfee18d860082a7 0x141a201c02102a1 0x11fa09ec13d0266) (w 0x36c1d444198356 0xea627884ef04ca 0x1362077c0ef102d 0x7844af44278896)) (q (w 0x12f40c3803e885f 0x18140d389bc830f 0x114e42f851d069e 0x116632f83810cb9) (w 0x114a23fc95d0c8d 0xbf40db41dd83ba 0x80c47842fd8f7e 0x22450e82ca88a7))))) (q (q (q (q (w 0x7ee23981fb08a6 0x11cc28e87bd1245 0x121e2a983308597 0x122647389a304b5) (w 0xc02248c41d1251 0x60432b449d8ab6 0x1bc03582968303 0x1ae0c6880f108e)) (q (w 0x394089816902a9 0x46c238896c80df 0xb6a072c4010e3a 0x209214bc91901d2) (w 0x160c1f742db8836 0x180c2a485fc87df 0x12841fc854c88e3 0x12ce1b8854c8957))) (q (q (w 0x19c225ac699051d 0x247a263c5cd0c3a 0x12fa269c2c1043e 0x211a26cc3cf1156) (w 0xd9c32b4185830a 0xac00d819d0806 0x12ce03e84b28807 0x1ff442881051259)) (q (w 0x129a27bc753046e 0x48609083ef0b36 0xc2a253c86d0f45 0x15fc31b430b8636) (w 0x21f41e382288637 0x2272114c16d076a 0x24c472431b8636 0x23e411140938416)))) (q (q (q (w 0x10843d283c08417 0x7741a38784876b 0xf0649d83cc868f 0x258222bc17b08ad) (w 0x59c1e9845308f6 0x824432816f02d6 0x914120896488a7 0x5ac29383d289fb)) (q (w 0x1416104823502de 0x114c28281130991 0x15742df44538042 0x8240108233046a) (w 0xfa40fd44c9819e 0x256c208888103ea 0x82428d802108e6 0x132a0fac1070992))) (q (q (w 0x82401081f50a36 0x7e20fdc20912ee 0x82428d81fb094e 0x1b5c179869e83f7) (w 0x20c31886d30c82 0x824010889e85e7 0x16fa1f4c1fb08a6 0x841f482330b0a)) (q (w 0x7ee0fd84530412 0x17ea1f4c07d0fd5 0x1b52208c6d506ce 0x1f5c20844c98362) (w 0x14164a7819c8997 0x214423781730e51 0x1852284c19d0e12 0x14dc2ad88b706c2)))))) (q (q (q (q (q (w 0x1f421580d9036e 0x214410f85930fba 0x8427984ef005a 0x14461888145033a) (w 0x23fc03b80af0381 0xd4410282350272 0x142419281e30a22 0x15341bb85050396)) (q (w 0x4240d8819d06c6 0x3cc1b28610864b 0xc5c10f87dd0856 0xc440a281c1103e) (w 0x841b1854d0a0a 0x57440481090362 0xc941198207046e 0x5cc23740f3833a))) (q (q (w 0x8dc40480f30e12 0x4240ce8505064a 0x1ca411b40f38362 0x11ba192c19d02e6) (w 0xdde0ce8851129e 0x36403e850f0a81 0x7842c9842b0702 0x8427984ef0396)) (q (w 0x22340ce4505833a 0x14241cc885a8a13 0x80c47e842b009e 0x141411b823302ba) (w 0x112c0ce88510042 0x10bc3084399805a 0x112c19d87dd0732 0x841928377005a)))) (q (q (q (w 0x6c42088109028a 0x3cc1b2819d10a2 0x140c41c40f38642 0x6c407983258d42) (w 0x15041b2865081e7 0x15c21bbc5350e4a 0xa41d482650032 0x7440be810b009a)) (q (w 0xddc0db81b9039a 0x196427984ef00fa 0xb406c810d0c9a 0xc84086865d0022) (w 0x112c19d87dd08b2 0x442818661005a 0x6c407982390dfa 0x4340a2819d0042))) (q (q (w 0x10bc13940198822 0xa60ce8851103e 0x8d44a180ff07a5 0xa406182090466) (w 0x221a026c19d10a2 0x82424082350666 0x132c02689130f12 0x4240ce80210032)) (q (w 0x81410182728033 0x12cc0dc404d833a 0x8ac38b841e81e7 0x67401086408217) (w 0x42c1dd84b882fb 0x8e61ce896283a3 0x8cc0cf851b0111 0x2260ce817302e2))))) (q (q (q (q (w 0x1f7421585ab0455 0x67c18b821f08de 0x8427984ef0396 0x5740bb8019028a) (w 0x8cc0ce817102e6 0x244a044c19d0112 0x996044819f864a 0x992113c2270329)) (q (w 0x2c4c643218362 0x232c2408887111e 0x89c199819d0042 0x8419087890666) (w 0x9940448145033a 0x10241ae84448113 0x2242564227849e 0x204426080988113))) (q (q (w 0xc860d8832484cb 0x81c102881f05d1 0x84016844b032a 0xc8404481a1033a) (w 0xd761b3872e864b 0x87417f4325864a 0xc96192819d0112 0x285410f43778be6)) (q (w 0x1c42398099070e 0x82410d88ad032a 0x67401087891226 0xe5444a40718342) (w 0x8414383f709c6 0x3ca04cc19d0412 0x143404c86d301b2 0x7c429f853d0af2)))) (q (q (q (w 0x65413986410cae 0x13bc27682090436 0x8040bb802109e6 0x2c204cc19d0342) (w 0x9ca079c36f0092 0x30c0ce89c111f2 0x1a403680f2832b 0x67401088ad0cae)) (q (w 0x364014820102ee 0x30c0be81950da6 0x1b5403883770132 0x6404481a1064a) (w 0x67440f80c28053 0x8ac3d8838c80d3 0x14fc29e875b0a1a 0x674276817b03e2))) (q (q (w 0x12c4378406d81b2 0x8dc0ce8021112a 0xe7c1c380c30ffa 0x13432b806d079a) (w 0x5f40ce820100d2 0x267c13940718032 0x1b41e68071026e 0x8040be80290032)) (q (w 0x13432b839f070e 0x12940ca404d80d2 0x30c02686d30786 0x67443680c2809b) (w 0x1c541394071809a 0x1c4026819d00d2 0x79c3dd8728809b 0x167a034c19d0042))))))) (q (q (q (q (q (q (w 0x1a401681e300da 0x80402680190042 0x170a034c1a7033a 0x69c034801103c6) (w 0x460ce8237033a 0x81410381e305d1 0x67400882370406 0x1a439483a280d3)) (q (w 0x6740088205046e 0x1bd428086f28023 0x8141d189c100d3 0x87c3ee406d833a) (w 0x80c036881f0856 0x1b60ce8021040a 0x86422483cf0855 0xcc42e883f7057e))) (q (q (w 0xd94351804f0ada 0x14fc2a885790f0e 0xd840bd86c503e2 0x1f7432e86450dda) (w 0x13b4016844b0676 0x640ce802109e2 0x134008806d0402 0x8542ec406d828a)) (q (w 0x1762038c19d08de 0x6744e080710432 0x1b4280801100d2 0x85410c846e80e3) (w 0x1a44e080710bb6 0x12b40ce801100da 0x10ac0f081e88023 0x1f74008817102e6)))) (q (q (q (w 0x134016844b0676 0x1a60a2819d0042 0x1a406c85a3062d 0x1b60ce80210022) (w 0x18fc14283650c75 0x191c23f836107ca 0x67401084f109da 0x28c30a4071805a)) (q (w 0x6741b0842f0c22 0x6740f085b68113 0x152c26b856e8133 0xd9404480990a5a) (w 0xe0408583e10776 0x148c2d6802d09da 0x1a427884f3028e 0x148c2d680710822))) (q (q (w 0xcec3ee806d028e 0x13cc278802d0896 0x5c40b981450042 0x674008804d02ba) (w 0xc07640118032 0x1b623583cc80d3 0x46026801106b9 0x1214274404d8362)) (q (w 0x1024139825b042e 0x1c630d819d0816 0x674143858704e5 0x1342f9408980e2) (w 0x28e10b82728133 0x262079c19d0436 0x136026869f06e6 0xcc42a683690d81))))) (q (q (q (q (w 0x5342948553105a 0x13cc27882bf009e 0x674010864101b2 0xa1c3698173088a) (w 0x67400c804d0daa 0xb440e788688133 0x20b41dd8628832b 0x1b04484854d074e)) (q (w 0x14a4142856b0aa6 0x13c0a685c90a4a 0x6427984f109da 0x5cc36a804d0052) (w 0x190406c809907ee 0xe7c1c3819d0042 0xa142b986c083d3 0x13b411883e2842b))) (q (q (w 0x13c10ac21509e2 0xfdc36a804d0032 0x1b4c3ae82bf0132 0x7a60ce817303d2) (w 0x6740b982af03b5 0x5342bb83e083b7 0x13c427680d90702 0x76c1d8423189e6)) (q (w 0x13c11886d3078e 0xfdc0f483cd0676 0x1b5402680190132 0x67401080110c82) (w 0x6415f82148133 0x11a20edc6d5009a 0x283c139847b032a 0x24242a683a70776)))) (q (q (q (w 0xa142ab856b0d82 0x5342e483cd0a4a 0xe1c36980d90462 0x13cc27884ef09da) (w 0x1b5402680290032 0x41c04c80210c82 0x3660ed8011033a 0x16b41f0837f10e9)) (q (w 0x111c0ae81490a46 0x13cc27884ed078a 0x8436a8019028a 0x3640ed819d0132) (w 0x154c49b82b6832b 0xf8c2e4857b01ae 0x13cc27884ed050a 0xd240df808883d3))) (q (q (w 0x112c19d81e90d82 0x1a2436a804d0032 0x65404c819d0022 0x2260ed80d913da) (w 0x96c1398171044d 0x3cc344868d10ba 0xbb423240d9833a 0x89c038825b05f2)) (q (w 0x18e40a4815d088a 0x3641bf83e10afa 0x6544f68089079a 0x13cc27884ed03b6) (w 0x1a2436a80290032 0x1c6008809901e6 0x34c27583590b99 0x5c413987e10d12)))))) (q (q (q (q (q (w 0x195a044c19d01e6 0x139c23681630ade 0x51404486d30702 0x8432086d50052) (w 0x22fc1e6801902ba 0x1c41fb817104e6 0x264079804d009e 0x195a044c011033a)) (q (w 0x11b422a817b02c6 0xafc27083dd09ce 0x1f1445f83cd0112 0x5c40a482730a46) (w 0x13c427784ed02ba 0xa400c814509e6 0xfdc01086410daa 0x264079804f00e2))) (q (q (w 0x1360ce8011009a 0x1340ce80f30469 0x440d880110132 0x86c10b82e88023) (w 0x21ac3ed404d843a 0x22619983cc80e3 0xb441bf845100d9 0x72c23681d08133)) (q (w 0x8ec21680f70ade 0xe442d683e507c2 0x8ac1c0810b0a46 0x36625184f109da) (w 0x1732085c9330765 0x12c411941639046 0x42c00888cb033a 0x8432b80d90da6)))) (q (q (q (w 0xcec1e6815d0032 0xa403880110666 0x8d40d8819d028a 0x255c3484071833a) (w 0x1c603884c88217 0x1c40cac1b10c81 0x1702038c19d0042 0x674038821d0042)) (q (w 0x3644cd86de837f 0x196c3bf8165079a 0x841cb86e10dca 0x440148019028a) (w 0x6fc0ce80710412 0x11cc50b89bc82cb 0x12c05c41d18efe 0x57c0e6801700f6))) (q (q (w 0xe340dc814d08aa 0x12e406b846d028e 0x13bc27683cb0766 0x5ec00c84f309e2) (w 0x5e0ce81e301ea 0xf840af81cd0531 0xe0406c80f707ca 0x1b8c34a80170da6)) (q (w 0x6427884ed0c42 0x3d436a84a30022 0x36400b86d28097 0x640a2804b0e16) (w 0x15e4286858f0daa 0x7c429f853d0eb6 0x6c432b827302f6 0x5940e883cd0676))))) (q (q (q (q (w 0x1354014801909da 0x82410b821b0402 0x5e0df819d00e2 0x4400b81b10f11) (w 0x6623d8986802f 0x67410d8217071d 0x4400b819e8053 0xf341c2859a8023)) (q (w 0x12e1c283d4802f 0x1c60b884010491 0x12941e1843b04ad 0x7843fe82330406) (w 0x5141b28071001a 0xd840ce881f0022 0xb6190802d0896 0xb601681b106b9))) (q (q (w 0xf32038c2d10939 0x78c502407b8e9a 0xb40bf40b9833a 0x3d601684c681b3) (w 0x86c20287e309d5 0x3d4489819d0022 0x4bc1f840f7805a 0x15841968281046a)) (q (w 0x1b0416a85970b22 0x13ac1e6834301ee 0x229c202846d08e6 0x4432084ed0436) (w 0x7ec32b80210a9a 0xb40ce891301b2 0x2e40b140d981ea 0xb407a891301b2)))) (q (q (q (w 0x23244cb40b9833a 0x146c18d817104e6 0x30c0ce898b01e6 0xb405c87890022) (w 0xce419786c081b3 0x148c3bb855f0122 0x5cc115823900a6 0x265c1a1815d02e2)) (q (w 0x13b428d84eb0636 0x6740108641028a 0x42406c86d307fa 0x1e243a782810faa) (w 0x4401680b90186 0x14c10489be80a7 0x1e240088145033a 0x14e01680b90186))) (q (q (w 0x30c10e802d0b99 0x3ce0ce802d0172 0x3cc18d88bf1415 0x36402983970712) (w 0x2e43c480c307fa 0x460ce8011005a 0x4440e8a130f11 0x9ca016c1b1033a)) (q (w 0x1134503823502ce 0x17340ce8011103a 0xba2016c1b1005a 0x86c008881d02d6) (w 0x6740168217043a 0x674026802c80a7 0x1340298970809b 0x14c11b404d833a))))))))) (q (q (q (q (q (q (q (q (w 0x6cc01440b9833a 0x85c10d8011103a 0x2842014c19d005a 0x82410e80b910c6) (w 0x14c0268029005a 0xa60ce8011103a 0xb611a84f70de1 0x1cbc01483670185)) (q (w 0x190c0e0404d8052 0x5ac0b3835106a6 0x674008881d02de 0xa40e040538052) (w 0x207411b83530ed6 0xa6014819d0022 0x23e400e40b980a6 0x8dc11a881f0546))) (q (q (w 0x1d4c026819d0042 0x4440e80b900a6 0x8d409882a28173 0x1d4c05c804d046e) (w 0x4440e819d02de 0x1b6a008c0530052 0x1d0425e402986ce 0x1360058005007e)) (q (w 0x134a014c0290c01 0x21a029c3ff077e 0xb9414b82550876 0x211c482893f08ba) (w 0xfe4002873301d2 0x10ec0ab40b9870a 0x48c3e98727010e 0x1a6c063825104aa)))) (q (q (q (w 0x1d1c09281a50312 0x22bc1d680df070a 0x45c0a540c387f2 0x1d1c4c0813a81b3) (w 0xf1c33140f3870a 0xe141fc833d013a 0x46447081dc81eb 0xfe435e8473124e)) (q (w 0x75c1e5832281ef 0x11cc08c861b03ba 0xdb44d4411787f2 0x61c07b836b022e) (w 0xd842b9411780fe 0x103c0f282ca8247 0x87c106821109ce 0xfe40fa8397048a))) (q (q (w 0xedc03e81b4824b 0xf2c18881cb01f6 0x1af4092834f04ca 0x117c22d812311ae) (w 0x61c27a84f9022e 0x1fc0c6854d02ee 0x171201fc3f9007e 0x7d423981191016)) (q (w 0x3dc1b689a907f2 0xfe03f803f070e 0x55c3ec8133015d 0x127c00a40f7925a) (w 0x1a0434286690216 0x2400780130626 0x1ffc147843f087a 0xd9c015836106ca))))) (q (q (q (q (w 0x441bd8605057e 0x1a4c24f86908027 0x10e434086850e6a 0xd841b287ff0786) (w 0x181415f83670056 0x13fa00ac01106f6 0x139415a85510ec2 0x97400f8159103a)) (q (w 0xd9c0158365076e 0x7e008882506c6 0x12401e80a9064d 0xf615f836306c2) (w 0x29206ac0d503c9 0x1840a180ab023a 0x6bc06080d480c3 0x2034331836706ca))) (q (q (w 0xdec302836106c6 0x1a6c3ff804a81ab 0x12dc406827d01aa 0x18141b18361118e) (w 0x8d42e2404b86f6 0x101c45987b500c2 0xd9c152829b054e 0x2aa030c37906c2)) (q (w 0x22cc09c871f0082 0x3561bc836106ca 0x1c7c02080450155 0x4cc0a083f08083) (w 0xd9417f804110ae 0x1fca020c37906c2 0x20743af84e50c7a 0xa3422d800307be)))) (q (q (q (w 0x4c41f782810e3e 0x10409b87b5027e 0xac1b183610eaa 0x209415f83670362) (w 0x10600883650d4e 0x11610782050b89 0xd841b2811b02a6 0x45e00988548217)) (q (w 0x45c16789ff0081 0x11d41b280610216 0x11c00580768083 0x11e42b82a705de) (w 0x10433187f70339 0xd8c1b0804b0962 0x29a020c37b0c0a 0x4a40fb8159038e))) (q (q (w 0xde4023836506ce 0xd9400f89248097 0x254311401f86c6 0x251402e801f018a) (w 0x1af415f83650096 0x171408180fb06c2 0x17c0d880ff020a 0x92c127836706c6)) (q (w 0x25c420401f854e 0xde4153801f0016 0x56c40e401f8b8a 0x154c193804909ca) (w 0xb3c141863d0e62 0x104c23a8825003e 0xc3407f880d132a 0x198c3fb810501f6)))))) (q (q (q (q (q (w 0xd9c015836306ca 0x1af41bd8605057e 0x440d883610082 0x12d40d78856803f) (w 0x794035813d070e 0xd8c1b083650b8a 0x114064804106f2 0x215c2de404b803e)) (q (w 0x214411a81af0272 0xd9c00f80450096 0x215a00fc36506f2 0x16f410c82350272) (w 0x1861b383790097 0x11d434c838712f1 0xd940108061035e 0x106306801f0082))) (q (q (w 0x17141118475008d 0x10433187f7101a 0xd8c0d88361003e 0x7e1bd860506f2) (w 0x1061b1836513ad 0x1cc433784e5090d 0xaec35285fb103a 0xac1b083650cd2)) (q (w 0x20941b182bf06ce 0x215c2e240478022 0x104023833b0f6a 0xb3c152829b054e) (w 0x41400a86f703ca 0xde41b288010916 0xd8415c837b0c0a 0x15342a381b104f6)))) (q (q (q (w 0x292020c01f06c6 0x45409980ab00e6 0x20740d187d901ee 0xd8401e83270586) (w 0xde415f836706c6 0xd944f2843f0192 0x3742e285530bda 0x20a421f83890492)) (q (w 0x6c401584b71076 0x151c1bd860506ce 0x6bc00f83630a9a 0x11e00883650082) (w 0xc9c2ac82c31039 0x3742a985ed007a 0x6c4015836513ca 0x151c1b082bf06ce))) (q (q (w 0xe2406483630a9a 0x19a201ec011003e 0xd941c4803d0802 0x16f201ec01f06c2) (w 0xcec200844301aa 0x12c401e84c30416 0x7c1b381b1008e 0xd9402081af06c6)) (q (w 0xd9c00381e4807b 0xbbc2de400786c6 0x1c40682fb008f 0x10412a803d0446) (w 0xdec302837906ce 0xdfc1f6403d8362 0x441b3802b06c2 0x3140cb89a68083))))) (q (q (q (q (w 0x1044fd826f004e 0x1534406846d06ca 0x9341b3836300be 0x9c41db83e6804f) (w 0x16d42ab8027000a 0x25d4171805d0c5a 0x153401881af0a8e 0x3fc08189951002)) (q (w 0xd94064810501f6 0xdec1b3802b06c6 0x7c13d83610572 0x9e008803d0362) (w 0x229426180e50675 0x9c43e4888b0ebe 0xd94002818b00ce 0x6c413d836306c2))) (q (q (w 0x100419d40418592 0x20202ec5c71326 0xe24398809d0aa6 0x139415c805d0d6a) (w 0x83c42b405f8022 0x6bc16782a70b7a 0x6c413d837906ca 0xbec495406186ce)) (q (w 0x7f40fc84b70136 0x260c09c8137087e 0x184020805f0026 0xd8c1b08365103a) (w 0xde415f83670056 0x6c413d837b0c0a 0x55401c805a8027 0xd9c037816911d2)))) (q (q (q (w 0x210a01cc11306ca 0x101c07387910676 0x6bc167852b0536 0xd8c1b281130072) (w 0xe60d8827b06f6 0x1c01c862d0025 0xd9401e802703ca 0x1e00f837b0c0a)) (q (w 0x12a009c131094d 0xde41b28171035e 0x8642de401f86ce 0x1c1b3801f046a) (w 0xd9c00387f7126a 0x1cac21b400786f6 0x16f200fc0110836 0xd9416782a7015e))) (q (q (w 0xd9c0d381a906f2 0x1c0d584b704fa 0xb24023402786f6 0x33c0d481a7004e) (w 0x1e1bc8367000e 0x12416180f71039 0xcfa013c37906ce 0xae4124802713ca)) (q (w 0x54241847505f6 0xd841b2854d0cd6 0xafc1b3802b06c6 0x10e44aa84bb0c0a) (w 0x12fc21f8237079e 0x9e008800706f6 0x18143ff80150625 0x561bd8007097e))))))) (q (q (q (q (q (q (w 0x10fc11b80270b89 0x9e1bd8007097e 0x5401384750d69 0x1c25d836312aa) (w 0x1dc019401586f6 0x171423a818f0446 0x3243fb81c310e2 0xe2c35a863d0196)) (q (w 0x6c41b0836707aa 0x12ec25f837906c6 0x5400384fb06f6 0x198c4e1819c804f) (w 0x11dc302836106c6 0x12ec25f80270796 0x892019c37b000e 0x198c01985c50aaa))) (q (q (w 0xd8c0d8836108ee 0x9c1e584bb0c0a 0x9e1bd8007097e 0xd8c01385470a99) (w 0xfb416387f4804f 0x19e421883f70c06 0xac1b285150b02 0xeec15f83670362)) (q (w 0x1c25d846d097e 0xae4013801506f6 0x441b1854d06c2 0x541b383650d66) (w 0x6b400f85a68067 0x1fdc119815d026e 0xd8415c8033046e 0x12ec15f83670056)))) (q (q (q (w 0xdec00384bf0776 0x560138015104a 0x1fdc11981370cc5 0x18141b18361046e) (w 0x1c25d801508ee 0x1e1b385e706f6 0x69c05782a705dd 0x17ac50140158352)) (q (w 0x2054317401f86ce 0x180c2f885fd07ea 0x15ac2bc80278c02 0xdfc34585b509fe) (w 0xd9c01583650d36 0x1cf41b087550a9a 0x7c41283630042 0x6c4003860d1162))) (q (q (w 0xb5422b40338022 0x17c435985e50bc6 0x7c01983cd021e 0xd9430680210e7a) (w 0x153400383670056 0xd840d8875506c6 0x165c1e8401f8022 0x163c1b085f1021e)) (q (w 0xd8c00386130b6a 0x441b381b10056 0x56407d87a88067 0x173c0b782370ffa) (w 0x124161881d0bce 0xcc1e683410b7a 0xafc01587310aa6 0x6bc12c87550a9a))))) (q (q (q (q (w 0xd942f681b1003e 0x184c2f283610be2 0x441b18367000e 0xa842d085e28067) (w 0x1d400a82ef0342 0x4b408789350b7a 0x1e641e6881d0452 0xcc01784290f2a)) (q (w 0xd8430085ed0be2 0x1c1bc83670362 0x6bc12a83630a9a 0x560088365003e) (w 0x1d2c0b784f70825 0x2cc299401f90a2 0xac2019c0b5016e 0x18bc39886250aa6))) (q (q (w 0xa8201cc011005e 0xe401ec3cd021e 0x180415f802b06ca 0x6c411e85f1000e) (w 0x441ed836706c2 0xd8c01e854c8073 0x6c42f880070c02 0x441b385e306c2)) (q (w 0x25941bf8026807b 0x124272881d0ef6 0x15ac2a98579105a 0x16d439884ff0bf2) (w 0xa0401e802f0c5e 0xac1b283db0072 0x1cf42a68015057e 0x6c411e800706c6)))) (q (q (q (w 0x441b385e306c2 0xeec1bf84c2804f 0xd942fe8471102a 0x180c15f802b06c6) (w 0xd9c1b085f10362 0xeec06b82fc8073 0x15341b284c30772 0xd8c39e85b50a1a)) (q (w 0x9741b3802b000e 0x3a445d403d8022 0xeac2e283b70e0a 0x7c3c5803d0676) (w 0x139440e803903be 0x17e412e82b30092 0x127c1da85530af2 0x17ec4cc873109fe))) (q (q (w 0x8f42f180270f32 0x18042f585f70be2 0x6c4015836106ca 0x153400a82bf06ce) (w 0x4400383630e7a 0x2141b283670bda 0x2134159400786ce 0x18cc23e894a802b)) (q (w 0x9e3c083cc803f 0xf3201cc3850321 0x11dc1e6403d8312 0x11e23d83cc8083) (w 0xf32025c4630799 0x11941e6405b88c2 0x1861c283cc80bf 0xf32033c44b0675)))))) (q (q (q (q (q (w 0xb641e6406f88e6 0x1d616e83cc80e7 0x136a03bc2e10799 0x4426e40818022) (w 0x25623a83cc810b 0x200204bc18f0799 0x203c1e6409b8896 0x2960088538813b)) (q (w 0xf32053c6330799 0x1c741e640af8d32 0x2d600885148167 0x145a05bc0110e41) (w 0x442da40c58022 0x33e00885b28197 0x13fa06ac0110e61 0x4417340dd8022))) (q (q (w 0x3de31383cc81cb 0xf32081c68d0799 0x1a6c1e6410f90b2 0x45600884968227) (w 0xf3208bc8d30799 0x20bc1e6411d85be 0x4a600885748247 0xf32097c5890799)) (q (w 0x112c1a541338b4a 0x4e640c83cc826f 0xf3209dc5070799 0x112c37f413d92b6) (w 0x50640883cc827f 0xf320a1c8930799 0x217c1e64145920a 0x52e28e83cc828f)))) (q (q (q (w 0xf320a6c8470799 0x23641e641539102 0xbe01783cc82ab 0xf320adc44b0d75) (w 0x252c1e6415f933a 0x59600887be82c7 0xf320bfc9f30799 0x11741e6418793fa)) (q (w 0x62e22587e48313 0xf320c6c6630799 0x23d41e6418f918e 0x67e42983cc832f) (w 0xf320d0c33d0799 0x27c1e641a39092 0x6a625483cc813f 0xf320d6c0110a75))) (q (q (w 0x119c1e641af8eca 0x6d600887568367 0x13320dfc7190799 0xf320e0c0110896) (w 0x112c15c41198232 0x71e22584bc8387 0xf320e6c8a90799 0x6441e641838306)) (q (w 0x28600880a08323 0xf9a0e8c0110541 0x6141e641d78896 0x76e24483cc830b) (w 0xf32008c0110921 0x1ac1e641dd83ba 0x77e45783cc80d7 0xfa20f4c3470799))))) (q (q (q (q (w 0x641e641f18896 0x14e02983cc8033 0xf3205cc0b90799 0x3cc1e640c38186) (w 0x3d607a83cc81e7 0xf32092c1250799 0x42c1e6403f807e 0x176225805c8217)) (q (w 0xf3200fc01f0799 0xd43be40398072 0xb201ac10702de 0x324394402d82de) (w 0x1a941e189e483eb 0x7e6211881c83ef 0x126445b85570195 0x8160bb805e8407))) (q (q (w 0x2442090c12110e9 0x5ec32a420984ee 0x12640e180a50406 0x6ac31589970f66) (w 0x73c2df81cb02de 0x8740838823046a 0x840ca807d03f6 0x82e1ab834d0a9a)) (q (w 0x73a107c55b0f71 0x126c29b820f140a 0x8cc07f81cb0cae 0x107440e876b046a) (w 0x1f40fd821d0dae 0x3fe2a68021032a 0x144c442849b0cad 0x82c07f870d018a)))) (q (q (q (w 0x840fd819500fa 0xd342a684990386 0xdc41ab867106ae 0x173207fc3570be6) (w 0x1b207fc0ff0362 0x11b4102406580ca 0x190425081c8832b 0x4e00987a68393)) (q (w 0x134c213817100b9 0x73c101405d827e 0x9cc4d6807d140e 0xd9c1b986c10c82) (w 0x842a6836d0386 0x27041ad420586e2 0x100c0338205027e 0x259c3b5837306e2))) (q (q (w 0x237c03e8530840b 0x4141db825d0cae 0x73c11b81cb0417 0x4fc30480df02d6) (w 0xd9c1b880210a9a 0x83c29b40df840a 0x195c46f807d0936 0x190c04981cf0396)) (q (w 0x81406f800d140e 0x842a689670ed6 0xdb41b9836706e2 0x1b340ea851e8127) (w 0x70c03e82030d9e 0x1aac0c581d081bf 0x37e06f84290d3a 0x8162a681cf11be)))))))) (q (q (q (q (q (q (w 0x70c1b382030d81 0x83e1b8854d06da 0x84637385cf0779 0x44182825302c1) (w 0x1b5c16a85b90e16 0xc4402e86c10d3e 0x266c46f807d041e 0x31431c80cb0aae)) (q (w 0x81409f8a070422 0x259c049881d06ce 0xdc42a6849906e6 0xdb401084030386) (w 0xef43b6881c8023 0x8cc07f841880bb 0x1b9c02e4093842e 0x82a02ec10703c6))) (q (q (w 0x1740f381cf01f6 0x7ec010854d0396 0xdc41b983670126 0x207202ec01106da) (w 0xef40b9816b0dce 0x17411982370436 0x441b9836d0126 0xbd40f888de80bb)) (q (w 0x208c10d82e90202 0x155c1b38233046e 0x12641b681c30196 0x24e1b880210a9a) (w 0x190432b807d0935 0xd9c04980fb8396 0x32c286801103f6 0x12641b681c300ba)))) (q (q (q (w 0x24e1b880210a9a 0x24c10b80fb0465 0xd9c02e80cb0a1a 0x153424c836d0386) (w 0xdc400881fb0042 0x440fd83670e1a 0x8a4139401186e2 0x106c4d686d7025a)) (q (w 0xd9c008867080bb 0x20ec0d584d28023 0x24e0b6816912aa 0x3ee12883c90135) (w 0x1d4450f80ef0d49 0x3fe0e1820281df 0x33406980d100ad 0x33634780d480af))) (q (q (w 0x12a068c3351291 0x9741d7826b02ee 0x20430140d381ae 0x2063aa80b50b52) (w 0x29a083c05704b5 0x15c18f40a780ae 0x58602b887e827f 0xd6208bc057022d)) (q (w 0x15c3e7416980ae 0x5ce02b892c82db 0x1e9a0f8c0570c31 0x15c0af420380ae) (w 0x81602b835482bf 0xa8a0c6c0570319 0x15c04f420b80ae 0x83e02b82c0813f))))) (q (q (q (q (w 0xaaa0dec0570379 0x15c166421180ae 0x76e02b81da842b 0x7a210bc05709a5) (w 0x15c07a41e980ae 0x7e02b801e81eb 0x4a029c05700a5 0x15c049401380ae)) (q (w 0x524027822e80af 0x1ecc08680c50c72 0x1b540ae816f103a 0x1904255801b13d2) (w 0x21e2027c6570042 0x7d4139409380fa 0x173c3fe8237043a 0x13e02785cd046a))) (q (q (w 0x4360f9836d1025 0x27a406a85530092 0x195c00d86d5082e 0x237405841498d3e) (w 0x19041b9814902b2 0x105c4f480cb0a1a 0x7ce32b801b0daa 0x84c0ab822d0255)) (q (w 0xdcc41f869e8257 0x35c1c680190dba 0x59c2868273120e 0x4ac065815d02d6) (w 0x13c00d86d7082e 0x190436a89e90cae 0x1640a4412b8042 0x2fc027812b0dae)))) (q (q (q (w 0x13c0a486d680b3 0x154c08640bf86e6 0xb402680d50dae 0x185c05f815108a6) (w 0x1a24024805100aa 0x1a7c4d680210daa 0x1fc40e4404986e6 0x544229802d014a)) (q (w 0x842a689ad0c82 0x20fc36e404d8a16 0x5ec0ae81f10032 0x6c36b80a503e6) (w 0x142c0268657009e 0x2c41b8836d00f2 0xdcc4d6869f0092 0x8432086d500b2))) (q (q (w 0x8425586408033 0x28a00cc0190093 0x74c11b823302d6 0x13a026c0190396) (w 0x195a016c04d005a 0x20a027c01b02a2 0x8dc0ae843506e6 0x1b7401686d7009e)) (q (w 0x12400c81cb009a 0x662f980210daa 0x1ea016c3731359 0x156c0bb830105a2) (w 0x128403e80d5014a 0x4fc358817d0093 0x50425b81cb0622 0x6c285806f0d12)))))) (q (q (q (q (w 0x1360a3813d0552 0x1341e481690b99 0x1360a386570d12 0x134016c02d0be5) (w 0x6448681e4809b 0x190413b804903f2 0x1b54268801b0396 0x8840d4404f8622)) (q (w 0x21dc0cb827305ee 0x6436b821111f2 0x1b5434481f9082e 0x13c024806f096e) (w 0x190403784b70622 0x13440f5801b0396 0x9ca00cc1a70daa 0x69c00c83cb02ea))) (q (q (w 0x51c3f1804c8033 0x12a00cc1eb0032 0x641c3805b122e 0xad200cc06f03d6) (w 0xedc2fc4015802a 0x35c12e83a10776 0x754049830b02ca 0x3542ad80c50a26)) (q (w 0x17bc1fd802b092a 0x1034105401b8946 0x1a1a015c16f006a 0x19c201ac5e906ce) (w 0x3b2024c6dd03f6 0x8fc26784fd013a 0x2612280090486 0x69411c810b0325)))) (q (q (q (w 0xa5407a88a08097 0x44c1288255022e 0xd941fc814d0096 0x3ac05980fd00c2) (w 0xc00283c101d2 0xd8c025814c809b 0x3f4030804d023a 0xf0407580050166)) (q (w 0x5340c480c28097 0x1360c38061028a 0xe4081806301e5 0x23cc006814f007a) (w 0x61c026800b0306 0x1c1b281b1013e 0x3f403080ed07f2 0xf602583c10166))) (q (q (w 0x25c0bf80650159 0xfac05e819b0f56 0x23cc1208295053a 0x1361fc806b1142) (w 0x13e4bd80d11131 0x3dc10283c90919 0xfbc027805b0156 0x83c01b804307e6)) (q (w 0x2c3e881850152 0x6c42e2804d001e 0x3f403083f906ca 0x39c010804b0166) (w 0x29a007c3c1007a 0x6ec11c8215080a 0x41c144802701c2 0x1bc061053e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2028466290842674116885172300431366),(3,1843409),(4,8523377653987513688178),(6,8670951612624034693288),(7,8671010169867101323378),(8,15503450227),(9,1121502422168330408),(10,454635521119782121529873874434648889769998),(11,76171182131349936496001138),(12,5132066194593862158702377211453499),(13,7895918099367142998071),(14,8486322025807343861928),(15,76171477279255118063509618),(16,1581239),(19,1062978720179241074),(20,2031736),(21,9187564045425672986799),(22,15705309295),(23,113260301795439),(24,117659959279639),(25,35667370210051597132808206),(26,67),(27,2732161190797204688511883405975755663693135986),(28,1121525515335147634),(29,1835191),(31,136904902140018),(32,136905640812658),(34,12685107373),(35,139104664068210),(36,123159665139836),(41,75264524642104469267742834),(43,9187564043225642967215),(45,134155586912370),(46,4685791281475489021596298594082895),(47,134154512908402),(48,129208120270962),(51,15705333875),(52,8523413684433464967307),(53,8338910223695779127410),(54,124258908258418),(55,139104933027954),(56,15828256739641262792726),(57,118211795902578),(58,117112149532786),(59,118211661160562),(63,16711630971),(64,41875103893079897598612662447103262780),(66,14020088513050675216444),(67,8707921672962785788108),(68,76473745650166568704155762),(74,136905641074802),(76,97863179329587),(77,9298280537014675341427),(80,36876702132790063360622647),(82,302093036955874368819055443990),(83,76171477279255118197964914),(87,9187564043226247241842),(90,1860053724233056318),(91,302093943945630209039195947064),(92,4766938251050350460639863798554738),(93,873790146729820294),(96,183),(98,1945622117153095742),(99,873797843311214726),(101,1891578921624649790),(102,302093036955986973104397598742),(103,1873564523115167806),(105,332153975609827248553405373798208833511446),(106,1927607718643613758),(108,623994324019996184319509258413),(110,1909593320134131774),(111,41875712444610676662018516128987799599),(113,623993417178057513059625566343),(114,544999332425383991),(119,70730683780079845676875887),(120,71032730812578761746538665),(122,72846451650961772666904690),(123,124259646742642),(125,9298280536464919437427),(127,539776617804433292611333636118),(129,124259109585010),(131,116561924391106),(133,9039963065737721258098),(135,1062978720179503218),(136,596758131850869347395583770799),(137,9003029041347177382002),(138,34760417753075723381891134),(140,134155587002482),(142,9187577556224219463794),(143,1058470169796796589),(144,5111761502372030161432095437013160),(145,76171182131349938308202610),(146,5132066197616287397210596090118258),(147,837765199746654346),(148,4685796227187585439156907138277398),(150,8892389109301029232813),(151,9298276030114096889970),(153,71032952232058840738758770),(155,9298239943588489093232),(156,1099002566443196530),(157,846779546565165170),(160,1139547610493157490),(161,1121511768487010418),(162,8338874179505261527154),(165,1139547609419415666),(166,8338910223695174844530),(169,9335174026812368273522),(170,1058472919582457970),(173,136353804116083),(175,810742502202269810),(176,75264524660127665011499202),(177,1099007517198532722),(182,8892375602350840627376),(185,810744701695393960),(192,123159933567099),(196,9187537010630480781426),(197,9298276019114752237646),(198,8043744285425212391538),(199,16376160370),(200,1121525514999603314),(202,115456573587507),(204,71032878224385271357874344),(206,192),(207,1121515067424546930),(208,1017931176080744562),(209,71032915280019497700900978),(214,36876037923889975262691350),(215,1121523863517569138),(216,2072801),(217,68312463232980814893826162),(218,35667296657286675126796330),(222,869297544500756653),(223,115461405974642),(224,465544497674590020982447058760333257064470),(225,14630740083),(226,71032730812567764683939986),(227,15704481907),(230,1121520566325100658),(231,136354475982937),(232,4464634546622512685111),(235,846820508149536193738286227478),(237,8671010165468115255410),(238,1139547609688113266),(239,71032915262005098922950770),(244,76473745609629226134683762),(247,309520677302469796687564628027),(251,1121524965713756271),(255,37783396492986990186659862),(257,98967590625448),(260,127008157278374),(262,1139535512979595432),(267,9187564043223227007144),(276,72846451641945226757922985),(284,134702188298408),(286,138553096126587),(291,14942313105852063088706),(312,963883583378350214),(324,127008761258150),(329,7505053633443766902907392498753618),(330,981897982156300426),(335,129207784546474),(342,123709890822302),(365,15100420207),(370,981902380739747986),(377,72544035688071235320004695),(387,136904701403248),(391,56221839824645732097507474),(398,123159866687693),(411,121510397894811),(431,9187523502581048852648),(449,194621209362531),(461,130304208887976),(466,1843383),(491,9150666051479267508390),(492,1117024664621220008),(503,9298240006267967348906),(505,1085496717980573866),(508,215),(509,136350045773911),(513,63),(518,9187564045425672847533),(522,1135039063399170220),(537,1040455772025577647),(544,13872514559911175839800),(572,69823509818040105039192202),(583,827016490278240978391219650574),(585,309521584070549424160954171448),(590,15827837888383175770134),(620,1121528812863619241),(623,12618090910408166268998),(626,113260301246479),(645,128657894621307),(649,3547447),(655,37783396492997435614281784),(656,579423645832352684512660291631),(673,138554573168781),(678,1753174),(679,1843290),(680,3481935),(683,3449175),(685,3514711),(688,3514715),(689,1835215),(690,108207457569732895869517894),(693,3449191),(697,1835227),(709,3383667),(714,8560329705974331457736),(726,3416427),(774,1843392),(782,1121528813400367261),(786,1035941174596788295),(825,1573023),(848,16913277052),(850,131957100494959),(851,131956832059503),(852,127004197142634),(857,131955221053551),(862,138554170359931),(883,131955220668463),(898,851283145185804445),(918,1058448728514699406),(924,136354878636151),(925,136351656632407),(945,117659959279735),(949,106114617548957),(961,846816880043501910492797386774),(966,65894353330339971014918343),(970,126457662914671),(972,128656686170223),(974,126458871267439),(976,1121524414145609839),(992,102816753819802),(1012,136352328237113),(1018,1080992564033593453),(1019,136903694753961),(1022,12953493680),(1034,109412398870107956041179215),(1038,1425454),(1039,136905372475561),(1042,1843278),(1050,1121523315976634537),(1053,1121530463808970968),(1064,132504104689837),(1079,9298244509318174744777),(1082,8560329705972183711912),(1104,8670987639222433071242),(1107,1139544861915488429),(1115,12618090910408166268950),(1121,14631034970),(1126,132506721984685),(1135,1490998),(1141,126457662529583),(1153,123159127646255),(1164,127008760782983),(1166,1035951071811723303),(1182,1035945575865385031),(1194,1121528813870317752),(1196,12215238719),(1202,1058470170803527855),(1205,1135028616763613340),(1209,136902151102633),(1264,131956429144113),(1266,128658297176175),(1274,104580717400720310513917978),(1292,896344759624742125226357907535),(1296,8117432186925086834828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2047656 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x29c41a80530241 0xb9401b81450362 0xa54089800b029a 0x99c13a827904d2) (w 0xa7c0ed8155020e 0xde007823f00c2 0x841b381c51441 0x62417881390a86)) (q (w 0x2540f483ef00ea 0x76c01380af039a 0x40c007823f053e 0xf6030803701ee) (w 0x9405d82910265 0x105406483d707b2 0x9c2025c23f00c2 0x1cc1b282950006))) (q (q (w 0x944007829f02aa 0x9c2026c061006e 0xfcc1b280e306c6 0x944007829f004e) (w 0x13400f8061006e 0xfe4025404d807a 0xa7c0aa8027009a 0x18401b8251001e)) (q (w 0xd9414a4027807a 0xa7c0aa80270016 0x1e32013c1b100c2 0xa2c08340378612) (w 0x4ca01ec23f04ce 0x16c0538363095e 0x6c40078061006e 0x8c258830e806f)))) (q (q (q (w 0x42c0368005004a 0x44c3c682710266 0x64441a8363031a 0x1601b800f00c2) (w 0x4bc1368077018d 0x1405384790f1a 0x18401e8087049e 0x10c0d8800f047e)) (q (w 0x21a011c027021e 0x184011825506ca 0x3d40ac88a08047 0xc48c80250876) (w 0x3c1fc82710266 0x954091836504a2 0x9c01183eb0362 0xfe43c6400380c2))) (q (q (w 0x6c40078005014e 0x2c09340058006 0x8e443a814d00d6 0x5b408980f9029e) (w 0xa2413c82690246 0x3c11f8061049e 0x8c09a83eb0362 0x12001c003004e)) (q (w 0x80a001c00306ca 0x8d400e87fd0262 0x84015816f103e 0x2e0648198800b) (w 0xbca007c8c30be1 0x17cc19483730412 0x123a011c0210a9a 0x400a83b7058a))))) (q (q (q (q (w 0xb4c12e826304be 0x1544180830305ae 0xe4c06580dd0aae 0xcc103808100fe) (w 0xc42de84e50dce 0x8c1b38365104a 0x50425c846d012a 0x40410084a1103a)) (q (w 0x237c4ac831101f2 0x1fdc11b823312e6 0x3c01081e3103e 0x1834007c3f90a9a) (w 0x41a007c00f0ce2 0x2541e4811b053e 0x3c08e8875001a 0x1a8436e400d80c2))) (q (q (w 0x1cb415e80f0802b 0x6844b2811f031a 0xc35e402387f2 0x7c0238162804b) (w 0x44406c815e803f 0xdcc0a980610072 0x212013c36d001e 0x4dc380402b88da)) (q (w 0x1a9c00186a48067 0xf620181b6806f 0x147a021c4030371 0x100c05240478806) (w 0x13620180b48097 0x312027c403016d 0x100c06540518806 0x16620180ce80ab)))) (q (q (q (w 0x91a02dc40301a9 0x100c08a4035806a 0x196201812880c7 0x6d2035c4030359) (w 0x100c0e0406d8806 0x1d620180a080e7 0x33203bc40301a5 0x100c06f407b8806)) (q (w 0x20e20180fe8103 0x13e02781950095 0x20a042c3f90341 0x4401340838656) (w 0x176157805c804f 0x1272043c1c7007d 0x1d4025805b089e 0x79a03ac1d500fa))) (q (q (w 0x8dc3fe8447020a 0x106c019409382de 0x4b440e40338316 0x17b43cc86b30852) (w 0x1a7420d86c8812b 0x10e06b8042812f 0x19c4f2886f0b29 0x19e1b281b107f2)) (q (w 0x26e25b84830135 0x2760ec839b0275 0x4943e083370285 0xfe410684e7013a) (w 0x44369409d8232 0x1ac434f837504c2 0xb5403d856307f2 0x126404686c10386)))))) (q (q (q (q (q (w 0x27e2b983f90a9a 0x2760a5806f0139 0x52c03788a70031 0x1be04e81dc8033) (w 0x17ca04ec37f0ac9 0x5c17940a18ce6 0x1b5c1b9881d0a42 0x17cc3b589e1046a)) (q (w 0x1b742e682190c3a 0x67c009818d0032 0xc4432b803b0142 0x73c04f800f0d62) (w 0x6f40c6401787f2 0x12c0cf81770033 0xec46f80a10942 0x5c03786dd098a))) (q (q (w 0x73c18886c1001e 0x2341fc86b1013e 0x1e7200bc573011e 0x17cc037c3730022) (w 0x10340d58172813f 0x20ec114895500ae 0x1b5c40e86d30daa 0x106c21484250842)) (q (w 0xfe40e783110d3e 0x85a00bc563002e 0x2543ca809b09b2 0xfea02bc7a10d66) (w 0xfe42a6801706ce 0x75c07d82ac812b 0xd941b381b1011a 0x156c188800706fa)))) (q (q (q (w 0xfe42a6849900b6 0x25400b83610386 0xd8402b83fa8137 0x15341b283670362) (w 0x26c188800707f2 0xd42b3409b802e 0x28640f78383068a 0x14c00186a90bfa)) (q (w 0x180c2f885f5073e 0x6c426280148143 0x7f404889f4802b 0x63401a8045068a) (w 0xe0c08480850ace 0x1fd450c806d06fe 0xe7c02980030d52 0xe943b1800f000e))) (q (q (w 0xd842f885f507f2 0xd9c2f681b10c06 0x5dc04c403586ca 0xd941b3802e808b) (w 0x5a017c09b002e 0x7b40154053874a 0x4168832f00be 0x17e431280db00f6)) (q (w 0x16b428980a1007a 0x5dc0bc85610b52 0x16c026805900a2 0x14c46f87630096) (w 0x17c430185ed0bca 0x6c403f85f50bba 0xdf41a1836506ce 0x23c0468311000e))))) (q (q (q (q (w 0xbc2a683150632 0xd8404a800f07f2 0x62000c09b002e 0x27200cc3f9033e) (w 0x6cc1af85f90c4a 0x15ac3828019006a 0x25ac0bb85610b5a 0x12c02d805900aa)) (q (w 0x237c250823d055a 0x2540078001074a 0x2340478319062a 0xd941b381b106c2) (w 0xdf41fc854d0136 0xc4400b8007005e 0xc403a87828003 0x70c02d855b0c02))) (q (q (w 0x24f426f401782b6 0x17cc33783730022 0x1b3200cc00107f2 0x237c03e8075116e) (w 0x42a680190042 0x56c0e1805b0ab6 0x18c322401987f2 0x62015c63b0c7e)) (q (w 0x19200cc09f0ae6 0x8c40e402f80c2 0x13a011c42900c2 0x1a7a01ac05b00e2) (w 0x122011c79d0046 0x1b041fc8181098a 0x1dc23680e48093 0x2e400f81df05a2)))) (q (q (q (w 0x1e7440e802f00ba 0xdcc48180230d3e 0x402480350be6 0x153403e873b0032) (w 0x237c36d81d507f2 0x142a00fc5730076 0x7c01680350ae6 0x237c03e86db03aa)) (q (w 0x6401d854d0e76 0x1fa200cc00107f2 0x1314035401f8182 0x19bc335867f0cea) (w 0x5600a806a8047 0xb6c40e80930e01 0x8432480170102 0x1c1b080010cfa))) (q (q (w 0x641b283670362 0x7fa016c3f90a9a 0xa4c219401f803e 0x166412e881d0b16) (w 0x110424985f90852 0x7c03c808b008e 0x19ac16a80630cfe 0x6c400080210cde)) (q (w 0x56c2a6836506ce 0x641b081c307f2 0x7c33f402f805a 0x15340d883610cde) (w 0xfe40178031005a 0x25a00fc01906ce 0x7c049803303a2 0x237c00b8081103a))))))) (q (q (q (q (q (w 0xd84000802d005e 0xd941b381b1000e 0x5e1fc854d0032 0x8a00fc3a50031) (w 0xd940d883610002 0xd9c1fc80310a9a 0x6c41b0823c8047 0x24c40e402d86ce)) (q (w 0xb401a803711d6 0xc446f81d50046 0xc39c8601003e 0x41fc854d002e) (w 0xd941b3800706c2 0x183400c40178032 0x178c3cc801a803f 0xa400f802107f2))) (q (q (w 0xd9c1b280170d7a 0x5e00c83610362 0xd940fb80670d49 0x1b9c013881c8033) (w 0xc400a401b8d4a 0x17e42f685f106ea 0x561fc854d0002 0x15c3d081610d65)) (q (w 0xd941b381b1000e 0x1ac34f401f8032 0x9c00640238da6 0xfc03f80090072) (w 0x26008836d06e6 0x155c04180730d39 0x70c015805500fa 0x7840df8232801b)))) (q (q (q (w 0x11402183b88053 0x59c005402b86fe 0xb600180ee8017 0xdb4008806f0019) (w 0x128400085f306e6 0x674010854d11be 0xc1c00f401187f2 0x42a7808305b6)) (q (w 0x153446f807d002e 0xd841fc819d0042 0x1440e401f8022 0x3400c86a711d6) (w 0x441b08365003e 0x237c25080170002 0xfe40ce80210a9a 0x6bc466818c800b))) (q (q (w 0x3600783f90786 0x18401380690345 0x8d2008c36d06e6 0x1b5200cc21b0112) (w 0x1a7c36e86d7102a 0x4c00880190d82 0xb440158029031a 0x155c181830104ba)) (q (w 0x14402a85ad0a26 0x1f4250800100b2 0xdcc1fc854d11be 0x340108009001e) (w 0x67400285f306da 0x5c006801b002e 0xdcc002819d0042 0x41a004c5f306da))))) (q (q (q (q (w 0xc740c7827f05d6 0x67c02081af0052 0x140ce801707f2 0x144c48e803c8023) (w 0x1fc0e5881d00a2 0x5c44288237003a 0x153446f807d0942 0xfe40c680090042)) (q (w 0xdb400780110026 0x67400b80050be6 0x2e010800a8027 0x1534005802105e5) (w 0x6340048373033a 0x5c00783f90022 0x4c2f9836d000a 0x2c04380228017))) (q (q (w 0x153446f807d0002 0x241b9819d0042 0x1e742f9801707f2 0x262f983730012) (w 0xc0412e802b1431 0x16b428985570606 0x209402c805100aa 0xb42a7800d004a)) (q (w 0x128425180010006 0x842a688df00fa 0x6c400383f9033a 0xd84002836506ce) (w 0xd9400a80170012 0x84004836106ce 0x33a 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h8 h12 h16 h95 h111 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u15 := (R u16 (R u12 (R u8 Z782 8) 12) 16)
  have u14 := (R u16 (R u12 (R u8 Z788 8) 12) 16)
  have u32 := (R u16 (R u12 (R u8 Z794 8) 12) 16)
  have u48 := (R u16 (R u12 (R u8 Z795 8) 12) 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2047656 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1500,Z2783,(R Z3979 u15 15)⟩,⟨Z555,Z1852,Z3004,Z4080⟩,⟨(R u82 Z1009 82),(R Z2193 u47 47),(R u63 Z3265 63),Z4163⟩,⟨Z1262,Z2499,Z3826,Z1262⟩⟩,⟨⟨(R u65 Z128 65),Z1547,(R u63 Z2820 63),Z4009⟩,⟨Z667,(R u98 Z1938 98),(R u63 Z3037 63),Z4107⟩,⟨Z1064,Z2255,Z3536,Z1064⟩,⟨(R u82 Z1319 82),Z2604,Z3862,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 (R u65 Z1692 65) 98),(R (R Z2906 u119 119) u128 128),(R Z4041 u48 48)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2014,(R u63 Z3125 63),(R Z4124 u48 48)⟩,⟨(R u82 Z1121 82),(R Z2327 u125 125),Z3596,(R u82 Z1121 82)⟩,⟨Z1381,Z2673,(R Z3944 u14 14),Z1381⟩⟩,⟨⟨(R u65 Z437 65),Z1763,(R (R Z2959 u123 123) u125 125),Z4061⟩,⟨Z952,Z2106,Z3220,Z4144⟩,⟨Z1186,(R u127 (R u111 Z2411 111) 127),Z3739,Z1186⟩,⟨Z1433,Z2722,(R Z3963 u15 15),Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1530,Z2793,Z3986⟩,⟨(R Z563 u76 76),Z1877,Z3015,(R Z4086 u48 48)⟩,⟨Z1023,Z2198,Z3324,Z4167⟩,⟨Z1271,Z2538,Z3832,Z1271⟩⟩,⟨⟨(R u12 (R u8 Z146 8) 12),(R u63 Z1568 63),(R u63 Z2826 63),Z4016⟩,⟨(R Z720 u80 80),(R u98 Z1948 98),Z3093,Z4111⟩,⟨Z1072,(R Z2271 u76 76),Z3542,Z1072⟩,⟨(R u82 Z1328 82),Z2620,Z3873,(R u82 Z1328 82)⟩⟩,⟨⟨Z300,(R u98 Z1730 98),(R Z2911 u128 128),Z4048⟩,⟨(R u82 Z906 82),Z2051,(R u63 Z3135 63),Z4129⟩,⟨Z1153,Z2361,Z3639,Z1153⟩,⟨(R (R Z1393 u95 95) u123 123),Z2681,(R Z3950 u14 14),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z446 65),Z1780,(R Z2963 u125 125),(R Z4066 u32 32)⟩,⟨Z962,(R u34 Z2125 34),(R (R Z3226 u125 125) u128 128),Z4150⟩,⟨Z1212,(R u127 (R u111 Z2420 111) 127),Z3784,Z1212⟩,⟨(R Z1446 u76 76),Z2733,(R Z3967 u15 15),(R Z1446 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1535,Z2802,Z3994⟩,⟨Z618,Z1894,(R u63 Z3023 63),Z4092⟩,⟨Z1048,Z2223,Z3337,Z1048⟩,⟨Z1280,(R u34 (R u18 Z2557 18) 34),Z3840,Z1280⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1654 u95 95) u128 128),Z2880,(R Z4025 u48 48)⟩,⟨(R (R Z771 u80 80) u95 95),(R Z1979 u47 47),Z3112,(R Z4115 u48 48)⟩,⟨(R u82 Z1107 82),(R Z2302 u47 47),Z3574,(R u82 Z1107 82)⟩,⟨Z1341,(R (R Z2641 u119 119) u123 123),Z3881,Z1341⟩⟩,⟨⟨Z340,(R u98 Z1736 98),Z2932,Z4053⟩,⟨(R u82 Z912 82),Z2064,(R u63 Z3139 63),(R Z4134 u48 48)⟩,⟨Z1158,Z2368,Z3684,Z1158⟩,⟨(R u12 Z1402 12),Z2693,(R Z3955 u14 14),(R u12 Z1402 12)⟩⟩,⟨⟨(R u65 Z452 65),Z1794,Z2990,(R (R Z4070 u32 32) u48 48)⟩,⟨Z966,(R u98 Z2152 98),(R u63 Z3234 63),Z4155⟩,⟨Z1223,(R u127 (R u111 Z2427 111) 127),Z3792,Z1223⟩,⟨Z1469,(R (R Z2750 u119 119) u125 125),(R Z3971 u15 15),Z1469⟩⟩⟩,⟨⟨⟨Z113,Z1540,(R u63 Z2811 63),Z4003⟩,⟨Z654,(R u34 Z1911 34),(R u63 Z3030 63),Z4098⟩,⟨Z1057,(R u12 Z2232 12),Z3488,Z1057⟩,⟨Z1286,(R u98 (R u82 Z2583 82) 98),Z3858,Z1286⟩⟩,⟨⟨(R u65 Z231 65),Z1659,Z2897,Z4037⟩,⟨(R u18 (R u1 Z840 1) 18),Z1988,(R (R Z3119 u123 123) u128 128),Z4120⟩,⟨(R u82 Z1114 82),Z2311,Z3579,(R u82 Z1114 82)⟩,⟨Z1367,(R (R Z2646 u119 119) u123 123),Z3885,Z1367⟩⟩,⟨⟨Z346,(R u98 Z1742 98),Z2938,Z4057⟩,⟨Z935,Z2093,Z3198,(R Z4138 u48 48)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2374,Z3721,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1424,Z2699,(R Z3959 u14 14),Z1424⟩⟩,⟨⟨Z512,(R u98 Z1828 98),Z2997,(R Z4075 u32 32)⟩,⟨(R u82 Z997 82),(R u98 Z2160 98),(R u63 Z3240 63),Z4159⟩,⟨Z1247,(R u111 Z2463 111),Z3806,Z1247⟩,⟨(R (R Z1495 u95 95) u125 125),Z2755,(R Z3975 u15 15),(R (R Z1495 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1527,Z2787,(R Z3980 u15 15)⟩,⟨Z557,Z1854,Z3007,Z4082⟩,⟨(R u82 Z1010 82),(R Z2195 u47 47),(R u63 Z3266 63),Z4164⟩,⟨Z1264,Z2512,Z3828,Z1264⟩⟩,⟨⟨(R u65 Z129 65),Z1548,(R u63 Z2821 63),Z4010⟩,⟨Z668,(R u98 Z1942 98),Z3071,Z4108⟩,⟨Z1065,Z2257,Z3538,Z1065⟩,⟨(R u82 Z1322 82),Z2615,Z3863,(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 (R u65 Z1694 65) 98),(R (R Z2907 u119 119) u128 128),Z4043⟩,⟨(R u18 (R Z900 u2 2) 18),Z2017,(R u63 Z3126 63),Z4126⟩,⟨Z1126,Z2329,Z3620,Z1126⟩,⟨(R (R Z1389 u95 95) u123 123),Z2678,(R Z3945 u14 14),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z440 65),Z1764,(R (R Z2960 u123 123) u125 125),Z4062⟩,⟨Z953,Z2109,Z3221,Z4145⟩,⟨Z1189,(R u127 (R u111 Z2414 111) 127),Z3756,Z1189⟩,⟨Z1438,Z2724,(R Z3964 u15 15),Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1532,Z2794,(R Z3988 u32 32)⟩,⟨(R u16 (R u12 Z571 12) 16),Z1881,Z3016,Z4088⟩,⟨Z1027,(R u111 Z2203 111),Z3328,Z1027⟩,⟨Z1273,Z2539,Z3833,Z1273⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),(R u63 Z1571 63),Z2859,Z4018⟩,⟨(R Z721 u80 80),(R u98 Z1950 98),Z3094,Z4112⟩,⟨Z1074,Z2276,Z3543,Z1074⟩,⟨(R u82 Z1329 82),Z2624,Z3874,(R u82 Z1329 82)⟩⟩,⟨⟨(R u8 Z303 8),(R u98 Z1731 98),Z2912,(R Z4050 u32 32)⟩,⟨(R u82 Z907 82),Z2054,(R u63 Z3136 63),Z4130⟩,⟨Z1154,Z2363,Z3665,Z1154⟩,⟨Z1394,Z2682,(R Z3951 u14 14),Z1394⟩⟩,⟨⟨(R u65 Z447 65),Z1782,(R (R Z2964 u123 123) u125 125),(R Z4067 u32 32)⟩,⟨Z963,(R u98 Z2145 98),(R (R Z3227 u125 125) u128 128),Z4152⟩,⟨Z1213,(R u127 (R u111 Z2422 111) 127),Z3787,Z1213⟩,⟨Z1447,Z2736,(R Z3968 u15 15),Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1536,Z2804,Z3996⟩,⟨Z647,Z1898,(R u63 Z3024 63),Z4094⟩,⟨Z1051,Z2226,Z3339,Z1051⟩,⟨Z1282,(R u34 (R u18 Z2560 18) 34),Z3848,Z1282⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2881,Z4027⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1982 u47 47),Z3113,Z4117⟩,⟨(R u82 Z1108 82),(R u111 Z2303 111),Z3575,(R u82 Z1108 82)⟩,⟨Z1363,(R (R Z2642 u119 119) u123 123),Z3882,Z1363⟩⟩,⟨⟨Z342,(R u98 Z1737 98),Z2933,Z4054⟩,⟨(R u82 Z914 82),Z2065,(R u63 Z3140 63),(R Z4135 u48 48)⟩,⟨Z1161,Z2369,Z3686,Z1161⟩,⟨Z1403,Z2694,(R Z3956 u14 14),Z1403⟩⟩,⟨⟨Z492,(R u34 Z1802 34),Z2992,(R Z4072 u32 32)⟩,⟨Z967,(R u98 Z2154 98),(R u63 Z3236 63),Z4156⟩,⟨Z1226,(R u127 (R u111 Z2428 111) 127),Z3799,Z1226⟩,⟨Z1473,(R Z2751 u125 125),(R (R Z3972 u15 15) u48 48),Z1473⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1541,(R u63 Z2814 63),Z4004⟩,⟨Z658,(R u98 Z1932 98),(R u63 Z3031 63),Z4100⟩,⟨Z1058,(R u12 Z2233 12),Z3493,Z1058⟩,⟨Z1288,(R u98 (R u82 Z2586 82) 98),Z3859,Z1288⟩⟩,⟨⟨(R u65 Z232 65),(R u34 (R u1 Z1666 1) 34),Z2898,Z4038⟩,⟨(R u82 (R u65 Z859 65) 82),Z1991,(R (R Z3120 u123 123) u128 128),Z4121⟩,⟨(R u82 Z1115 82),(R u111 Z2313 111),Z3591,(R u82 Z1115 82)⟩,⟨Z1369,Z2647,Z3886,Z1369⟩⟩,⟨⟨(R Z348 u72 72),(R u98 (R Z1745 u66 66) 98),Z2947,Z4058⟩,⟨Z937,Z2096,Z3199,(R Z4139 u48 48)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2375,Z3722,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1425,Z2700,(R Z3960 u14 14),Z1425⟩⟩,⟨⟨(R u12 Z515 12),(R u98 Z1836 98),Z2998,(R Z4076 u32 32)⟩,⟨(R u82 Z998 82),(R u98 Z2163 98),(R u63 Z3243 63),Z4160⟩,⟨Z1248,(R u111 Z2466 111),Z3808,Z1248⟩,⟨(R (R Z1496 u95 95) u125 125),Z2779,(R Z3976 u15 15),(R (R Z1496 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1528,Z2788,Z3982⟩,⟨(R Z560 u76 76),Z1866,Z3010,Z4084⟩,⟨(R u82 Z1011 82),(R Z2196 u47 47),(R u63 Z3269 63),Z4165⟩,⟨Z1265,Z2525,Z3829,Z1265⟩⟩,⟨⟨(R u65 Z130 65),Z1551,(R u63 Z2823 63),Z4012⟩,⟨Z670,(R u98 Z1943 98),Z3086,Z4109⟩,⟨Z1069,Z2261,Z3539,Z1069⟩,⟨(R u82 Z1323 82),Z2616,Z3864,(R u82 Z1323 82)⟩⟩,⟨⟨Z281,(R u98 (R u65 Z1695 65) 98),(R (R Z2909 u119 119) u128 128),Z4044⟩,⟨(R u82 Z901 82),(R u8 Z2021 8),(R u63 Z3127 63),Z4127⟩,⟨Z1129,Z2337,Z3632,Z1129⟩,⟨(R (R Z1390 u95 95) u123 123),Z2679,(R (R Z3946 u14 14) u32 32),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z441 65),Z1766,(R (R Z2961 u123 123) u125 125),Z4063⟩,⟨Z960,Z2112,(R (R Z3224 u125 125) u128 128),Z4146⟩,⟨(R u8 Z1192 8),(R u127 (R u111 Z2416 111) 127),Z3763,(R u8 Z1192 8)⟩,⟨(R Z1441 u76 76),Z2726,(R Z3965 u15 15),(R Z1441 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1533,Z2795,Z3991⟩,⟨(R u16 (R u12 Z572 12) 16),Z1886,Z3017,Z4089⟩,⟨Z1038,(R u111 Z2207 111),Z3333,Z1038⟩,⟨Z1274,Z2541,Z3835,Z1274⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z1643,Z2870,(R Z4019 u32 32)⟩,⟨Z722,Z1955,Z3096,Z4113⟩,⟨Z1076,(R Z2297 u47 47),Z3559,Z1076⟩,⟨(R u82 Z1332 82),Z2630,Z3875,(R u82 Z1332 82)⟩⟩,⟨⟨(R u8 Z306 8),(R u98 Z1732 98),Z2920,Z4051⟩,⟨(R u82 Z909 82),(R Z2059 u72 72),(R u63 Z3137 63),Z4131⟩,⟨Z1155,Z2365,Z3680,Z1155⟩,⟨(R u12 Z1397 12),Z2690,(R (R Z3952 u14 14) u48 48),(R u12 Z1397 12)⟩⟩,⟨⟨(R u65 Z449 65),Z1792,Z2965,(R Z4068 u32 32)⟩,⟨Z964,(R u98 Z2148 98),(R u63 Z3232 63),Z4153⟩,⟨Z1215,(R u127 (R u111 Z2424 111) 127),Z3789,Z1215⟩,⟨Z1453,(R (R Z2747 u119 119) u125 125),(R Z3969 u15 15),Z1453⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1538,Z2805,Z3998⟩,⟨Z650,Z1900,(R u63 Z3025 63),Z4095⟩,⟨Z1052,(R u12 Z2227 12),Z3341,Z1052⟩,⟨Z1283,(R u34 (R u18 Z2561 18) 34),Z3849,Z1283⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2883,Z4034⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1983 u47 47),Z3117,Z4118⟩,⟨(R u82 Z1109 82),Z2307,Z3577,(R u82 Z1109 82)⟩,⟨Z1364,(R Z2643 u119 119),Z3883,Z1364⟩⟩,⟨⟨Z343,(R u98 Z1739 98),Z2934,Z4055⟩,⟨(R u82 (R Z916 u66 66) 82),Z2076,Z3177,(R Z4136 u48 48)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2370,Z3716,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u12 Z1404 12),Z2696,(R Z3957 u14 14),(R u12 Z1404 12)⟩⟩,⟨⟨Z504,(R u98 Z1826 98),Z2994,(R Z4073 u32 32)⟩,⟨Z970,(R u98 Z2157 98),(R u63 Z3237 63),Z4157⟩,⟨(R Z1231 u72 72),(R u111 Z2430 111),Z3801,(R Z1231 u72 72)⟩,⟨Z1478,(R (R Z2752 u119 119) u125 125),(R Z3973 u15 15),Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1542,(R u63 Z2815 63),Z4006⟩,⟨Z660,(R u98 Z1936 98),(R u63 Z3035 63),Z4104⟩,⟨Z1059,(R u12 Z2239 12),Z3496,Z1059⟩,⟨(R u18 Z1303 18),(R u98 (R u82 Z2587 82) 98),Z3860,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 (R u1 Z1669 1) 34),Z2901,Z4039⟩,⟨(R u82 (R u65 Z862 65) 82),(R u111 Z1999 111),(R Z3121 u123 123),Z4122⟩,⟨(R u82 Z1119 82),(R u111 Z2315 111),Z3593,(R u82 Z1119 82)⟩,⟨Z1370,Z2652,(R (R Z3940 u14 14) u15 15),Z1370⟩⟩,⟨⟨(R Z350 u72 72),Z1746,Z2948,Z4059⟩,⟨Z948,Z2100,Z3200,(R Z4140 u48 48)⟩,⟨Z1182,Z2377,Z3724,Z1182⟩,⟨Z1427,Z2706,(R Z3961 u15 15),Z1427⟩⟩,⟨⟨(R u12 Z522 12),(R u98 Z1837 98),Z3001,(R Z4077 u32 32)⟩,⟨(R u82 Z1000 82),Z2179,(R u63 Z3245 63),Z4161⟩,⟨Z1251,(R (R Z2487 u80 80) u128 128),Z3809,Z1251⟩,⟨(R (R Z1497 u95 95) u125 125),Z2781,(R Z3977 u15 15),(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1529,Z2789,Z3984⟩,⟨(R Z561 u76 76),Z1867,Z3013,(R Z4085 u48 48)⟩,⟨Z1021,(R u111 Z2197 111),Z3317,Z4166⟩,⟨Z1268,Z2537,Z3830,Z1268⟩⟩,⟨⟨Z139,(R u63 Z1566 63),(R u63 Z2824 63),Z4014⟩,⟨(R Z719 u80 80),(R u98 Z1944 98),Z3092,Z4110⟩,⟨Z1070,Z2266,Z3540,Z1070⟩,⟨(R u82 Z1325 82),Z2619,Z3866,(R u82 Z1325 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u34 (R Z1729 u2 2) 34),(R (R Z2910 u119 119) u128 128),Z4045⟩,⟨(R u82 Z903 82),Z2045,(R u63 Z3128 63),Z4128⟩,⟨Z1151,Z2358,Z3635,Z1151⟩,⟨(R (R Z1392 u95 95) u123 123),Z2680,(R Z3948 u14 14),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z443 65),Z1778,(R Z2962 u123 123),Z4064⟩,⟨Z961,Z2117,(R (R Z3225 u125 125) u128 128),Z4148⟩,⟨Z1210,(R u127 (R u111 Z2418 111) 127),Z3773,Z1210⟩,⟨(R Z1444 u76 76),Z2732,(R (R Z3966 u15 15) u32 32),(R Z1444 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1534,Z2799,Z3992⟩,⟨(R u16 (R u12 Z584 12) 16),Z1888,(R u63 Z3019 63),Z4090⟩,⟨Z1039,Z2211,Z3335,Z1039⟩,⟨Z1277,(R u34 (R u18 Z2551 18) 34),Z3837,Z1277⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1653 u80 80) u95 95),Z2875,Z4021⟩,⟨(R Z723 u80 80),Z1958,Z3111,Z4114⟩,⟨(R u82 Z1103 82),(R Z2300 u47 47),Z3572,(R u82 Z1103 82)⟩,⟨(R u82 Z1334 82),Z2636,Z3880,(R u82 Z1334 82)⟩⟩,⟨⟨(R u8 Z310 8),(R u98 Z1735 98),Z2922,Z4052⟩,⟨(R u82 Z910 82),(R Z2060 u72 72),(R u63 Z3138 63),Z4132⟩,⟨Z1156,Z2367,Z3683,Z1156⟩,⟨Z1398,Z2691,(R Z3954 u14 14),Z1398⟩⟩,⟨⟨(R u65 Z450 65),Z1793,Z2966,(R Z4069 u32 32)⟩,⟨Z965,(R u98 Z2151 98),(R u63 Z3233 63),Z4154⟩,⟨Z1217,(R u127 (R u111 Z2425 111) 127),Z3791,Z1217⟩,⟨Z1455,(R (R Z2748 u119 119) u125 125),(R Z3970 u15 15),Z1455⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1539,(R u63 Z2808 63),(R Z4000 u48 48)⟩,⟨Z652,Z1905,(R u63 Z3029 63),Z4096⟩,⟨Z1053,Z2231,Z3349,Z1053⟩,⟨Z1285,(R u98 (R u82 Z2577 82) 98),Z3854,Z1285⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2884,(R Z4035 u32 32)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1984 u47 47),(R (R Z3118 u123 123) u128 128),Z4119⟩,⟨(R u82 Z1113 82),Z2309,Z3578,(R u82 Z1113 82)⟩,⟨Z1366,(R (R Z2645 u119 119) u123 123),Z3884,Z1366⟩⟩,⟨⟨Z345,(R u98 Z1740 98),Z2935,(R Z4056 u48 48)⟩,⟨Z917,Z2077,Z3188,(R Z4137 u48 48)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2371,Z3719,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1421,Z2697,(R Z3958 u14 14),Z1421⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R u98 Z1827 98),Z2995,(R Z4074 u32 32)⟩,⟨(R u18 Z983 18),(R u98 Z2158 98),(R u63 Z3238 63),Z4158⟩,⟨Z1235,(R u111 Z2462 111),Z3803,Z1235⟩,⟨Z1481,Z2753,(R Z3974 u15 15),Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1546,(R u63 Z2817 63),Z4008⟩,⟨Z666,(R u98 Z1937 98),(R u63 Z3036 63),(R Z4105 u48 48)⟩,⟨Z1063,Z2252,Z3517,Z1063⟩,⟨(R u82 Z1316 82),Z2594,Z3861,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 (R u65 Z1689 65) 98),Z2904,Z4040⟩,⟨(R u82 (R u65 Z864 65) 82),Z2011,(R (R Z3122 u123 123) u128 128),Z4123⟩,⟨(R u82 Z1120 82),Z2320,Z3594,(R u82 Z1120 82)⟩,⟨Z1375,Z2665,(R Z3942 u14 14),Z1375⟩⟩,⟨⟨(R Z351 u72 72),Z1751,Z2958,Z4060⟩,⟨Z950,Z2102,Z3201,Z4142⟩,⟨(R u8 Z1185 8),Z2380,Z3735,(R u8 Z1185 8)⟩,⟨Z1429,Z2721,(R Z3962 u15 15),Z1429⟩⟩,⟨⟨Z550,(R u98 Z1839 98),Z3003,(R Z4078 u32 32)⟩,⟨(R u82 Z1007 82),(R Z2191 u47 47),(R u63 (R Z3247 u47 47) 63),Z4162⟩,⟨Z1260,Z2488,Z3817,Z1260⟩,⟨(R (R Z1499 u95 95) u125 125),Z2782,(R Z3978 u15 15),(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
