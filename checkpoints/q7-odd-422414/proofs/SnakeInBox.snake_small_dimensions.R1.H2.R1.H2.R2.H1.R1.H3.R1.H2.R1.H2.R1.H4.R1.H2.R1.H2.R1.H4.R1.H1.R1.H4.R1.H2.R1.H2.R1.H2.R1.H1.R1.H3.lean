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
private def s2577750 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 828762948696850582) (lf 1859683) (lf 3457393)) (node (lf 100615985488007) (lf 11953940565911115726914) (lf 68727060930637) (lf 14362632278)) (node (lf 56628540153895) (lf 14832738507) (lf 7986798647) (lf 1835203)) (node (lf 91277957943850287122137102) (lf 14832803989) (lf 3449251) (lf 138555109113976))) (node (node (lf 13356032135) (lf 136901614297257) (lf 2007269) (lf 3416479)) (node (lf 120407194837147) (lf 47834057990151) (lf 7449927759) (lf 13087653934)) (node (lf 8486322024707295297670) (lf 113813078204559) (lf 8389615675) (lf 133054732320846)) (node (lf 106114751783085) (lf 118211594469526) (lf 3506479) (lf 106114751783085))) (node (node (lf 1171471) (lf 103366643761306) (lf 127008761233574) (lf 15704752234)) (node (lf 846763051944411276) (lf 5436416071) (lf 64329148555347) (lf 133053121708086)) (node (lf 58827831861259) (lf 132506252353743) (lf 16980484317) (lf 136354072559706)) (node (lf 133603213615283) (lf 104576584825608357357961242) (lf 3244363) (lf 133603213615283))) (node (node (lf 5570453523) (lf 9298023808193998979228) (lf 59930564976683) (lf 1294437)) (node (lf 1400995) (lf 129206509478091) (lf 139104933028083) (lf 14362869846)) (node (lf 4094009387) (lf 120410953375891) (lf 2072825) (lf 16644874360)) (node (lf 12685090997) (lf 139103053766869) (lf 3490139) (lf 12685090997)))) (node (node (node (lf 1597575) (lf 100617260679318) (lf 106994141370980030466244642) (lf 3424627)) (node (lf 819742003734659206) (lf 1679561) (lf 132507057873069) (lf 1876131)) (node (lf 100617059377319) (lf 14027432077) (lf 13872496543863466164280) (lf 15705071722)) (node (lf 97318524477583) (lf 47834326425623) (lf 3383707) (lf 97318524477583))) (node (node (lf 2885902347) (lf 33539064422427) (lf 65427854647335) (lf 3408255)) (node (lf 120409073885339) (lf 127007486189767) (lf 62129722695729) (lf 131953073193006)) (node (lf 12416524455) (lf 114363102445710) (lf 8255266907) (lf 15034138710)) (node (lf 132504104607919) (lf 8120901719) (lf 3408183) (lf 132504104607919))) (node (node (lf 113811198697611) (lf 68723570860077) (lf 66528037642281) (lf 1294371)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 134706483716275) (lf 13087752250)) (node (lf 129204361732267) (lf 1728595) (lf 139104664395965) (lf 15436873830)) (node (lf 133602945163411) (lf 121510733439131) (lf 3457359) (lf 133602945163411))) (node (node (lf 12013723795) (lf 12953559225) (lf 109412288176132714901618730) (lf 16107421808)) (node (lf 1384611) (lf 129207314800843) (lf 139104664576181) (lf 1876160)) (node (lf 11879686315) (lf 8929188018558074372242) (lf 2040049) (lf 133056342933606)) (node (lf 16443154581) (lf 139103322218653) (lf 3309923) (lf 16443154581)))) (node (node (node (lf 1335443) (lf 66524279136297) (lf 8929278099347788546210) (lf 3252619)) (node (lf 963870386419851398) (lf 1876173) (lf 9298240007367613317292) (lf 16107044899)) (node (lf 127004935774343) (lf 1695823) (lf 16712114361) (lf 16644595832)) (node (lf 96768768655502) (lf 103367511432038389123694614) (lf 3309861) (lf 96768768655502))) (node (node (lf 10403045515) (lf 94905178124557991190806554) (lf 108203214782563297027211302) (lf 3539327)) (node (lf 120407194820747) (lf 127008023109831) (lf 13577312605488242360368) (lf 13087719478)) (node (lf 15637815465) (lf 5436465229) (lf 68727329366109) (lf 133055269191766)) (node (lf 32439284441139) (lf 123709622509769) (lf 3391803) (lf 32439284441139))) (node (node (lf 113811198828687) (lf 139101174472891) (lf 132506789404841) (lf 12483543098)) (node (lf 10671571086) (lf 8560262142083443769480) (lf 134156727763122) (lf 126456320278586)) (node (lf 102816082649227) (lf 63228026183699) (lf 1007679) (lf 16644833400)) (node (lf 8929061900174174208146) (lf 120960977551514) (lf 3359063) (lf 8929061900174174208146))) (node (node (lf 14161436819) (lf 614467) (lf 129758144512202) (lf 11678277678)) (node (lf 1482921) (lf 8043708269824413548682) (lf 8121147507) (lf 16241918066)) (node (lf 12685025453) (lf 7852466261) (lf 1974465) (lf 133056611369066)) (node (lf 93696104730989123407855654) (lf 9298154428528259072156) (lf 3457383) (lf 93696104730989123407855654)))) (node (node (node (lf 11208351879) (lf 106115288719541) (lf 958565) (lf 3539321)) (node (lf 50031738707979) (lf 47834058006599) (lf 7584210991) (lf 16644333688)) (node (lf 127005875298439) (lf 100949364644900102929432590) (lf 1121530463204868280) (lf 15369617486)) (node (lf 62125695688749) (lf 972895731106496662) (lf 3359023) (lf 62125695688749))) (node (node (lf 13624369291) (lf 102816351084699) (lf 127558852821158) (lf 1573020)) (node (lf 8043492070650799079562) (lf 7896134315035445444742) (lf 132506789224625) (lf 15033876534)) (node (lf 32438747504683) (lf 123709085573325) (lf 14020088513050138345532) (lf 126458467762266)) (node (lf 102816619602099) (lf 1794139) (lf 3178821) (lf 102816619602099))) (node (node (lf 927837191354310794) (lf 139100906021021) (lf 8855486620552901755048) (lf 13825720398)) (node (lf 352291) (lf 50033081278475) (lf 68727597867123) (lf 138550948364346)) (node (lf 6862972516324592599178) (lf 118211795902611) (lf 909407) (lf 16107044965)) (node (lf 7852204085) (lf 123709890978005) (lf 3490135) (lf 7852204085))) (node (node (lf 5838921751) (lf 1663171) (lf 129207784521898) (lf 1573027)) (node (lf 1876149) (lf 5436448843) (lf 7986896999) (lf 14362894422)) (node (lf 15906218125) (lf 14295916693) (lf 3285391) (lf 136355548954736)) (node (lf 101717107957927) (lf 15101305049) (lf 3457387) (lf 101717107957927))))) (node (node (node (node (lf 1138823) (lf 101167352135846) (lf 63229100089443) (lf 3482023)) (node (lf 118208171532423) (lf 1646787) (lf 68727060930605) (lf 14631067738)) (node (lf 30239724199943) (lf 15906480331) (lf 7986667575) (lf 1876163)) (node (lf 91277957943849737030778894) (lf 16443416725) (lf 3482023) (lf 91277957943849737030778894))) (node (node (lf 13422895238) (lf 136902151184553) (lf 1892455) (lf 3441021)) (node (lf 102814874558611) (lf 56630151012359) (lf 7449927727) (lf 15033810990)) (node (lf 1384489) (lf 114363102478534) (lf 8255332459) (lf 136353267253326)) (node (lf 132503030849709) (lf 1777753) (lf 3522863) (lf 132503030849709))) (node (node (lf 5301985295) (lf 102816283967642) (lf 1908841) (lf 16107405424)) (node (lf 990878240020267148) (lf 5973352521) (lf 111830139851395719213367346) (lf 136351656640566)) (node (lf 90068884532266470469812234) (lf 132506252353737) (lf 16980353213) (lf 138553095848026)) (node (lf 133602810945683) (lf 104576584825608357357895706) (lf 3359055) (lf 133602810945683))) (node (node (lf 10134659219) (lf 4228341815) (lf 109412288176133265261609034) (lf 1876126)) (node (lf 1466531) (lf 129207314784459) (lf 136905641320661) (lf 14631305306)) (node (lf 7315234859) (lf 133605092909203) (lf 2072817) (lf 16913309820)) (node (lf 16443187381) (lf 139103053766861) (lf 3318163) (lf 16443187381)))) (node (node (node (lf 1204363) (lf 1515577) (lf 133606435250403) (lf 3506547)) (node (lf 963857191810515078) (lf 1745097) (lf 139104127639757) (lf 15436374118)) (node (lf 127005338443943) (lf 15906611405) (lf 13872496543863466033208) (lf 16107724912)) (node (lf 96218744414351) (lf 103367511432038939215151174) (lf 3178789) (lf 96218744414351))) (node (node (lf 9597722763) (lf 94905178124558541550665770) (lf 108203214782563847118798918) (lf 3441023)) (node (lf 102815008776339) (lf 127008023060679) (lf 13577312605488510992464) (lf 138550143057966)) (node (lf 11342766217) (lf 113813011087502) (lf 8255266875) (lf 15369683030)) (node (lf 1080961229026328744) (lf 8120901717) (lf 3424567) (lf 1080961229026328744))) (node (node (lf 96217938911367) (lf 106115557187765) (lf 108807751456828358694338600) (lf 1335454)) (node (lf 87421577519247) (lf 14564335817) (lf 133605898215603) (lf 119859250413626)) (node (lf 102815948431499) (lf 50033618231379) (lf 139104127525053) (lf 15705309290)) (node (lf 133603213598867) (lf 120410684874907) (lf 3490127) (lf 133603213598867))) (node (node (lf 14161207443) (lf 12953559217) (lf 130307900334251) (lf 16241639538)) (node (lf 1417379) (lf 120410416439435) (lf 134706483601589) (lf 15436611686)) (node (lf 12684992683) (lf 8929206032956583854226) (lf 2040033) (lf 136354877866086)) (node (lf 1499191) (lf 9298167940976811344076) (lf 3342691) (lf 1499191)))) (node (node (node (lf 1597587) (lf 8120639543) (lf 827491) (lf 3375481)) (node (lf 729145) (lf 1876181) (lf 7584211051) (lf 16107462768)) (node (lf 100617059360903) (lf 43435743043599) (lf 16712016089) (lf 16913031292)) (node (lf 96218677297294) (lf 119311441649815) (lf 3326245) (lf 96218677297294))) (node (node (lf 11476787339) (lf 103916399648939) (lf 128108608413863) (lf 1294492)) (node (lf 120409073901723) (lf 118211393151111) (lf 132507057856689) (lf 113261912113206)) (node (lf 15637881001) (lf 62127843434569) (lf 14020088513050675347548) (lf 136353804124246)) (node (lf 32439284424723) (lf 136904298930391) (lf 3506491) (lf 32439284424723))) (node (node (lf 783713206178758790) (lf 103916399665309) (lf 136904835915977) (lf 1573022)) (node (lf 10671538318) (lf 1663051) (lf 1099011914909499570) (lf 128655343566906)) (node (lf 129205167055019) (lf 102158438002440724053245970) (lf 974959) (lf 16913268860)) (node (lf 1482805) (lf 990912328639266970) (lf 3408215) (lf 1482805))) (node (node (lf 116560313360530) (lf 680003) (lf 129758144512170) (lf 12215148598)) (node (lf 1876137) (lf 8634004080183119200394) (lf 8121147495) (lf 16644571256)) (node (lf 15906250925) (lf 14564368595) (lf 1843393) (lf 136355146301546)) (node (lf 93696104730989123407855638) (lf 6376087639) (lf 3178857) (lf 93696104730989123407855638)))) (node (node (node (lf 13355835527) (lf 136901614297269) (lf 1876195) (lf 3187075)) (node (lf 87421711769747) (lf 56630151028807) (lf 7449960551) (lf 16912769148)) (node (lf 6715398561535624495238) (lf 100949364644899552838074382) (lf 8389615731) (lf 126457662455886)) (node (lf 62125695688745) (lf 118761685926038) (lf 3408175) (lf 62125695688745))) (node (node (lf 13624500363) (lf 846779546229620890) (lf 1044962122311188646) (lf 1597596)) (node (lf 8043618171440365453450) (lf 8486430125394151096454) (lf 16174948529) (lf 126456051843126)) (node (lf 58827831877675) (lf 132505178595533) (lf 16980549869) (lf 128657491050586)) (node (lf 100617462112403) (lf 51133398278171) (lf 3227973) (lf 100617462112403))) (node (node (lf 927837191354310790) (lf 106115557138589) (lf 9150666052578913616040) (lf 14362591318)) (node (lf 417827) (lf 58829979607051) (lf 68727597867093) (lf 1572931)) (node (lf 8633859947400709554314) (lf 133605361361107) (lf 909375) (lf 16108003440)) (node (lf 12416622771) (lf 123709890977997) (lf 3539287) (lf 12416622771))) (node (node (lf 100615985488019) (lf 1728707) (lf 1941613) (lf 1597603)) (node (lf 1026919682631073954) (lf 6241787981) (lf 7986896983) (lf 14630469699)) (node (lf 1433647) (lf 14832836821) (lf 3293443) (lf 138554572243056)) (node (lf 101717107957911) (lf 15101305041) (lf 3506539) (lf 101717107957911))))) (node (node (node (node (lf 1204359) (lf 101167352135830) (lf 106993846205060452603936802) (lf 3539313)) (node (lf 118209782210711) (lf 1679555) (lf 139104396091627) (lf 1835043)) (node (lf 56628540203047) (lf 14832771277) (lf 2039929) (lf 15436636262)) (node (lf 97318524510375) (lf 1761367) (lf 3514795) (lf 97318524510375))) (node (node (lf 2885804043) (lf 1116998273120764072) (lf 57731273482279) (lf 3359103)) (node (lf 102814874558603) (lf 56630687883271) (lf 7449731119) (lf 126455514972206)) (node (lf 3825606697) (lf 936862535504150670) (lf 8255332443) (lf 138552290541646)) (node (lf 106114751783081) (lf 66526426882133) (lf 3277107) (lf 106114751783081))) (node (node (lf 96217938911371) (lf 1548349) (lf 66528037642343) (lf 16644276344)) (node (lf 990895282651873428) (lf 14027399367) (lf 111830139851395719213236274) (lf 138550679928886)) (node (lf 102816082665643) (lf 1080978823360118984) (lf 139104664527069) (lf 1835109)) (node (lf 102816619585683) (lf 104576584825607806998102042) (lf 3408207) (lf 102816619585683))) (node (node (lf 14161191059) (lf 4228341807) (lf 109412288176133265261609002) (lf 15436333158)) (node (lf 1859747) (lf 120410282221707) (lf 136905641320629) (lf 1835200)) (node (lf 4094042157) (lf 133605361344659) (lf 2072801) (lf 128658296356966)) (node (lf 12685058197) (lf 123709890928797) (lf 3514795) (lf 12685058197)))) (node (node (node (lf 1335435) (lf 66524279136309) (lf 8634112179769926238370) (lf 3309941)) (node (lf 963870386419851410) (lf 1876169) (lf 139104127639725) (lf 15704342563)) (node (lf 100616656707719) (lf 14832738445) (lf 13872496543862660726840) (lf 16241942642)) (node (lf 96768768688294) (lf 103367511432038939215151126) (lf 3227941) (lf 96768768688294))) (node (node (lf 11476770955) (lf 94905178124558541550665754) (lf 108203214782563847118798886) (lf 3473791)) (node (lf 120407194820755) (lf 118210990497927) (lf 13577312605488510992432) (lf 102266795671606)) (node (lf 15637749927) (lf 1712209) (lf 8255135803) (lf 126458199326806)) (node (lf 1080969475564863656) (lf 8120901705) (lf 3473719) (lf 1080969475564863656))) (node (node (lf 113810124955783) (lf 106115557187757) (lf 136905372803303) (lf 11678236718)) (node (lf 87421510402190) (lf 15638077641) (lf 134156727894226) (lf 15033909306)) (node (lf 129205167038635) (lf 63228026200147) (lf 1007735) (lf 16107962480)) (node (lf 6863008549520194945170) (lf 120960977617098) (lf 3539279) (lf 6863008549520194945170))) (node (node (lf 12013756563) (lf 12953526449) (lf 130307900137643) (lf 16644292728)) (node (lf 1482915) (lf 129206509461643) (lf 9298262528114529304756) (lf 15705047146)) (node (lf 11611234445) (lf 8929206034056095482002) (lf 2040001) (lf 138553901154406)) (node (lf 31339772796967) (lf 9298167940976811344028) (lf 3359079) (lf 31339772796967)))) (node (node (node (lf 873787397950750854) (lf 8120639541) (lf 860261) (lf 3424633)) (node (lf 1269787) (lf 1026937276964864194) (lf 7584211047) (lf 16241680498)) (node (lf 127005875364007) (lf 100949364644900102929465414) (lf 16712016057) (lf 119860592590926)) (node (lf 1450033) (lf 118211661586583) (lf 3162411) (lf 1450033))) (node (node (lf 13624270987) (lf 103916399648923) (lf 127008828350631) (lf 1335452)) (node (lf 120409073868947) (lf 127007486173319) (lf 16175177905) (lf 117659958689846)) (node (lf 8560118009301034123400) (lf 7583965263) (lf 14020088513050675347516) (lf 138552827412566)) (node (lf 63225878470707) (lf 1117012018962530504) (lf 3522875) (lf 63225878470707))) (node (node (lf 927828394254614662) (lf 103916399599773) (lf 136904835915945) (lf 1294403)) (node (lf 87421510402190) (lf 50033081294923) (lf 133605831098546) (lf 131953878499386)) (node (lf 129204361715851) (lf 120410953392339) (lf 974943) (lf 15436914790)) (node (lf 3825639475) (lf 120410617757850) (lf 3424599) (lf 3825639475))) (node (node (lf 1237015) (lf 811075) (lf 129758144315562) (lf 12483584058)) (node (lf 1482925) (lf 8634058123378647646346) (lf 8121147479) (lf 16913006716)) (node (lf 12684992653) (lf 14832804051) (lf 1135043461647171776) (lf 138554169589866)) (node (lf 93696104730989123407757334) (lf 6376087631) (lf 3359083) (lf 93696104730989123407757334)))) (node (node (node (lf 11208417415) (lf 106115288719529) (lf 1908965) (lf 3375485)) (node (lf 87421711769739) (lf 56630687899719) (lf 7449960527) (lf 100067235512366)) (node (lf 8486285992611741450374) (lf 114912858300615) (lf 8389615723) (lf 128656685744206)) (node (lf 7583703087) (lf 972895731106496662) (lf 3440943) (lf 7583703087))) (node (node (lf 112710479093899) (lf 103366643826858) (lf 1044962122311188646) (lf 1835164)) (node (lf 8043618172539877081226) (lf 8486466154191170060422) (lf 1085497268139327664) (lf 128655075131446)) (node (lf 32438747488267) (lf 123709085573321) (lf 16980549853) (lf 131956025983066)) (node (lf 133602945179827) (lf 50033349713947) (lf 3293509) (lf 133602945179827))) (node (node (lf 5435940877) (lf 106115557073053) (lf 1925227) (lf 14631026778)) (node (lf 811043) (lf 99740291179273090748661770) (lf 68727597867061) (lf 1597632)) (node (lf 8633913990596238000266) (lf 133604958691475) (lf 778303) (lf 16242221170)) (node (lf 12685058227) (lf 139103322218715) (lf 3391835) (lf 12685058227))) (node (node (lf 118208171532435) (lf 1859779) (lf 68727060930667) (lf 13825064995)) (node (lf 1368103) (lf 7315529805) (lf 7986896951) (lf 14631329882)) (node (lf 91277957943850287122169894) (lf 16443449557) (lf 3350935) (lf 136355683172466)) (node (lf 101717107859607) (lf 15101272273) (lf 3375473) (lf 101717107859607))))) (node (node (node (node (lf 1335431) (lf 101167352037526) (lf 106994141352965631956762658) (lf 3391859)) (node (lf 118209782145159) (lf 1745091) (lf 132507057873101) (lf 1835171)) (node (lf 56628540137479) (lf 15906513101) (lf 13872496543863466164312) (lf 15704342595)) (node (lf 97318524510351) (lf 48934106488855) (lf 3547567) (lf 97318524510351))) (node (node (lf 5033287691) (lf 1531963) (lf 57731273252903) (lf 3383707)) (node (lf 120407060603019) (lf 118211393167559) (lf 1974385) (lf 128654538260526)) (node (lf 11879653543) (lf 114363102478478) (lf 8255332411) (lf 119861129461846)) (node (lf 132503030849705) (lf 66526426882121) (lf 3359031) (lf 132503030849705))) (node (node (lf 113810124955787) (lf 68723570860085) (lf 66527500754985) (lf 16912711804)) (node (lf 990895282651873420) (lf 14564270279) (lf 111830139851395168316571698) (lf 12886425658)) (node (lf 96218878664843) (lf 1080987069898653896) (lf 139104664527037) (lf 1876192)) (node (lf 133603213631667) (lf 121510733439179) (lf 3440975) (lf 133603213631667))) (node (node (lf 10403111059) (lf 4228309039) (lf 109412288176133265261412394) (lf 15704768618)) (node (lf 10773348927599370633250) (lf 129206375243915) (lf 139104664576213) (lf 1572965)) (node (lf 90673421238059478307651596) (lf 8043744303020015894674) (lf 2072769) (lf 131956831289446)) (node (lf 16443220149) (lf 123709890863261) (lf 3162467) (lf 16443220149)))) (node (node (node (lf 1597579) (lf 3825655849) (lf 8929260084949279064226) (lf 3342709)) (node (lf 963870385950048390) (lf 1745101) (lf 9298226494919463764140) (lf 15704809578)) (node (lf 127005875314855) (lf 15906480269) (lf 16712114393) (lf 16643981379)) (node (lf 96768768688270) (lf 103367511432038939215052822) (lf 3260709) (lf 96768768688270))) (node (node (lf 13624254603) (lf 94905178124558541550600218) (lf 108203214782563847118569510) (lf 3506559)) (node (lf 102815008776331) (lf 127007083520135) (lf 13577312605488510795824) (lf 12886392886)) (node (lf 12416589993) (lf 62127843434573) (lf 2072701) (lf 131955757547606)) (node (lf 1466419) (lf 123709622509781) (lf 3522871) (lf 1466419))) (node (node (lf 113811198697607) (lf 106115557187741) (lf 132506789404873) (lf 12215107638)) (node (lf 10671571094) (lf 15638143177) (lf 134156727894194) (lf 15369453626)) (node (lf 129204227498123) (lf 63228026216531) (lf 1007711) (lf 16242180210)) (node (lf 8929043885775664726162) (lf 120960977617050) (lf 3293523) (lf 8929043885775664726162))) (node (node (lf 14161240211) (lf 106115490054320) (lf 129207851638955) (lf 16912728188)) (node (lf 1417385) (lf 129207314768011) (lf 9298276040562678857908) (lf 16107700336)) (node (lf 15906218155) (lf 1744981) (lf 1974497) (lf 131957099724906)) (node (lf 30239992635415) (lf 9298167940976811278492) (lf 3424615) (lf 30239992635415)))) (node (node (node (lf 10134610055) (lf 8120639529) (lf 893029) (lf 3449251)) (node (lf 50031738707987) (lf 1630279) (lf 7584211023) (lf 16643981347)) (node (lf 127005338427527) (lf 100949364644900102929465358) (lf 136904835801273) (lf 15034073166)) (node (lf 3288719405) (lf 118761685926086) (lf 3457325) (lf 3288719405))) (node (node (lf 11476885643) (lf 103916399583387) (lf 127558852821190) (lf 12215091254)) (node (lf 120409073868939) (lf 127008023044231) (lf 16175145137) (lf 119858981978166)) (node (lf 1400875) (lf 7583965257) (lf 14020088513050675216444) (lf 15034171482)) (node (lf 92487031319405306755432466) (lf 1117015867454554312) (lf 3547567) (lf 92487031319405306755432466))) (node (node (lf 927837190347636870) (lf 139100906021037) (lf 9150666052579048063176) (lf 1597598)) (node (lf 319523) (lf 58829979639883) (lf 2007157) (lf 133053390143546)) (node (lf 129205167022219) (lf 133605092925651) (lf 974911) (lf 15705350250)) (node (lf 4094107701) (lf 1810525) (lf 3473751) (lf 4094107701))) (node (node (lf 3691175955) (lf 1630403) (lf 1062978719843958954) (lf 1572899)) (node (lf 1876141) (lf 1679437) (lf 8121147447) (lf 13826023502)) (node (lf 15906349229) (lf 16443416787) (lf 3162371) (lf 133057014022256)) (node (lf 93696104730988573316399126) (lf 6376054863) (lf 3391851) (lf 93696104730988573316399126)))) (node (node (node (lf 13355901063) (lf 136902151184567) (lf 1941733) (lf 3391869)) (node (lf 102815008792731) (lf 56630687948871) (lf 7449960495) (lf 12886327342)) (node (lf 8486322021408760414342) (lf 114912858267791) (lf 8389615707) (lf 131955220676686)) (node (lf 7583703081) (lf 118761685827734) (lf 3457327) (lf 7583703081))) (node (node (lf 112161729912970) (lf 103366643826842) (lf 127558852591782) (lf 15436316774)) (node (lf 121508719730843) (lf 1646665) (lf 1990771) (lf 131953610063926)) (node (lf 58827831894059) (lf 132505178595529) (lf 16980549821) (lf 133055537627226)) (node (lf 102816485367955) (lf 104576584825608357357961290) (lf 3342661) (lf 102816485367955))) (node (node (lf 1204243) (lf 9298023808194401697964) (lf 59930565173291) (lf 1835166)) (node (lf 1368227) (lf 99740291233316286277107722) (lf 112434676543674628493180980) (lf 13825998926)) (node (lf 1417261) (lf 133605361377491) (lf 14093861976347205419070) (lf 16643981413)) (node (lf 16443154611) (lf 123709890977949) (lf 3473755) (lf 16443154611))) (node (node (lf 118209782145171) (lf 696393) (lf 68726792478765) (lf 13825761358)) (node (lf 30239724216359) (lf 14027432139) (lf 7986798679) (lf 1835075)) (node (lf 91277957943850287122169870) (lf 16443482325) (lf 3416479) (lf 138554706460786)) (node (lf 100617327796375) (lf 123709823844560) (lf 3441009) (lf 100617327796375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7a3c1c19d0d45 0x125c38d4785833a 0x3742164787892a 0xb2c14a40d781ae) (w 0xcac16283268f13 0x10ae279842a8f17 0x1a963b384990d49 0x1a9424a84a30d51)) (q (w 0x1e3631385ec8d4b 0x17bc3c7c6170b39 0x1d2422287508f23 0x1e5630b86148f27) (w 0x1e5e30a86170bfd 0x102c21b47998962 0x1e7631385988f37 0x1e7e22284f30a0d))) (q (q (w 0x1e862c486250abd 0x142a3d1c6270c25 0x189230ac5810c2a 0x160c2f847a58c4e) (w 0x184a3d4c4310f4f 0x1eae2af87a58f4a 0x1eb62c486130a11 0xf323d1c7a30b4d)) (q (w 0x4b422d47af85d2 0x1ece00b83288f63 0xca43c4c2ff0f11 0x1ede31385fc8f6b) (w 0x54c0c947b98c4a 0x1ef6082817c8f77 0x8123ccc7990f3d 0x1e742fe47bf838e)))) (q (q (q (w 0x18be317855e8f3b 0x34c3e0c06701a1 0x9e413e84708f87 0x1f1e132869e8f8b) (w 0x159c3e4c5650dc9 0x13cc27a872c8f97 0x124c24d87668f9b 0x1dac27f87328f9f)) (q (w 0x2b41e747cd8f9a 0x1ca41f987368fa3 0x13d428186c28fa7 0x1ccc27b86b48fab) (w 0x1ed419547d58faa 0x13cc27b86ba8f6b 0x1b0c280876a8faf 0x4cc10147d78fae))) (q (q (w 0x5fa3ecc10f087e 0x45c21f47db827e 0x38c0e580148fbb 0x1f8604280d48fbf) (w 0x14d23f1c1e309dd 0x12b23f2c4dd048e 0xe7a224c19b0892 0x17b2165c2c50596)) (q (w 0x76c0e645ed8f6e 0x1b941ee86f48fcf 0xdcc3c447e98dc6 0x1fb608a84388fd7) (w 0x1a7c35786eb089a 0x8fa3f7c6f30dde 0x14406847f184b2 0x1be434080148fe7))))) (q (q (q (q (w 0x1fde02280148feb 0x1fe634e86b10ce6 0x1a6c38987f70d55 0x172630185c88ff7) (w 0x16842e5c5e50b95 0x1ffe2c085aa8ffb 0x1942400c3f30cb9 0x147c36c480384c6)) (q (w 0x16142d948058d96 0x16c631085b08b0b 0x522c2c5850bc1 0x522d9c6fd0d06) (w 0x52341c69b0e26 0x52403c6dd0cf2 0x52343c6870e02 0x16fa33ac6c90cea))) (q (q (w 0x1b262c982810afa 0x157a404c2b10645 0x160c2cf462b8c56 0x1a1c02387169017) (w 0x203e1fb8728901b 0x204638b80510d45 0x1b7c409c3390529 0xfdc32d48158dd2)) (q (w 0x1a2400a48178cb2 0x2b405880148d13 0x1be434087271033 0xf32393c3f507ee) (w 0x169a40dc27904f6 0x185c2ea481d8c4e 0x207e31385d08bab 0x161c30248218c26)))) (q (q (q (w 0x13dc35948238962 0x140c35746b38e46 0x19cc00a48258dc2 0x180c31646738d62) (w 0x6042cfc55f0b3e 0x20a62c385a2904f 0x454104482b8302 0xf8e1f18294905b)) (q (w 0x1d42417c6210c3d 0xa52418c72909ea 0x11c068483387b2 0x3ea41bc0af106b) (w 0x1d8c34d86ab0342 0x20ee028818e9073 0x169241ec51b0a6d 0x6de2c781b70af2))) (q (q (w 0x15e641c81a50d55 0x163e395868101f5 0x3ea2d2c5b90501 0x19b2340c7630d36) (w 0x19b234dc65b09ea 0x1962355c64f09ee 0x164a395c669092e 0x64a2bec0e70afa)) (q (w 0x17441c745938092 0x20e617583d08ba3 0x90241fc04501a1 0x10842674841816e) (w 0x8fc01b823c9087 0x211e0198242908b 0x1a1a424c0b301a9 0xe6a425c6a302a2)))))) (q (q (q (q (q (w 0x11c403484d86c2 0x37c0718208909f 0x2bc05585b290a3 0x11406a48538166) (w 0x213c36f4855815e 0x9dc13d83a0909f 0x2166133869e90af 0x216e05780ab100d)) (q (w 0x35242ec15308e9 0x13c4378485f80a2 0x13dc37948618de6 0x13dc3a848638d5e) (w 0x13ec37848658d72 0x138426748678dc2 0x34403e87f689c3 0x102c23947f7819e))) (q (q (w 0x21ae05680ce90d3 0x1772436c6270b85 0x102c26a45dd8c42 0x16042f7842e90df) (w 0x42c228843e90e3 0x10bc3d385d690e7 0x1241944875871e 0x1e3e3c785aa90ef)) (q (w 0xaf243cc1f50302 0x99432842bd84ee 0x200432d487b8c9a 0x21f608a843e9003) (w 0x1ce243fc1150325 0x1942440c769069e 0x146c290866b038e 0x111437748838cde)))) (q (q (q (w 0x22162b5856f0de6 0x221e371834f0de1 0x1a7c444c4a50dbd 0x9dc13e84409117) (w 0x223e222842e911b 0x19c633886a10029 0x1b8405683f30dc5 0x52350c727109e)) (q (w 0x52393c85710a2 0x199a33fc6f70cfe 0x1332428c66b0806 0x472448c41b0842) (w 0x12543b7489381be 0x6e411e48958936 0x160c30048978496 0x1dbc24f86a88c03))) (q (q (w 0x126424986a68d53 0x127c3a546a78d52 0x5dc23a46a98d46 0xa3c1a3489982d6) (w 0x189c2fa489b8516 0x143244fc613113b 0x228625587978f2e 0x18f2451c3a90ea1)) (q (w 0x229e06888a58142 0x1822454c79d0959 0x41439c46098c2e 0x18842d448ab8d6e) (w 0x184c28645a98c0e 0x20c03e8014915b 0x123e20f848e915f 0x156423e84451141))))) (q (q (q (q (w 0x76c0f0823e9143 0x1c5c1fa87369163 0x15de30d85769167 0x22d607380010b16) (w 0x181a406c04d1019 0x16a40f946078c42 0x16a62ae854f0986 0x1d4245bc07b019d)) (q (w 0x22ee35c88b98426 0x5245ec2c50579 0x188a45fc08100f6 0x28406846158c2a) (w 0x16242fa84648c47 0x230600f83288beb 0x1a1a461c4d90989 0x1e8c28648c5815a))) (q (q (w 0x22f419347a383ea 0x5a40ae48bd8656 0x2326310859a918f 0x16d219fc33f0529) (w 0x41421845878b0e 0x39420d840e8863 0x16d602680d2881f 0x1b32465c5830b59)) (q (w 0x23360d781b50486 0x233e01b803908f1 0x11e2468c2e90655 0x33a469c033006a) (w 0x235e1ea88d580d6 0x1c5a46cc80f0e2d 0x236e40787d305d2 0x11ca46ec4450a19)))) (q (q (q (w 0x1edc2e148df890a 0x1e5e3cb84b08b87 0x1ede01b803301a1 0xf8a470c23f02b1) (w 0xf8e1e683e187c2 0x238e05a836107a9 0xf3a472c1a90cd1 0x180c2fc48e7816a)) (q (w 0x5ac0b8818e8bf3 0x23ae093818e91d3 0x17da465c8cb0be1 0x7406948ed8c42) (w 0x23c62c3822a91df 0x17da3cec79d02fd 0xc4440648c99192 0x1f4067480d9166))) (q (q (w 0x23d605586cc91e7 0x23de13c827b07a9 0x19c247cc095019d 0xf5247dc04d00a2) (w 0x14434f48fd85d2 0x11f429c48ff8ca6 0x1bc05888069203 0x11e2481c3cd07a2)) (q (w 0x1c4207826111c2 0xf541b280ef01e2 0x11c350884f1126 0xcf4154832700a2) (w 0xf641ed83dd052a 0x1b74010890307be 0x194c37286790dd2 0x1b8c1fb86df05d2))))))) (q (q (q (q (q (q (w 0x240a350c6e107e6 0x13419e83391066 0xba4350832b0646 0x194c37286e90dba) (w 0xfcc37183f70dbe 0xcf419146a18dc2 0x240c1ec83db052a 0x194c37286e90dba)) (q (w 0xfcc37183f70dbe 0x13447748338dc2 0xfdc36f86531066 0x1ac42748338dc2) (w 0xf6c14a878b019e 0x20641e883d507b2 0x1ba436e88330042 0x1b7c32986e50cf2))) (q (q (w 0x1b841f986e307ee 0x100421b86ea9067 0x12b42318443110a 0x16242bf85fd0bee) (w 0x1e140c085990b36 0x10402888ff0642 0x194c2ae85590a9e 0xb4c37083f70dbe)) (q (w 0x1bd42b786ef08fa 0x3422bfc6e50aca 0x1b742bf88ef1032 0x1bb432980fd0cf2) (w 0xfcc37188330d42 0x84c379457f8dc2 0x166e06986528b33 0x194a2fbc19d0ddd)))) (q (q (q (w 0x206406746a1810a 0x194c37180851067 0x1b7436f88e187ea 0x5247fc57f0cf2) (w 0xe7a482c03900de 0xe82153c3b1054e 0x34c0678321120a 0x23fc3508653120b)) (q (w 0x23fe2bf86790dba 0xe841b980190f69 0x742bf8021073e 0x241e37486dd11fe) (w 0x1b8c484c3cb01a9 0x1b7a485c3f50ca6 0x841d0890b120e 0x15fc47f8019003a))) (q (q (w 0x6400e859a91ff 0x242e1af83d4920f 0x2382486c47d095d 0x241c2bf86790dba) (w 0x17be30b85ee91c3 0x33a30bc8a90301 0x243e2bf88a9810a 0x244644981290409)) (q (w 0x1b7c427805100da 0x1e442174913810a 0x243c48980d28f23 0x1b7c48383a10562) (w 0x243e2bf808511c2 0x243c037884f01a5 0x15fc04288e1120e 0x2456158832a9227))))) (q (q (q (q (w 0x81409488090239 0x1441ac8071102a 0x243c48980d5109e 0x1b7404286e5054e) (w 0x241c47f857f0cf2 0x205208ec8e10dbe 0x205636f86dd067a 0x194a470c3db0529)) (q (w 0xdc068411d823a 0x49c483c18f11ff 0xe5c1588121023e 0x1b7403e88af109e) (w 0xc4440a83af0cf2 0x243c1cd857e921f 0x194c2bf83af023a 0xe62487c311102a))) (q (q (w 0xebc487801d0042 0x243e188857f102a 0x244e00e80210741 0xe6c48bc37b0529) (w 0x1b9248cc3050596 0x144193490f921e 0x48448ec6531237 0x202408e8679123f)) (q (w 0xc92490c57f121e 0x2484491c0190042 0x20641ea490f921e 0xfd432986e31226) (w 0x19e436e890f0dbe 0x134427490f8afe 0xe54069484f8dbe 0x1b7c329884f0656)))) (q (q (q (w 0xd541ac86e307ea 0x247a490c90f0afe 0x1b7c40a88091246 0x248408e857f0cf2) (w 0x248e40c87f6923f 0x84c3c2804310f1 0x14641a186f30dde 0xe7c27682d100ea)) (q (w 0x3c4094812d0256 0x1a7c090811b0556 0xf7414a83b11246 0x15642aa890307b6) (w 0x19e437486dd0aba 0x248408e86af01fa 0xfd4371835f0ca6 0x4ae2bf890f123e))) (q (q (w 0x142c26c85650de9 0x7c42d385890c26 0xf4405986c7036a 0x1bcc14a821307b6) (w 0x15541d183b30762 0x3f437486dd0aba 0x194c490811d0d5e 0xfd4371835f0de2)) (q (w 0xe7c2bf890f123e 0x15fc095801d0042 0x22bc069412b8dca 0x19e436e818f0076) (w 0x49c329812b0afe 0x19e41588121023e 0xb46010811d0afe 0x19e401088190199)))))) (q (q (q (q (q (w 0x23ac08f40cd8dba 0xf641e743438242 0xb941a182ab052a 0x3341ca88af0076) (w 0x194c37286e31032 0x1b7416886df07ea 0x4742bf86790dd2 0xe6a066c0210256)) (q (w 0xc8415d82d1858e 0x8401a801506c2 0xa5418087d089db 0x13b4155839b075e) (w 0x1b9437188af06c2 0x1b7c00a83f50ca6 0x840668321006a 0x15fc33c86e90dba))) (q (q (w 0x1f432940cd8256 0x15fc276c3610742 0x104421b4879819a 0xd8c1ac829505c2) (w 0x22bc08d83a1025a 0xfd436f865300a2 0x47437488790dc6 0x4ac01a8015019a)) (q (w 0x21e62bf86dd0cf2 0x1b9432988af054d 0x19e436e83b905e2 0xa9e144812b0afe) (w 0x21e415384ed0dc5 0xd400a80cd0afe 0xa9e36e86790256 0x1fda276c0510ca5)))) (q (q (q (w 0x1b7c1fa86e3015a 0xa9c090865300a2 0x19e436e8035002a 0x486095811d0afe) (w 0xe62153c0ad01a9 0xca440a8359075e 0x1b8c1fa86df0dca 0x3342bf88af054e)) (q (w 0x1b7433c80150242 0x13643d647f78ca6 0x15940fa86f50b4e 0x110c22986f30426) (w 0x15742aa8343086e 0x35403a86af01fa 0xd7c20886f10072 0x48401d8653072e))) (q (q (w 0x1b941d880cd023a 0x1b7437486790afe 0x4ac1fa86e305de 0xcf437247ad8fee) (w 0x3343d686df0652 0x3d40d647ad8242 0x4b42b5845a90f3 0xe5c1ab8411086e)) (q (w 0x20541a083af0686 0x1b74188832905da 0x4742bf86790dd2 0x1eb401d8121019a) (w 0x47609587f70dca 0xa541aa83af072d 0x1b741fa86e305ca 0x1eb4066857f0dd2))))) (q (q (q (q (w 0x48609587f70dca 0x476090811d0dbd 0x1b7448987eb073d 0x334095857f0dd2) (w 0x12b2090c11d003a 0xb960be842d08be 0x6406681210651 0x242448940cd823a)) (q (w 0x7400c812b0afe 0xfd43718653023a 0xa52066c0cd0dbe 0x1aba08ec3af0762) (w 0x4861058213040e 0x5f2095c2b30741 0x4741cc43438f1e 0x15fe1ef86388733))) (q (q (w 0xfcc02688330dc5 0x19e436e86e10ca6 0x134482478f8b36 0x19e436e878f0ca6) (w 0x3bc112478f8b36 0xe841e580ce8f5b 0x1b841fa86e30ca6 0x1fae3c786df07ee)) (q (w 0x1b743f5801b1065 0x1b8c329859b0cf2 0x166e3c786df07ea 0x194c3c7c0a10c71) (w 0x1fde2cd83d10fd7 0xd64419c8150645 0x1b84372832b109e 0xfd436f859b07e6)))) (q (q (q (w 0xe843fb86e30ca6 0x1fdc37183f30dc2 0x1fde1ba829486b3 0x1b7418283a10596) (w 0x1b7c19183590dd2 0xf2406742cb8b36 0x1b9437183db0732 0x1b7416583f50ca6)) (q (w 0x20ca165c3590dd2 0xfcc36f86e307b2 0xb2c37086e507ee 0x1b8a165c59b06b2) (w 0x1fac37143598afe 0xe641ac83d08733 0x18621acc59b0dc6 0x1abc28681051056))) (q (q (w 0xe8c03682090242 0x213c3c283ff019e 0xc9c37986ef0082 0x15542b5856f110a) (w 0x1a7c066855d0ab2 0x202437586531236 0xfcc37083f50dbe 0x33a090c59b06b2)) (q (w 0x213c1fc839b00de 0x1b84329812107ea 0x33a090c35907e6 0xe66104835980da) (w 0x486329812101a5 0xb2c18fc31f01a5 0x1b8a3f5c6df0242 0xf443f583f50f1e)))))))) (q (q (q (q (q (q (q (w 0x166c3f583f50dc6 0xc7c329459b8ca6 0xf6437183f50dbe 0xb142cd8305052a) (w 0xb2c37486dd0242 0x6bc12141218dca 0x1bac20186ec8597 0x166e2bf86e4863f)) (q (w 0x194a3f5c8af0ca5 0x344329482b8162 0x166c41583d1006a 0x48433c86dd0fd6) (w 0x34401c83268fd7 0x10bc46581f49057 0x16742f882e49067 0x16242c085830bfa))) (q (q (w 0x7d42d385ab0b5a 0x15642aa8213088a 0x1b7a172c1050aba 0x19e436e88af1056) (w 0x194c03e83f5109e 0x160609087eb0dc6 0x160e195803901a1 0x213c33c86dd115e)) (q (w 0x1b7c090865300fa 0x16263f586e307ea 0x155425885ed085d 0x15ac37245a78ab2) (w 0xb960ce82e48b57 0x1a7c2f6c8ff0325 0x3342d586f305ca 0x194c427812100ea)))) (q (q (q (w 0xfd436f83410dde 0x5540c942e58dca 0x41444285a68be3 0x1bb42f8869f0f0a) (w 0xa5c15886eb05ca 0xcb41a086ef0b12 0x1f442786af0b02 0x1b943298085115e)) (q (w 0x1fac37183f50dbe 0x48406686790dba 0x118c44f850c85cb 0x110421f84010886) (w 0x84c23e88a10dd6 0x159437986f50752 0xcb41a086ef0ad6 0x15642aa854f0652))) (q (q (w 0x1bb416986e5019a 0xbac45f86af05d2 0x7c06583f70dbe 0x1b841f986e31032) (w 0x1b7433c82e50ca6 0x17e423340cd8242 0x15fe2bf83ce8b03 0xfcc37186e5019a)) (q (w 0x3422c4c2e50dc2 0x1624035884f019a 0xb9432986e107ee 0x1e3c1e840cd8242) (w 0x1b841f980cd0dc6 0xc922c4c2e50ca6 0xc9640c80cb003e 0xf54035884f01a1))))) (q (q (q (q (w 0x16241ec8815064a 0x1b9409086790dba 0x1b8c1fb86df0ca6 0x33417286e107e6) (w 0x48619e8812819b 0xcaa172c79d095d 0xd04191432580a2 0x168e41185a28b13)) (q (w 0x8222d3c1291125 0x33c03686799222 0x15dc2dc478f80f6 0x22d22bbc2810002) (w 0x13ba0d9c1b10366 0x522a4c54903ce 0x18d400a40e981d2 0x18d60e382088b73))) (q (q (w 0x90a3f5c06701a5 0x1b240734813838e 0x15741a181f68d93 0xd0e08285550ab2) (w 0xae2206c41b0819 0xa3c1f74815858e 0xd7c1cd43ed87da 0x20661bf84cc87df)) (q (w 0xe82411c35b079e 0x6dc07342d185a2 0xf5418083ce836f 0x227e0e384d4910b) (w 0x142a450c435081d 0x13643d2c55f0f4a 0x177431448af89e2 0x15da45fc55f077e)))) (q (q (q (w 0x10fa16ac2d505b2 0x8fa16cc2cd058a 0x11bc12148cb8166 0x118a47fc0b307aa) (w 0x240e28e849308fa 0x24160ef81e70479 0x64a484c2b10741 0x159413048eb91d6)) (q (w 0xc4193490f8ae6 0x122c23849118072 0x247e0e384ce9227 0x10e2490c1571025) (w 0x18a42af492388a2 0x174631385d0924b 0x157c30f86210c51 0xa02310c5330c3f))) (q (q (w 0x187429a45bf8b7e 0x124408889228c53 0x8421c411181f6 0x1a8c2b9869e9247) (w 0x24a602380d4924f 0x1f7a2ecc5e50bb1 0x161c318492b82ae 0x24be2af8231125b)) (q (w 0x18c42d7c5b70b5d 0x3422dbc55f03e6 0x84c2db4931806a 0x7c1cd493380f2) (w 0xaec1cb4935872e 0xcd42554937926a 0x157c31286270bfa 0x189e00e88928c4b)))))) (q (q (q (q (q (w 0x189a49cc203040a 0x189e101820501e2 0x10aa3dcc7b90abd 0x4bc103442b888a) (w 0x24f610e82029277 0x133a49fc10f0871 0xa024a0c4e5037a 0x8415c45bb8b76)) (q (w 0x11024a1c4370872 0x1ec42204945856a 0x79c11f47b1886e 0xb8c1ed83cc928f) (w 0x1166096845887b7 0xa024a4c07501a5 0x100426642818b7a 0x13540ef84ee8b7b))) (q (q (w 0x1594351494b899a 0x17862f285e0929b 0x157a2f2c0b707a9 0xec178492d925a) (w 0x8b24a7c47308e2 0x2541e0422d925a 0x2546127823e925b 0xe5a4a9c29f0629)) (q (w 0xc406949558562 0x2566410838a92af 0x2282207c27d081d 0x39420648a184ee) (w 0x74607181d0881b 0xd9a08dc0df0235 0x394208436784f6 0xae613b82b88823)))) (q (q (q (w 0xdaa0e7c0e3039d 0x3840ac436b84f6 0x576070815c82b3 0xbc20adc0e102b5) (w 0x9ec1b442f184f2 0xdb613d836c86d3 0xaea08fc0df023d 0x38c0e642bb84ee)) (q (w 0x1f8e21087e2839b 0xbd2277c42109dd 0x9e417942f584f2 0x1e2613c878885e7) (w 0x116a22bc41d08ad 0x107c248445b883a 0x1f9e07187e68923 0x23ea406c80d0cbd))) (q (q (w 0x38446348fb808e 0x205613b8814918f 0x137a2a4c37f0a91 0x14843f244198832) (w 0xb7e13882de89bf 0x50a16ec27105b9 0x105422540d981b2 0xd4e13983528287)) (q (w 0x1012203c0dd080d 0x374204440581ba 0x1026408865e81bb 0x246220ac0450be1) (w 0x13f42d4444b90ae 0x17c6023882a8b53 0x24ca16ac27105a9 0x1c08847e58a06))))) (q (q (q (q (w 0x62bd80008223 0x39a2bdc58b01cd 0x1644073458b8b1a 0x59e2cb816681cf) (w 0x157a2c6c6310abd 0x180c0b3455f8c5a 0x164630d85e682cf 0x162a2cac61b0b29)) (q (w 0x18442dd458b8c22 0x16ee2f185ce8b2f 0xa02000c5e30001 0x37c00a42818bc6) (w 0x3b6076801481bf 0x52072c0e50029 0x38c00a40e181c2 0x3ae075801481c7))) (q (q (w 0x522e7c64b0029 0x1a5400a45e38d16 0x180e34980148bcf 0x52308c6990029) (w 0x1c07d40158d1e 0x3600680fa800f 0x3ea008c01101f5 0x9d420340fb8cf6)) (q (w 0x101613a8404880f 0x101a06ec27501b9 0x104c20242758826 0x37620980dc880b) (w 0x1032203c7030d11 0x106c208461b84fa 0x152621085488823 0x3ea072c27d01c9)))) (q (q (q (w 0x203c20440fb8e06 0x173e32b85ce8813 0x179a2f1c7050bc5 0x1c2c30145e78e1a) (w 0x16e631d85b88c07 0x52308c7110c21 0x126422440158e12 0x44620f81108893)) (q (w 0x18b627f89590f3d 0xd9a318c1190399 0x192e03880e3056e 0x19ee24d82d712a5) (w 0x822344c1fb0fcd 0x1c071468b8032 0xb0c364468f801a 0x1a4e00b808e8587))) (q (q (w 0x56a34ac03702b5 0x1a66121823f02d6 0xe32381c7b9095d 0x2062386c50b1042) (w 0xddc26a47e786ea 0xa642bb480f899e 0x1ec07248118542 0xd242de48198102)) (q (w 0x208603883668b7b 0x31c03181e500e5 0x56a0f2c0cf0186 0x90c126882b8066) (w 0x81248cc0d1047e 0x1c0a499c1c900f6 0xd8c1d0470388fa 0x256615b83a092a7))))))) (q (q (q (q (q (q (w 0x1422386c0790e19 0x5bc248495b8426 0x37a4afc47912bb 0x84c38649618032) (w 0xa8414c82d48e1b 0xb5604080d28543 0x1b2624184810d91 0x12aa4b1c21d1125)) (q (w 0x6c1d049658f72 0x127416b88be92cf 0x25a61a483be917f 0x25ae27885250c5d) (w 0xe7c1cb806b06d5 0x25be205894a92db 0x10624b8c40b08e1 0x13320ecc50d03b2))) (q (q (w 0x141a4b9c4e706ae 0x13a426741d983b2 0x121c171847092eb 0xc5401382de92ef) (w 0x21c4ac40278632 0xc56155839685bf 0xf424acc0b3019d 0x25ee05b897985de)) (q (w 0x10e24bec4d7099d 0x9024bfc4410592 0x1f8c313498184a2 0x79c277462789de) (w 0x25c4180894e9307 0xadc1cf49858816 0x26260ee81ce930f 0x9024c5c2430482)))) (q (q (q (w 0x263e0ab898d814a 0xd9a4b4c2d312d1 0x12424c8c2f10016 0x264e23c8471029a) (w 0x12aa4cac5730d45 0x25b24cbc32f0902 0xf424b6c28b0556 0x71c101499985e6)) (q (w 0x25f6200897c9337 0x11c423c830b12b9 0x2676041898692bb 0xe7a4cfc083073d) (w 0x8408d49a1855a 0x7424d1c439086e 0x2696104820703b6 0x1e224d3c0810232))) (q (q (w 0x121c238478986e6 0x26ae24582949353 0x73a489c2e31225 0x26b611e824100da) (w 0xa524d7c1c50411 0x71c11f4305860a 0x133441084ce9363 0x26ce0e389389043)) (q (w 0x10da4dac0030111 0x5bc0ac49b78562 0xacc3d9839e9373 0xdfc1bb87ae8f67) (w 0x26ee034823e86ef 0x11e44dec033064d 0xb844d449bf85da 0x270626c883c9353))))) (q (q (q (q (w 0x111e22381010859 0xc9a4e1c443087d 0x1fc1cd49c585da 0xb8419149c786c6) (w 0xcfe19d833e9393 0x90a4e5c3630735 0xc043fb49cd8396 0xa06140860c8fef)) (q (w 0x2552306c37306d5 0x273e158839f00d6 0x274603780671211 0x274e21b82cf0f61) (w 0xa52305c5d90c15 0xd3c1c649d5860e 0x27661a7838a93af 0x8fa4edc4450961))) (q (q (w 0x6bc10149dd8fbe 0x17ee2e585fa93bf 0x1e62117c587045d 0x185441e4799888a) (w 0x1b2230ac55709b2 0x1ec241ec4dd09b6 0x3d424849e18816 0x37a29dc53b09de)) (q (w 0x10324f1c01d00d6 0x10360a98191022e 0xe7a4f2c08301a9 0x26c33942b38566) (w 0x1ae24f4c03113cf 0x33a4f5c6af0ae6 0x54c12149ed802e 0x27c6436831893df)))) (q (q (q (w 0x24324f9c40b08f1 0x2744f3490d8926 0x27d60ab824293cf 0xc9a480c51d1201) (w 0x94c00649f78092 0x11bc0c949f984aa 0xa524fdc1170882 0xf524fec3e707ca)) (q (w 0x77412149ff8166 0x902501c2411403 0xd8c4844a058152 0xdf41b984cc940f) (w 0xcaa505c40b1413 0x47c0c94a0d8092 0x12fc450411f91d6 0x23861bd88e09143))) (q (q (w 0x231e0c888c70325 0x283e1e8806f0799 0x141a508c10b0871 0x27c06847958f2a) (w 0x285602883289427 0x8f250bc2ff05e9 0xc0c1784a198382 0x287623c8a1b88e6)) (q (w 0x8fa0ecc28103b1 0x102c4af42818396 0x1394267495f92e2 0x6c1cf4a1f8382) (w 0x16f62de89029443 0x8f2511c10b0319 0xfa512c24100da 0x289e06180c502ea)))))) (q (q (q (q (q (w 0x1d3a4ebc4fb13ad 0x148428d86cd038e 0x162e2c585c09453 0x28ae1cb89e3073d) (w 0x110422180fd0f45 0x5c07147a3886e 0x168c0c04a2d80d2 0x243409f879c8b47)) (q (w 0xa541bd83ce8f3b 0x21ae03e886a945f 0x14420486871166 0x197c0bd80450096) (w 0xa9e03e82a68813 0x34432f88a51165 0x982518c65f0812 0x18341cf4a3383ba))) (q (q (w 0x28de0418686946b 0x2cc47a80af0fa6 0x1b3432f80d301a2 0x28e603480e291eb) (w 0xc1247ac40911e9 0xc161ea83d106ea 0x197c34380b101a1 0x236c4634a3b8812)) (q (w 0x20c00f801d064a 0x28ea46dc65f0006 0x23d411388db0f82 0x1f06204865f1462) (w 0x135426681df0399 0x197c3e080d29477 0x285c19447c18812 0x231a51ec325142f)))) (q (q (q (w 0x1e241cf4a3f806e 0x34c32f47898652 0x11fc29a4a418812 0xc94158811e9487) (w 0x1a1c0688039006e 0x290446d808500fa 0x23d411387c10fa6 0x102632f84091462)) (q (w 0x34404180b10d0d 0x22cc32f82a701a6 0xb1c15d47c191b2 0x23d61d0839b11b7) (w 0xd7c26681df09a9 0x5860b088b49463 0xd7c51881cd09a9 0x28c60a8898a916b))) (q (q (w 0x28ba462c0b11189 0x4541034a2f910a 0x38406f81929483 0x9dc13c8324948b) (w 0x160e0238582948f 0x10dc220812d0235 0x1f44e880ce9493 0x293604180d29497)) (q (w 0x292c4068a4f8d0e 0x22cc32f82b10b06 0x258c1044a4b8fa6 0x2034026806d040a) (w 0x102404280d3019e 0x197c52587d31166 0x60414b879092c7 0x10403787830742))))) (q (q (q (q (w 0x157403e87c3019e 0x4143e985550ab2 0x15b43c984090d46 0x258c35c85710e9a) (w 0x1e4632f8a4b0e92 0x160c10982971065 0x34c03a80830d0e 0x1d443c98791101a)) (q (w 0x4142b8856d0e9a 0x292c3a489630d72 0x197c2aa85590aba 0x102435187d31166) (w 0x13416a4555819a 0x90c12581ce8f23 0x15c43a647d38482 0x1024419c783101b))) (q (q (w 0x29243a448b38dca 0x1d2c208813f0686 0x1d420486a30e02 0xf541ca874f119a) (w 0x242c3e986cd1166 0x1f434380350066 0x33c04286b90106 0x1b9432f87c111b2)) (q (w 0x13642d443438aaa 0x10043a987511172 0xd0c23c85670ada 0x1ae43a788cd00ea) (w 0x1a1c01980351216 0x21403e87c10106 0x1b9432f88d9019e 0x26e423843438aaa)))) (q (q (q (w 0x22941a145a988f2 0x235a1a1c65f0aaa 0x11c0268687118a 0xd0c2aa82e90cbe) (w 0xcac00f88c48f83 0xba43e080d101a6 0x1f061a1865f0aaa 0x229632f88a70aa9)) (q (w 0x11f40bf88c908cd 0x15c409f874d0f06 0xf5448c82d30d9a 0x1a8c2a785590aba) (w 0x1043e0874b0812 0x2314067806b00d2 0x229402680470d0e 0x15542b387530686))) (q (q (w 0x11021a1c65f0dca 0xb1418244098562 0x2922182c32b064e 0xba423c454f8562) (w 0x15660da84c48aab 0x13122cac5950af5 0x20a40be44c58c0e 0x22960da81f08f83)) (q (w 0x106c20e89b70ea9 0x24543c48908914f 0x6c46d47898562 0x1242459c3a10736) (w 0x6c22048b982ee 0xaac51748c58032 0x232642b83a10736 0x1fd2466c2ab073d))))))))) (q (q (q (q (q (q (q (q (w 0x110246bc08100f6 0xdd41e848d9803e 0x23a46dc5e506d2 0x277a48cc0030016) (w 0x161c0be822b01fa 0x20451c45879052 0xda24b1c2070406 0x1ac26849b986ea)) (q (w 0x1136226843893bf 0x33606685730685 0x28be03d83590409 0x11e2525c09d01a1) (w 0x1962528c4730606 0xcd42584a538086 0x216642c86ae94ab 0x1b9252bc2670c9d))) (q (q (w 0x27c0674a598766 0x1226244847294b7 0x90252bca570c99 0x22e652884731172) (w 0x179a478c8f10b19 0x29763ae800d000e 0x297e0d281a1000d 0x29860d281a10d1d)) (q (w 0x1b3c00680070ce9 0x2996059824294c7 0x193a533c04b01a5 0x37c0c648039006) (w 0x3ec006800701c2 0x634018896094d3 0x445314961831e 0x29ae057824094c7)))) (q (q (q (w 0x29a2536ca2512c1 0x29b41204a698022 0x198c534814514db 0x342e74a6f8cae) (w 0x198c0088663000e 0x29ce2c880dc94e3 0x1c53ac011100d 0x29de374814502a2)) (q (w 0x1ba4003800d14e9 0x133c40787e294eb 0x29ee025880694f3 0x3b253ec2d70dc5) (w 0x29ea53fc0450096 0x34c0378a7b808a 0x1444494a81819e 0x2a1606985b51507))) (q (q (w 0x1b1a541c0191505 0x46434f885b04ca 0x216c3634a87822a 0x2164357811704c6) (w 0x1f1c3634a87950e 0x2a264bf82b88f8f 0x1b82545c40b0881 0x10e2546c6eb053e)) (q (w 0x78411e4a8f8816 0x4bc094818c9523 0x28fe51f81929527 0xd9a54ac2571359) (w 0x1441794a9786ea 0x231a54cc3d5110a 0x90254dc1930292 0x2a4254ec14511d2))))) (q (q (q (q (w 0x2ac3434a9183b6 0x22ca54fc6cd015e 0x12c3934aa185be 0x2a961af80ba9547) (w 0x15a553c08501a5 0x2a0a459c8b3022a 0x2a9c09488b31212 0x1c9c037806d0412)) (q (w 0x33c0428957010a 0x76c10448b3810a 0x255e3e382250226 0x4a43e3804b0321) (w 0x1b32541c21d025e 0x12c2b986a304ca 0x22cc541895701a6 0x640694a83810a))) (q (q (w 0x87c53387c6954f 0x22ce04288b31506 0x2a0e36382630d5d 0x27a606789e90c6d) (w 0x34404189e70c6d 0x279e13188b301a6 0x12c3fc807d13d1 0x22cc132869d13ce)) (q (w 0x17ac13a469d84c6 0x26c47947f98afa 0x27a62b986cc93cf 0x1a76459869d1506) (w 0x23ca459c36311e9 0x221417948f38156 0x12c06a42f387aa 0x2a641534a838106)))) (q (q (q (w 0x23dc54180e106c2 0xa9e0a981510166 0x82254cc0850e4d 0x20c42d4aa98226) (w 0x23cc53d80d301a2 0x21455180d29557 0x12c2b9884a9547 0x212e4798aab02f6)) (q (w 0x20c2dcc09f0b71 0x23cc42580d301a2 0x16e2425c69d02a2 0x34c0688083015e) (w 0x16e2556c69d11e6 0x23cc55680450096 0x88c4a54aaf8d3a 0x73c13d828701f6))) (q (q (w 0x904121824d1472 0x2abc06789811162 0x11407284071546 0x23cc4258aad0096) (w 0x88e34e8aab0d3a 0x2bc0558aa70e4d 0x21434e81f90486 0x2a82425c22310b2)) (q (w 0x1c9c026801b146a 0x18d406780af0166 0x2164042884b135e 0x214069869d0446) (w 0x902425c22310b2 0x23cc34e4aa38166 0x88c45488589557 0x2a9e5538208955b)))))) (q (q (q (q (q (w 0x2ab405782390e4e 0x2164042884b1556 0x19ca425c2230d3a 0x1ae2338c67104ce) (w 0x19c2555c6a304ce 0xcc12046719532 0x2aaa556c0af01a2 0xe7c1b9836b0c6a)) (q (w 0x212c11185730742 0x34c00c801b11e6 0x1a7404180cf0166 0x249c133863686d7) (w 0x33c042884b049e 0x23cc1b58671015e 0xcc12082230d3a 0xdac33880af01a2))) (q (q (w 0xdae34e822311e6 0xdce0688a2d047d 0x185610983a90c29 0x242a1b9caad06e5) (w 0x15cc5554671806a 0x38c121469d90b2 0x90412580fb1097 0x1140d081a5030e)) (q (w 0x1a7453d8a129557 0x12c555826e955b 0xdac04780ce9557 0x93c068804b1556) (w 0x1a7634e809f155a 0x18e250ec1531439 0x54c23c4aab8d3a 0x2abe2b9863c955b)))) (q (q (q (w 0x34234ecaab0d3a 0x15ac1da4aab8156 0xa3c18483ff076b 0x30c51386e50512) (w 0xed2558c00b07ae 0x289c1ff8289051e 0x185426886f0876b 0x15ac37985490dc2)) (q (w 0xed430ac24513d6 0x30c1848a26876b 0x2ac437283b50c2a 0x8fc067806b00c6) (w 0x1a7447980ab0016 0xc243f886f48613 0xbca184c69d0156 0xfc21dac00b11aa))) (q (q (w 0x18e230ac2890516 0x1a406743098612 0x1a7405583090fe3 0x2ac3f8823e8613) (w 0x2ac41278aae9563 0x197a184c69d0612 0x2ac6329869d8ae6 0x24d404443098612)) (q (w 0x45c0c84ab38736 0x64255bc8c5156b 0x1e8255cc017003a 0x3d45374abb89e6) (w 0x29be0bb817301de 0xb0a55ec1490911 0x59409281d705f6 0x12b429a85330956))))) (q (q (q (q (w 0x59624c84b0824b 0x28120ebc4450959 0x148c3d042c384b2 0xf0e16b83c285f7) (w 0x116a299c47d12c9 0x145c0998965859e 0x2afe09f8464940b 0x1964334833b1391)) (q (w 0x199219dc4a50932 0x19a439584951212 0xb3c163879a9393 0x73400585a8859f) (w 0x194a560c10f0216 0x115421c4ac38ada 0x2b1e0648632958b 0x26fc2e74ac980de))) (q (q (w 0x13bc0f38ac89597 0x2b2c1b280651042 0xc3c183848b1296 0xa3c17089710616) (w 0x197a032c40b0cc6 0x2b264af830f8ade 0x32631982450191 0x126449285b10456)) (q (w 0x14b456484850cd2 0xb4328864d10f6 0x4dc4958155006e 0x173c176897108f2) (w 0xde41ae865d1002 0x6bc3f3865706b6 0x10e2115c40b101e 0x24ac53884511582)))) (q (q (q (w 0x25c423c895f02de 0x2b1a2d8c40b0cae 0x5e6248817902ee 0x524560c45b1345) (w 0x4c40c84ac981de 0x29c40ac810b0872 0xc3c0bc88691592 0x173c3ef81c900da)) (q (w 0x139c2d8832105da 0x8ac26684eb0706 0x19414a87e7101e 0xad41548ac30d36) (w 0x102c33186570562 0x1e84309895a80cb 0x19432c83f50a5a 0x19b420584cd09ae))) (q (q (w 0x8ac464865c8457 0x110c22882b91392 0x564085843912fe 0x194205866314e2) (w 0x252a115c6510076 0x23241788563051e 0x268c16482b91592 0x200c11580ef0292)) (q (w 0x1b4034864f0d56 0x1403881c30392 0xec032840b0cc6 0x256e09982068457) (w 0x13a40e6856308b6 0xa3c325894b1042 0x7c010866305e2 0x173c15782b71286))))))) (q (q (q (q (q (q (w 0x195c032803b0456 0x25456349c98816 0x193443d84a5125e 0x29c40b6816b0292) (w 0x139c0e6888312b6 0xd6c26684eb0706 0x272417182950fce 0x7c4a188170d36)) (q (w 0x173c15b82af0042 0x198c32b86510456 0x4dc03286590816 0xa520b6c1af0076) (w 0x198c32b82e31046 0x159c329422b8816 0xbc4147864b1296 0x1f7c11c82af0456))) (q (q (w 0x102c331865702da 0xd9a0b6c03b00ca 0x173a115c2b9000a 0x8aa441c2b706c6) (w 0x173a4e4c29505c6 0xa24157894f06ca 0x135440788831392 0x195c236803b02da)) (q (w 0x5b6032840b0cc6 0x253e1b282ef0b9d 0x1ff40c049919322 0xe412081cc9393) (w 0x1b41e74acb8016 0x43c56582f10b9e 0x12342a3854514e2 0x133426a894b03be)))) (q (q (q (w 0xaac157897f1322 0x11cc03286630516 0x151e205816d14a2 0x1b403488c90571) (w 0x122422d4991800a 0xadc088894301de 0x13ac27389910b9e 0x194177835b099a)) (q (w 0x151c14a880f08e6 0x195c331816d14a2 0x12240bc49918816 0xa543f3847314e2) (w 0x102c32b866314a2 0x1874064853482f3 0x193452b84a50f42 0x10e4087810b0d56))) (q (q (w 0x5e4077849108a2 0x135c27583830a3e 0xd5c4b984cd0cde 0xc01780390572) (w 0x264432e82f107ea 0x11ec2a382950fce 0x195c0b6847314a2 0x19432c840b0cc6)) (q (w 0x133427585b0805f 0xa3c407835712e6 0x7a456340c98816 0x268c0de84cf03ce) (w 0x5b618580f108b6 0x734087895b0871 0x5b42778a71099e 0x121c245894b072a))))) (q (q (q (q (w 0xb415c80c9052a 0x2c0aa803702ae 0x19433186570006 0xbc23c897102de) (w 0x26ac4a5416d8816 0x195c15b88830192 0xbc4b8840b0cc6 0x8ac245894a8193)) (q (w 0x5620bcc40b052a 0x44425981c10322 0x11e44b8816f12be 0x102c407828f118a) (w 0xccc19781d883d3 0x207c30086130956 0xd241d4838b0bae 0x139c334872b099a))) (q (q (w 0xdbc0f4852f090a 0xae4221843302f2 0x32432d869b1286 0x195c32e83f502da) (w 0x12fc33086550cc6 0x19432c82970816 0xbc4b8847b0cda 0x13ac273811082db)) (q (w 0x446147835b099a 0x17041d283a70b2d 0x21b440f80270716 0xd2419a84ab0bfa) (w 0x122c334872b1296 0x44414a82f712ee 0x1a6c4a182b90886 0x198c32b865b102e)))) (q (q (q (w 0xa5c22e86610caa 0x11ec33680650cb2 0xbc23c897102de 0x9e0b683b90816) (w 0x9c48580370191 0x102c017847902da 0x3265298182804f 0xc6419a830f0cd1)) (q (w 0x157a088c4a50086 0x172c088416d8a42 0x21ec25280c90b42 0xa5c0aa81570c9a) (w 0xbc23c81370cb2 0x3f41558065102e 0x446205802712fe 0x252c036854507a5))) (q (q (w 0x5e61b284cd09aa 0xd240ecc3a90e19 0x193c2d481cb09aa 0x13a4538810f0216) (w 0x102c23c897102de 0x81432741e989ae 0x1c44f183a90e1a 0x7a44a587e30692)) (q (w 0x173c0bc882109ae 0x196c40b869b0222 0xa2c15582af12fe 0x19b40178971004e) (w 0x19420586630cae 0xbe10381cc804f 0xa52013cac3004d 0x257a032c487089e)))))) (q (q (q (q (q (w 0x13a4032845b0512 0x133c40784e50223 0x25c45248a71037a 0xc01d8155029e) (w 0x110409686630cae 0x53e013879b0816 0x56403881170b9d 0x139450f84cd099e)) (q (w 0x173c08b815882f3 0x133426780710382 0x7a4275811083d3 0x5bc2368a7102f2) (w 0x110409686630cae 0x53c013879b0816 0x66c03b81b68223 0x5f40fa81f10332))) (q (q (w 0x142430c88290b5e 0x295c1098499044e 0x193c355864d02b2 0x19843248119022e) (w 0x1de336813701fa 0x196406483f50b3d 0x113c14a89a90676 0x19a2064c6630cae)) (q (w 0x197428f80c900ee 0x56452b823f0796 0x110c25f864d1492 0x25c409b80fd0f36) (w 0x79c26b81d30222 0x278c10286ab0cde 0x13a433184eb1296 0x7a40ef81e30cae)))) (q (q (q (w 0x11040a780f502f2 0x76203bc40b004e 0x253c1b1865b1002 0x1aac03b81170b9e) (w 0xd244f182050c9e 0x77c0f184e91296 0x7a433684d709d6 0x198c32b80f502f2)) (q (w 0x53c013840b0882 0x173a03bc11112e2 0x44603880c98c62 0x133c4078ac309dd) (w 0x14bc0a6814f0222 0x1104096807714e2 0x446013879b0816 0x32400281c91491))) (q (q (w 0x1f2c33740c98882 0x52406484d50222 0x1dc538814d029e 0x1e6c2058441025a) (w 0x183c20c4077804e 0x14240cc857d0756 0x184c25684490a1a 0x7c42d6881d0c02)) (q (w 0x198432484990426 0x446327844101fa 0x1cac29683f50c49 0x253c176865d0cb2) (w 0x44432681170b9e 0x70435586511006 0x133426781af037a 0x19a453881d309d2))))) (q (q (q (q (w 0x1584242848d0cda 0x4b422184bf0a5e 0x11e4013879b0882 0x102c03b847308f6) (w 0x45453781cc8223 0x67430b414f81ea 0x32443d82ed14a6 0x110407e879b0886)) (q (w 0x11cc23d8479004e 0x193424c840b00ee 0x83410885948193 0x6040f8802501b2) (w 0x181441485af02fa 0x1aac52b819d095a 0x32411381c70c9e 0x6bc0a7864d0932))) (q (q (w 0x116c14584ef099e 0x117433086490cda 0x110409680fd0886 0x19a423d80270f36) (w 0x2944248815f01ea 0x102c03b84730222 0x203a064c30f1586 0x12240328a710386)) (q (w 0x110409686630cae 0x1dc23980270f36 0x278206cc0c90816 0xa52088c28b09c6) (w 0x1234088894b08a6 0x1c40e184cd14e2 0x110409686630cae 0x294423980270f36)))) (q (q (q (w 0x364064840b00ee 0x29c424684ee8193 0x3d427484908223 0x203c14a84530222) (w 0x294406c80c9099e 0x1104096807708e6 0x195c20580270f36 0x148433740278cc6)) (q (w 0x1ea42af40778ca2 0x1b0a064c5230806 0xb3422d40d98752 0x53e13189ea8223) (w 0xe6a0bcc07b0731 0xd120cdc0851502 0x1b7a0e9c28b051e 0x228c39441e9864a))) (q (q (w 0x1fd2131c21f03e3 0x88c13142af8e4e 0x11403887268447 0x1f84541839b040a) (w 0xcc0c64263810a 0xb762c582dc859b 0x81c101806903a1 0x37c02280d285ef)) (q (w 0xe6c103806f0226 0x7c4042885704c6 0x1b941d1856d0446 0xea40cd86e08447) (w 0x88c2b9856b0de6 0x66e0a783a31562 0x89c0cd89950f8d 0xb340c8419b84ca)))))))) (q (q (q (q (q (q (q (w 0x9e013866a8447 0xd3c4eb860b098d 0x4c4096819084c7 0x2bc05582ae859b) (w 0x1e2a187c0850fc2 0x19fa197c28905ea 0x28e2199c0df148e 0xcee11f824102a2)) (q (w 0x1e7c24a8abb0c25 0xdbe24f87da868b 0x10421c1c3b111c1 0x9ec4f1438b84fa) (w 0xe9620e84588733 0x1ca21d3c08511ad 0x9ec3fb43b18752 0x1046008868e87a7))) (q (q (w 0x2aa220cc3f313ad 0x9ec3254459810e 0x12ce1fa867a890b 0x111a271c497132d) (w 0x13ec4ec444789ee 0x19620f806489cf 0x2afa297c49714a9 0x22444a545478a56)) (q (w 0x165600289a68b17 0x2a820ecc50303b1 0x2b41da4597802e 0x168629488be876b) (w 0x20f22d6c4170d91 0x124c29945b1882e 0x32624d80c88a67 0x161a2e0c49f0f39)))) (q (q (q (w 0x13dc3d1458784ca 0x164001805a8c17 0x234002809080b3 0x11cc01d82f080b7) (w 0x3ec208408d88e2 0x10461f984e68123 0x28c2273c49f0a8d 0x146c45745478016)) (q (w 0x16861fa85a08c1f 0x28f2206c0090819 0x1474299461780a2 0x32627c80c88a67) (w 0x298a17dc4fb05f5 0x13bc26746198d9e 0x5c4b34625901e 0x102c49182b88c63))) (q (q (w 0xba418246498f36 0x87410c8a688c97 0x3c00988068c9b 0x194602289068c9f) (w 0x15c432ac56f0dc9 0x198620f808c8cb7 0x198e392829f0ed9 0x81a335c1dd0409)) (q (w 0x26c45b467b802e 0x1a6e2b685aa8d1f 0x822355c09b019d 0x29ec364c07b0392) (w 0x29d40a380ea8d9f 0x51e32781bd0392 0x185c197c32f0579 0x1cae04e86388e1b))))) (q (q (q (q (w 0x44c4b080370e4d 0x215c102820700da 0x193c071479d86d6 0x6440c78113006e) (w 0x1b7a3d1c06d14f6 0x1e34217829f150a 0x1bac222850d0c26 0x3f454381090416)) (q (w 0x156c2ab8209040a 0x1b843d186f30336 0x1a6c32d86ef0f3a 0x53c32982270f8e) (w 0x1e7604d8638885f 0x193c403803712c1 0x53c217808100f6 0x10be11387c70ca6))) (q (q (w 0x15742ad855710e9 0xa5c14f81e88f47 0xec37584450f46 0x6440c780fd022a) (w 0x1ec3708a7b100e 0x66c03a8081010a 0x89c3e38653029e 0x1a6c32d86ef0de6)) (q (w 0x1ea6067865283d3 0x116a0f4c42f03d2 0x1a72217c43912fe 0x72407087c78096) (w 0x106c32681490716 0x81c104821d085e 0x22340f4869b0cb6 0x644111818d029e)))) (q (q (q (w 0x11f42b3866e8fb7 0x1fde309889d08ca 0x154426884d70a16 0x7a40cd855b0aae) (w 0x1a6c336865b0cd2 0x524200838b0cce 0x87410c8a71085e 0x80c03d806b0416)) (q (w 0x1f6c00b8a3901c2 0x6440c68223026e 0x1a6c32d814f111a 0x28b4101450b83d2) (w 0x186c0a4864d040e 0x6340c8827d0836 0x5ac04847db8446 0x115c011826f026a))) (q (q (w 0x6f451c84070506 0x81c101801700d2 0x8e111818d0322 0x1934538804b080d) (w 0x7a209ac219043a 0x27c430944578f8e 0x1fd42868335053e 0x291c1b584450cfe)) (q (w 0x18442e786030bc6 0x156c2ab845701c2 0x1a6c32d819b0aba 0x135222bc20b0082) (w 0x115c0e4820900d6 0x64434d865b0046 0x142c3ed8223031a 0x1432011c14f03d2)))))) (q (q (q (q (q (w 0x214433384450fee 0x1544334866d0cca 0x196c0cd855b0aae 0x115e10581e90d36) (w 0x89c0fd835903a1 0xd660f4814f0432 0xe9c1c7829f0cfd 0xd64104807500f6)) (q (w 0x11142868613103e 0x53c0cd855d0aae 0x5e42f143598416 0x18421acc14f06b2) (w 0x1a6c0a7835902f2 0xd640bc860286b3 0x52422b804b00a2 0x88c285865b029e))) (q (q (w 0x8c0c681370322 0x29c40bc813486b3 0x53c10e821906b2 0x4d6111819103d2) (w 0x80c17b81dd04dd 0x53c1138023026a 0x1a740f4402383d2 0x28bc3288686826b)) (q (w 0x8c08981e90ae6 0x1a1a1acc135029e 0x33c06980310ae6 0x33c04d8aae88af) (w 0x4d41ac81fd08ae 0x7a4011814f0226 0x4d62b987288047 0xaf21acc5730e91)))) (q (q (q (w 0xdc195878b0fc2 0x15cc0f444578076 0x8e13280230d46 0x11cc238803b02b1) (w 0xec0b4815883d3 0x249a285c86912e2 0x44c06f47c784ca 0x2044ab47db92c6)) (q (w 0x1fde329814f044e 0x200603d80811489 0x205e0288a4701a6 0x1440c481790cfd) (w 0x20433f481d8096 0x207440b80d30f86 0x1f1c011814f066a 0x246c19a86de902f))) (q (q (w 0x11419680d10072 0x205c2b9881d8f8e 0x1e8c2b68792907b 0x1d4394874901fa) (w 0x217c3f0887f0326 0x246c48882970076 0x20f419a8717142a 0x66c40b8045103a)) (q (w 0x1e8e19687c7029e 0x80240bc3350e2d 0x13c46042018432 0x1e8e3d18ab0903b) (w 0x194a41ec1bd0715 0x6f410148518ae6 0x17fe3ca85fe90eb 0x1e562398a510921))))) (q (q (q (q (w 0x3443dc0111489 0x6840d280fb14be 0x66c2ad87989107 0x1e663d18023032a) (w 0x156c2ab85ff0961 0x1e8c01181950336 0x156c2ab87968bff 0x1e8c01181950336)) (q (w 0x3400886108f2f 0x110244ec761000e 0x62406948af9512 0xc17688bc917f) (w 0x22fe45f820691af 0x238600280090fb5 0x215a483c5ab0de5 0xe9e00487f5074e))) (q (q (w 0x1d3c39b84190e51 0x24462b689068feb 0x244448385730ea1 0x53c13688be9223) (w 0x246e55887c70046 0x53a491c2d70789 0x2ac43e38023117e 0x82408a86ea917f)) (q (w 0x8943cb81db088a 0x246c45f820b025e 0x14143e38023029e 0x21e411248bf9222) (w 0x14142538023025e 0xe2c217491b9222 0x1f2437a494b828e 0x175c300890d129f)))) (q (q (q (w 0x4c443e8297071e 0x66c2ae85571296 0x1e8c2538023032a 0x80c04286e100ea) (w 0x244428281931236 0x201c20a86ed14f6 0x2ac445f807b0102 0x17f248dc7c7029e)) (q (w 0x1b7c258829f0ba2 0x246c3758457088a 0x15742ad85570326 0x1e8c01181950336) (w 0x1f1c53d891100ea 0x1b8403d8081100e 0x2ac40a788bf010a 0x100426986f08ba3))) (q (q (w 0xe3421683490982 0x12c42fe881f0f1a 0x1bac3cc844509ae 0x174407e811503fe) (w 0x15742ad85570dc2 0x1f1c01181950336 0x21403a89110f46 0x1746558814f117e)) (q (w 0x130426985830e41 0xa7c21683330802 0x2ac4040807b0ab6 0x53c0ff87c701fa) (w 0xa5c1c683490f1a 0x155c2fe881f071e 0x66c2ae88bf00ea 0xd6448885ff09ae))))))) (q (q (q (q (q (q (w 0x53c3e381150ba2 0xd662b987928667 0x174448885050666 0xcce0a787c7022a) (w 0x156c19983590961 0x244428287a3032a 0x1f1c01181150ba2 0x22fc0428135029e)) (q (w 0xcce2e88ab1029e 0xd6639884d90e69 0xa7c0c984570e41 0x13062f38769008a) (w 0x1fec33184570325 0xe3c26084d90d06 0x9942ae855706b2 0x1ec03a87c70336))) (q (q (w 0x53c45f80850102 0x24442ff83331562 0x65425885fd103e 0x159c2ad87a30046) (w 0x82c10185d1037a 0xccc0a789110f2e 0x64c22b871884cb 0x1d541c78045053e)) (q (w 0x3ec048858f0fb6 0x66c2ae855704ca 0x214040807b00ea 0x6940d08ab1117e) (w 0x17f440f87c70ba2 0x1e8c01181950962 0x1e5c10582030ab6 0x66e199814f1222)))) (q (q (q (w 0x106c20a883d0019 0x66c446842f0fb6 0x22fc03d8505094e 0x17440d281a11562) (w 0x82c10180230f8e 0xccc0a789110f2e 0x178c02285ec8337 0x22fc040807b0f8e)) (q (w 0x1114199814f1562 0xe2a0cdc9110336 0x3420a821910ea 0x66c217841b01ca) (w 0x17440d081a50666 0x141445f807b0102 0x53c2538ab11222 0x3b20cdc7c70046))) (q (q (w 0x86c10487f700f6 0x29d40a7896303b6 0x66c37781a70346 0x11a2132c0230f8e) (w 0x1e74522433385ae 0x1cac068864f0f8e 0x6ec104435981a2 0xd6453d818900f6)) (q (w 0x69c0d18a75029e 0x8c3e3819b0dde 0x24089826486b3 0x1f1c0a783590006) (w 0xd6641f87c684cb 0x80600881bb0401 0x12c0c4860300f6 0x6840a7835901a2))))) (q (q (q (q (w 0x9940d4875b034a 0xd660cd80230f8e 0x62406582010c05 0x1d6c0d281a10096) (w 0x26c32142018352 0x66c0d483590c06 0x238413280230f8e 0x53c10088830432)) (q (w 0x1f1c13281a90eb6 0x53e1ac819b0046 0xd640a7809d0c85 0x1f1c01182650352) (w 0x2394329414f8336 0x8c3e3819b029e 0x53e03380b88047 0x66e126824b14d1))) (q (q (w 0x3d444b8695047d 0x71c53c42018496 0x1894087861a84cb 0x115e0e3899b06b3) (w 0x10f2260c3e70239 0xcdc2d6455d8886 0x26cc093899a866f 0x174620d864c8b1f)) (q (w 0x1d843ae84d90ec5 0x1a0c26c8a5c8bcf 0x1c00680110c22 0x4407245e78bce) (w 0x17b620d8007001a 0x37a2ffc1b90121 0x3ec006864d8022 0x1dec26c87768c9f)))) (q (q (q (w 0x36606c86b48cc7 0x264a39ac15314d9 0x1dde13e8279050a 0x17923c6c3091005) (w 0x71c11e479785de 0x1e7600f82068f33 0x71c4cd801d0409 0x1f1e01885ce8f47)) (q (w 0x245a2e7c0170b9d 0xe6c1d08857058e 0x1fee19a890c8fef 0x23a233dc0190cf5) (w 0x64a401c2430062 0x200c11e483d8226 0x220e03382429007 0x11ca3e3c0170f8d))) (q (q (w 0x81244bc79502e6 0x45410148bf80fe 0x81c08785fe91c3 0x187c4e048e5840a) (w 0x288a488c4f10a36 0x246e0a98917834a 0x17b24a5c1b503e5 0x17b24abca911526)) (q (w 0x247a4adc21b0442 0x172c18d4947928e 0x24c41ea496792d6 0x34003801492d7) (w 0x3824c8c7570022 0x18924c9c011000e 0x87c10e89958bda 0x34003867e932f)))))) (q (q (q (q (w 0x1d924d3c7190022 0x1cda4d5c4a3093e 0x8f24e0c71705ae 0x148c369425184a2) (w 0x1d41cd49d78a4e 0x44003868693b3 0x8c45249e3801a 0x278e3a389e2914b)) (q (w 0x3400880070bc5 0x4452e45e38eaa 0x5fc3fe83168eab 0x1f063e0858c8ffb) (w 0xd7c44287f7079d 0x5b6011816c910b 0x6040be802502c1 0x586105826e804b))) (q (q (w 0xe6a116c0230459 0x159c37249f19472 0x994288891e942b 0x28b60a68798943f) (w 0x28c61348219132e 0x34251ec37d0fc5 0x12d444b4a5393da 0x2045534a5588e6)) (q (w 0x7244ef820494bb 0x277e51c89de94c7 0x1d922acc34f0ab1 0x6041b786bd020a) (w 0x29be23e84e68d7b 0x632538c00b0399 0x162a540c23d03f2 0x2a1613e827b050e)))) (q (q (q (w 0x52e126814b0f31 0xe6a543c1c709a1 0x128418c4a8980d2 0x3d43d64aa1853e) (w 0x2a9e07e842e8f5b 0x1eae28d87ab0a11 0x1b821b9c373019d 0x55c4824135826a)) (q (w 0x1efc4cd86250732 0x99448f81c7113e 0x251608b8944920b 0x10ba554c4511421) (w 0x15f255dc439059a 0x200a106c211041a 0x6c51c480382a2 0xb341118a410406))) (q (q (w 0x110421781310266 0x164a55fc7ed022a 0x55c420459382aa 0x2b0e1b288e69083) (w 0x2b1e4698155031d 0x11922fac5f50c25 0x124c3814acb8bf2 0x2b36024818e8e07)) (w 0x1c0a4fdc9fb0655 0x44c0c847038a3a 0xbac1cc4acf8cf6 0x15a3))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048975366),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(17,516155),(18,225993278109537287556041821817481411195216556070158342),(19,129208119705714),(23,56221839824645732097507474),(44,113261375897743),(45,117659959279767),(50,72846525446946367144100034),(59,138550948642939),(70,8707921672962785788108),(72,1026919683100868776),(100,34760565381074805980643366),(102,95),(107,13208400242012188368931),(108,1117010367546597430),(110,194621209395299),(111,873790146729820294),(112,873792345753075846),(113,873796743799586950),(114,124804368777350),(115,14905419600110310195234),(116,873791246241448070),(117,873793445264703622),(118,873797843311214726),(125,107214464712872),(136,1117024664621293736),(141,819750800968704134),(142,8412728726839155589314),(143,8486322025257252274310),(144,8412728724089973891266),(146,2329668603827992449123508991316224334333540157312899424290),(149,968389382498336903),(154,1753174),(161,13282196222757367775272),(163,601696894284350887331099902086),(165,8965986917367544127627),(167,8043492070650799120522),(172,837765199746654346),(173,1053937981860438154),(174,1053944578930204810),(176,106115489988665),(178,13577312602188096602159),(179,128452353101016640017219596),(182,15643401989337689866299),(188,100616455315603),(205,68915893012529460567990440),(217,16616688732438838669006218255830958086),(219,2312442300355490579888528234397714),(230,837769598330101906),(231,1089971177462849682),(232,1089973376486105234),(233,131955691233486),(235,111225640025578960065454128),(236,4464634535077372117047),(242,8117522242974917017740),(244,8707921672960638042284),(248,136354475982937),(256,70729281732942006387622062),(262,123617129618052973334986786),(273,96768768655499),(277,65894353330339971014918343),(278,302093036956018486206422990874),(279,130870721258093759498108954),(296,1139516821147631786),(305,20273120544809029145508866894342799382),(306,76171477315281164759933111),(314,194621209362531),(320,1094478076094660755),(336,2028466291749552967052931537059858),(339,8080642281020750913695),(343,6752183951195412414550),(345,972895730904776839),(348,963883583378350214),(349,1035941177416278150),(350,1035945575462789254),(353,1139531114798727325),(357,102815746965555),(358,128104850071694),(359,1094503917571219657),(360,118211594494102),(362,100615985414279),(364,127007620407462),(366,17614299378252118969355661541422415882),(367,1040449725516931207),(370,2292184664665230429462866778472462),(376,981897982156300426),(377,8634062630277010899082),(378,1053962173263995018),(379,8929061902373466046630),(381,124825834121802204677070910),(386,68916852324294334302339214),(388,12550848575),(391,64986662710816038026526806),(394,1040450275608510665),(399,1053968769527734371),(402,932356186829086879),(407,4746653365566915461945481910894726),(409,896305464738879200475201789994),(411,2535581007851665301266419018956834),(413,58639839069350577686372486),(415,8892357580805304344770),(417,1835103),(418,302093943871829718097587798078),(425,12470512451469814947858),(428,5111781311830583937523975525310631),(435,981902380739747986),(436,1089988771796639890),(437,118209916428351),(438,1089990970954113170),(439,91277847263391892245962766),(441,873801694353547418),(443,1103511116020621519),(449,68917073748282960992985282),(453,16242262243),(460,116009685147786),(466,1080992019110232231),(467,7195054434899507363926),(472,123159664599129),(474,1053962723153666195),(481,856691383371008017142481805338),(489,1026942225236975816),(493,1058469622188753101),(496,9335079443522806939842),(497,76472970792326687528386754),(502,1135030266232520860),(503,1094495120471548054),(514,194620672491619),(515,125903880405126),(516,1040455773166624934),(518,68613440138143526198296711),(519,16242229475),(520,12618090910408166268998),(522,1058442130840871051),(524,12618090910408166268950),(533,108203325476542386793103430),(535,9150666051479267508390),(536,886400735498758529246915125295),(547,108203325463027739284398121),(548,13577348635934796931113),(549,8412710711340798976150),(550,1121528813870399654),(555,5111781311830583955540573393682601),(556,968374537145409671),(557,1117024664621220008),(578,69823509818040105039192202),(580,1085496717980573866),(583,1135037413930401964),(584,1135039063399170220),(601,100949254004974105169363023),(608,68917073748281861346967709),(610,126035018231867612016033842),(623,14020088512500382261301),(624,1139547611231699122),(625,13577366650333038239821),(627,13355929156955920621615),(630,113812339810447),(631,1135043461982617780),(645,73450951463264431780536494),(663,1657386792259280944),(665,309520677302469803284835729470),(669,9150688574425945243852),(675,8929066404873044705419),(676,136355885326525),(679,69823804979453883109982342),(682,1058470171944542378),(684,7504793646388295530868210397569079),(686,1040455772025438313),(687,15643388478538807754814),(699,2028448957264014187361744988487686),(700,9298028306845622304814),(701,14315123789751604543522),(702,15089887040847405711394),(703,1013430326776037530),(704,128452869835063674763034666),(705,113812742332555),(706,2842939),(707,71948197688348574202777934867376496682),(708,1085491219147604166),(709,9298276039463033012434),(710,15938536383718160580670),(711,73450729886136926427553966),(712,3187043),(713,1058459723630952587),(714,8929264565456209174663),(715,7933045820878834753671),(716,136352327213111),(717,14832853184),(719,11179276412701096263742),(720,35667259696244533498601534),(721,2292184663456304609848237603733518),(722,14315123807345938333762),(723,1035929630799093894),(724,8670987639222433071242),(725,2040000),(726,2535581007851665260734022372622370),(727,3547447),(728,2535600817311215543840439949131810),(729,981864992377716826),(730,113810125013127),(731,2474746158743703448008567464280086),(732,6899798441130074390662),(733,3318099),(734,896342341883292443312474710090),(735,15052993570294320398402),(736,2535581007247054731934273276076046),(737,3023183),(740,3481935),(741,3514703),(743,711651764051501194),(744,68613661539609205741576364),(746,3449175),(748,3514711),(750,3416411),(752,3514715),(753,1035926881885814886),(754,986403780672577675),(755,76171477310752275358351477),(758,124806650757288),(759,3449191),(760,114363102126219),(762,113945759999688124666757162),(763,131954280636463),(764,3481963),(765,2974031),(767,8412557571359201657000),(768,3481969),(769,1080944184179867760),(771,3416435),(772,3449203),(773,4685796227187585439156907138277398),(774,1089990971155439762),(775,309521584070634995852476137528),(776,1116972981198831736),(778,1135028616763613340),(779,70730204160225930347012234),(780,837768498281513018),(781,15705358563),(783,14056968488199786315838),(784,2535603293493636254492482014511166),(785,120407194837134),(786,9298276039463032750258),(787,623996742240588306150480822446),(788,15200680133768086650940),(789,15495814525949131341886),(790,2454458798286921186300601679102022),(791,15790962431128484167742),(792,118211594018951),(794,1094477526070509718),(804,73450914556265487358607560),(805,71032804604059206437519502),(806,564559297457987292910505246854),(807,8412526040113757872262),(808,96768768598155),(810,1974464),(813,241),(816,8671001163217602461900),(817,9298249016208954138736),(821,851281496925184150),(824,8966104026349072146571),(825,819735405792378934),(826,837749804301860922),(828,8486326530506415587462),(829,101167351849095),(831,927821796849270862),(832,1135006073687965820),(833,1134987379708313724),(835,123155101335686),(836,837771247530205330),(837,824256598411174023),(839,100615985537171),(841,963870385950048399),(842,1053937981860438171),(844,8633918497494601515146),(845,249),(846,1581214),(848,118210386387095),(850,131956831797359),(851,131957100232815),(852,128657894260847),(853,87421711728787),(857,1117005969500332110),(862,50183103494235256947628264095243165710),(868,1094475325906346131),(871,73449327915567977048825999),(897,309520677302469797786337919024),(902,38884584370724171464149310769110007942),(915,7932924192900087103622),(917,105563787845771),(922,8670843516337842946223),(938,8929251051358054056050),(955,1135039063264878779),(961,123156980178993),(962,105564794134577),(963,126457662546031),(964,8523422700980246069390),(965,113813011112078),(966,12215107647),(967,8486326528306385674374),(968,113811735699591),(969,1117019166458388585),(970,9298240006267967209642),(971,1058466323049701515),(972,1094478076094898346),(973,1094503917638443206),(974,896317493198766215),(975,13872496542763753201752),(976,15237560108917197619262),(977,1094477526137757831),(978,2474753588802602672452393478111288),(979,3481959),(980,12886163606),(981,20771641897890264729608442149666799672),(982,136352328261805),(983,1058466873409683663),(984,74962256293719262832951494),(985,972895730972352647),(986,68916778559838786648817806),(987,11476918411),(988,13614246630430757077054),(989,1058448728514674830),(990,747749032988717620942231429162),(991,1094477526137757846),(992,2474746158743703448004168880832550),(993,10671513742),(994,15839617219),(995,711653963410325647),(996,2072768),(997,253),(998,136354878636151),(999,131956831281259),(1000,990912328638914707),(1001,73147133372170714242826386),(1002,136353804632183),(1003,136354878374007),(1004,1040440377856114857),(1005,58639691477383589835980938),(1006,1044962120431952007),(1007,8965991420966902775942),(1008,968374535870169230),(1009,1135043461982617785),(1010,302093943650383212021912363058),(1011,133605831188693),(1012,121508920787034),(1013,87421577486478),(1014,1044962122311065775),(1015,68311392898444387619881006),(1016,98416962257043),(1017,113811198828698),(1018,103372086810108647520796694),(1019,8412710711340798935190),(1020,282281160255261575416230772770),(1021,13577366650333239566384),(1022,18278791686639621810442803507880083470),(1023,3449143),(1024,58639654547857848767987850),(1025,842270998598623371),(1026,1135026965348048954),(1027,105562915291270),(1028,1040449725382910154),(1029,3481903),(1030,15033966704),(1031,133605831123122),(1032,16617114724944771795730637837180223498),(1033,1094477526070542490),(1034,977398780709625990),(1035,123159127662673),(1036,1022417731398590602),(1037,14765744323),(1038,936862533691826311),(1039,3383639),(1040,9003105606939157643476),(1041,1094498968963555482),(1042,117660630564983),(1043,2474746158743703448004168880799758),(1044,3547439),(1045,1053937981860438159),(1046,1040432131183337622),(1047,3416445),(1048,136354475982967),(1049,123158255747121),(1050,113810125045899),(1051,113812004135051),(1052,990912328437547147),(1053,932341891634380959),(1054,824254950485901447),(1055,96217939001483),(1056,1058466321573306507),(1057,133606032556210),(1058,103366643826827),(1059,842270997189091467),(1060,986391133402873998),(1061,58639802099289691192901766),(1062,986407080079573139),(1063,864778549428609102),(1064,1843358),(1065,842260551895662682),(1066,842269348257251467),(1067,14430003350),(1068,105565331505215),(1069,864793943463911558),(1070,1062978718233223343),(1071,932341340804694166),(1072,136355683762295),(1073,136352328237175),(1074,136354475720823),(1075,133055269830775),(1076,1094504467595583658),(1077,120410952949907),(1078,3383631),(1079,1094503917571162290),(1080,127243796441494256620191782),(1081,1085494517078286505),(1082,1094475876803190950),(1083,936862535235526795),(1084,1080969475833340072),(1085,4624869764775942602002249773301894),(1086,1044962120432017583),(1087,1040432130981970062),(1088,8929260079443331440723),(1089,842270998262898835),(1090,8966144560948835467414),(1091,1089990969476702291),(1092,113262583472175),(1093,113262583988335),(1094,15503745190),(1095,886401642488316187993707167782),(1096,16309330130),(1097,1035923583082487942),(1098,131957099716711),(1099,9298240006267967250602),(1100,129206173802669),(1101,131956429463761),(1102,1116991675178483832),(1103,1094498968359362743),(1104,124807925784691),(1105,136354474958935),(1106,93696104969681552993083430),(1107,125908511481958),(1108,118209782210714),(1109,8486484158686758821927),(1110,15200662117169748443192),(1111,8523413693231168536710),(1112,102816753819802),(1113,73450730012249808406995078),(1114,73450582456316567458594962),(1115,100615985512595),(1116,76171182131347188388020378),(1117,136354475720761),(1118,8486466158039661658246),(1119,968375087236792467),(1120,936862532081139847),(1121,916113412504594915006008148018),(1122,127008760782983),(1123,8633913992245169733770),(1124,69823878784448976383066262),(1125,986391685037965471),(1126,1040450275608436886),(1127,129207784136843),(1128,1058466322848465038),(1129,129207784038539),(1130,116009148301459),(1131,8671005660219421343883),(1132,1040455769877831815),(1133,599229175598864247485581377675),(1134,113643491687327865483493432),(1135,1139543212648317098),(1136,1040432681274720431),(1137,986406529451647123),(1138,69823878640316744065187990),(1139,990912328639144083),(1140,103915594293390),(1141,96218677321870),(1142,3416427),(1143,91819892392071),(1144,2474746158743703448010766755971114),(1145,118210050646163),(1146,8486470663288824971398),(1147,14698438810),(1148,10671538203),(1149,932332543839166510),(1150,1058466323049865370),(1151,71032767710572707816292511),(1152,14020088508102268911676),(1153,13356005721448725102666),(1154,76171477315286115179520183),(1155,1572984),(1156,1040449725517127830),(1157,1094495120404332698),(1158,13577366650333239574576),(1159,1013413832088191132),(1160,309521584070634995852744572988),(1161,1139539913509396685),(1162,1040449725315760270),(1163,1040437628540108969),(1164,117659959222411),(1165,8671010152272834715817),(1166,936862535504101551),(1167,1099011914909311159),(1168,8966176068551893532811),(1169,856691383371008016592122011674),(1170,15348240573359454928958),(1171,1425454),(1172,932332544376094859),(1173,73450914385104509913620614),(1174,104577802436819111333552210),(1175,2474746158743703448010216396111898),(1176,111611101790347),(1177,1094475876803010707),(1178,118761685926023),(1179,69521204589670402503540930),(1180,8486331036855090659496),(1181,824256049930616982),(1182,869295345343209638),(1183,1044962122311065769),(1184,1121529913046130869),(1185,70126220951341723301773506),(1186,1040455772629491847),(1187,73450582312183786861117594),(1188,10671472663),(1189,767558491911644794567556259862),(1190,16979968046),(1191,1572988),(1192,869297544366366874),(1193,1094492920239800467),(1194,1040450275608510671),(1195,8375664084311025746090),(1196,120409073901718),(1197,1121521114201645228),(1198,9298240006267967611082),(1199,76171292834334579537576138),(1200,7158129430352400441490),(1201,7158165463547197513866),(1202,1117024664621359272),(1203,20106906185726494276976686456380047374),(1204,104579868836962329917358171),(1205,986403777786626187),(1206,8929264583050610270409),(1207,623996742166823858302160109778),(1208,1094504467595583690),(1209,1139544311555875029),(1210,1139544311555596466),(1211,1085496717980950733),(1212,1058466873409224843),(1213,1058466873409495179),(1214,133602609111139),(1215,127008761258150),(1216,1139516821147566234),(1217,1135043461982617789),(1218,601710194387062244390360170690),(1219,1040450275608019079),(1220,1089975025887764626),(1221,8929066404872709161106),(1222,846779545692643467),(1223,1058449279075721355),(1224,1053941280395296874),(1225,68915929865476964667949194),(1226,76171477315255875388407976),(1227,623995229164649726271867469996),(1228,70730278001249820706291850),(1229,1094477526137757862),(1230,1040450275608092807),(1231,972895730300870791),(1232,972895730502123655),(1233,8560329705972183711912),(1234,8929061901822569136274),(1235,927840490828922958),(1236,1085496717980852429),(1237,128658296397871),(1238,8929070911221921120426),(1239,842273746773524627),(1240,1094478076094898330),(1241,73450729886136926427529384),(1242,819742003734659211),(1243,1044962122311327951),(1244,1089992620221554834),(1245,846779544618852499),(1246,936862535503929483),(1247,1058470171206344843),(1248,1008926177123721291),(1249,127006881923177),(1250,1058460275534053515),(1251,1094493471136735379),(1252,101251595955670977813463054),(1253,1094493471136465043),(1254,1094477525197996179),(1255,1040450275608486035),(1256,1040449725315375251),(1257,74962256293719262833090758),(1258,8744783628215627874498),(1259,128655343706227),(1260,118761685925911),(1261,111225640025578959729721392),(1262,73449401725068866288173190),(1263,73753440987893553203069062),(1264,614091710584585833374241325254),(1265,123157383315624),(1266,968361341394993287),(1267,118208171581587),(1268,12953534522),(1269,1490998),(1270,87421510344839),(1271,1058448728716075162),(1272,65289927305004256930644102),(1273,1094503917571096746),(1274,1058448728715903115),(1275,936862535503962251),(1276,8412566580756741333131),(1277,71032915230475504088891527),(1278,8412728729037172129949),(1279,986403780672577695),(1280,851283146058317978),(1281,102816485294234),(1282,131957033476281),(1283,8966158069548157419667),(1284,133605831155925),(1285,1094503917571219669),(1286,932356186829086859),(1287,120960977551507),(1288,1044962122311000233),(1289,102815008792718),(1290,2072800),(1291,70730204160228680669446282),(1292,1094478076094881962),(1293,71032730812578762820239498),(1294,71032730812578761746538634),(1295,9298253512116429856951),(1296,972895727079514247),(1297,1040428282691272873),(1298,103366643761299),(1299,8117486213078185050250),(1300,1008906933858443387),(1301,7969961822627082592394),(1302,8966176069101918019757),(1303,101167351980179),(1304,623995230714212259459847610546),(1305,9298023808193931870364),(1306,73148055835491134084399250),(1307,8265109706363072823434),(1308,873796744135131270),(1309,8966135548799832473746),(1310,1135043461982658745),(1311,8633913992245169840270),(1312,1040432681274695830),(1313,114852565098911132379742253),(1314,7158124910807975280774),(1315,113812541137055),(1316,8523413684433464967302),(1317,87421711663243),(1318,118208171458695),(1319,8265109706362737246346),(1320,129207784546474),(1321,10671571079),(1322,1135036313881682090),(1323,100067236364351),(1324,136903762043072),(1325,102815008792726),(1326,100617260621959),(1327,8412584591307564245127),(1328,564559297937638673671957897362),(1329,1099011912090706067),(1330,986391134678106271),(1331,96217938968711),(1332,8412526042313250930856),(1333,846779545692659851),(1334,7158183480145401471146),(1335,109412398870107956040917039),(1336,837769598330101899),(1337,213862662881379),(1338,105565197271208),(1339,7084391996402578055336),(1340,9298276039463032791218),(1341,864787346394071183),(1342,981890279064330315),(1343,7158151948349799022735),(1344,56826413437437686773571754),(1345,968370137823658119),(1346,138555110088899),(1347,1099011913835569335),(1348,972895731106341011),(1349,1094503917571063974),(1350,1035945574924935239),(1351,1094503917638443174),(1352,102816753819818),(1353,101716571013289),(1354,76473487157030168680571050),(1355,995415378779332754),(1356,7932924197847889428614),(1357,6862977020473640075402),(1358,842269349196808334),(1359,1008893738108371002),(1360,100949106390486919353589774),(1361,986391685037899935),(1362,601703846640862854327546560650),(1363,9150666051479267508263),(1364,1085494518957334697),(1365,102815008710798),(1366,1058470170803527855),(1367,1581212),(1368,158),(1369,7969961829223346978962),(1370,1040428282691043463),(1371,1040455770549117063),(1372,96768768532615),(1373,74962256293718159898493070),(1374,1085496717980590253),(1375,74962256293718161173700783),(1376,614090803558139179633424580776),(1377,1094495670428459155),(1378,1121523315976249510),(1379,1058470169058599051),(1380,5030631863957386563715866889134251),(1381,128452869835063674763231274),(1382,932341891634380939),(1383,828762948562706567),(1384,8080624277619236724887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577750,get4 s2577750 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577750 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5b2562c10b1589 0x1484249847d1596 0x8be117858c9597 0x2b4e26a880f06cd) (w 0x1e9256ac041031d 0x14d21a1c34303e2 0x25f629084e712fa 0x4f408180ff0365)) (q (w 0x84c0fa413d8272 0x127c09f88f095af 0x29e410248f18046 0x234c01b830495b3) (w 0x5cc23a430588f2 0x2ae451c4adb82d2 0x45452082030446 0x2b7e20184c695bb))) (q (q (w 0x24fa398c4f10e61 0x6f44ba493f8266 0x7740f0820295c3 0x2b8e08482f683bb) (w 0x1d92572c03515b5 0x1cea3e7c7cf112a 0x1cfa44ac51d0a3e 0x13ec3be4ae78a36)) (q (w 0x5444c64ae989ea 0x2bae14b843e931b 0x8fc121816b04c1 0x2bbe24f82fa95db) (w 0x2ad2578c04f0321 0x147c5734ab5809e 0x147428d877095cf 0x10c614f843095e7)))) (q (q (q (w 0x2bd624e84930e3d 0x2b9c3a185250efd 0x1294251871a95cf 0x140c27f86ba95ef) (w 0x3ec006899295f3 0x149429487709327 0x1ee63dc81648ee3 0x14042518105104d)) (q (w 0x2bee294874a904f 0x1c7a3aac75d0ea9 0x80a3aec4a50932 0x10c36f4afd81be) (w 0x1bec2d0870695ff 0x2724550427384e6 0x14843a146fb820a 0x272608782f68e0f))) (q (q (w 0x18de31b84f70c89 0x2c0613e8277086d 0x1dc439d85230e7d 0xc00280b88e77) (w 0x77e0ef80908173 0x1c1a39fc0e315f9 0x124423a47078a5a 0x6d411647719132)) (q (w 0x1cc4399422d89fa 0x464072473195d2 0x14a43ba4ae98c36 0x10c23a1c8950e86) (w 0x11f438f44318a06 0x140435a48958e3a 0x199235acaf90e5a 0x180a332c66d09e6))))) (q (q (q (q (w 0x2be600680070022 0x5d612f81750185 0x604b80990001 0x1aea04bc1691325) (w 0x264212fc4fd09f2 0x131a30cc6190a56 0x148c3ba43bd877a 0x2440088ad2898f)) (q (w 0x1d0427b86b68d77 0x1dcc29487408d6f 0x2c0e08d842e95fb 0x1b62369c5210da5) (w 0x1e02582c52b0a3a 0x8b2362c6c509ee 0x1c1c402422d8a4e 0x1e5420f89928e0f))) (q (q (w 0x149c290877e900b 0x1b6428d86d6960f 0x11ec17246d7960e 0x13dc3bc42e5826e) (w 0x1d6c57c46d98d7e 0x2be614f87668eb7 0x10ba1e1c5290785 0x225429c41f983f2)) (q (w 0xe0403947258e4a 0x1b4a060c0c1018e 0x102c48240c7960a 0x1b4e00b86348703) (w 0x131e57984c70efd 0x31e58280c70ee9 0x265a1bbc3770fc5 0xe7a3bfc2190122)))) (q (q (q (w 0xa3c1db47e393a6 0x3c41ac893c912b 0x241610c899686b3 0x265e03f808701c9) (w 0x2bce27884f30ed1 0x1f8a583c4f90ef9 0xca23f1c2b1114e 0x2b444044b098222)) (q (w 0x1ec4088895512da 0xac445389b713a6 0x1f8a453c42f0846 0x3c44e447e38846) (w 0x2bcc583876a9393 0x2bce0dc820095a3 0xe7a583c41d086d 0x55c23c4b0b8562))) (q (q (w 0x3ec003864c961b 0x1e84456464d801a 0xe8416383b6915b 0x111445642c78736) (w 0x245413c87b4961f 0x7e453c47b58562 0x28b430d826483f3 0x7c1c98814945b)) (q (w 0x1f042008aa68727 0x25f240ac13f1596 0x23c430e88ed035e 0x7a24bec7a1124a) (w 0x96c12e85ed100a 0x96e23d847483d3 0x1e840c084290631 0x18142fe882910da)))))) (q (q (q (q (q (w 0x9760ce84a30a5e 0x9bc0d5816914a9 0x11143dc442983d2 0x11f4310460589e6) (w 0x18940a585ec8c43 0x2a141ac820101be 0x8060e383811336 0x1ee608781310871)) (q (w 0x1cfa05dc0030175 0x20d2402c27905da 0x1edc0ac4835813a 0x10a407787950f6f) (w 0x2b9406844298ae2 0x394137809d0356 0x10a62b8842903d2 0x7e2553c4d90689))) (q (q (w 0x11c3c441f98816 0x2c444888848f13 0x132c21e4ae586be 0x15c4e88726887b) (w 0x224c0bc49d18062 0x3ac3bf4893800a 0x101c10e821f150a 0x33c4e880d2843f)) (q (w 0x22340754407810a 0x1f1a0fec07b03fa 0x8c11847c78196 0xe9e00783a68463) (w 0xc3a1b7c02306dd 0x13f4452430f870a 0xfde1fb8aa0914b 0x251a4a5c4fd1295)))) (q (q (q (w 0x144ef49478372 0x10c6250843093bf 0x1702335c1e10cd5 0x14942ac45c18046) (w 0x28c60e38a308ab3 0x4f2478c52b11e1 0x99c413413d81b6 0x7f604081fc904f)) (q (w 0x98a497c023125d 0x12943fe426389f6 0x1af601186bc8ffb 0x8ba06dc0db0365) (w 0x3c422b41b38046 0x115e1fa8966845f 0x133237dc4a10df5 0x19c3e349678816))) (q (q (w 0xe9e00983a68f8f 0x252a215c4950855 0x4c4ef494b8046 0x75e24a81d693bf) (w 0x15621e1c3f50785 0x159c51843f58a06 0x98e1f982628ab3 0x1bea1f9c9ab0d79)) (q (w 0xd446d46bd84ce 0x20403d80e08df7 0xdd414789989357 0x20aa1b4c2f306d2) (w 0x344137824102d2 0xdca415c09f049e 0x266604f824f0eee 0x5c37d89ab1095))))) (q (q (q (q (w 0x23dc06880cf116e 0x24841ac484b8166 0x80439f89b3015e 0x24cc3d181c7150a) (w 0x33c0fd823e8403 0x28d20fdc09f049e 0x264a499c6310036 0x19ec39349b382de)) (q (w 0x33c0698031145e 0x11f43a54a31810a 0x136c10b8336946b 0x143425684b109ba) (w 0x126440643378a0e 0x143613d84cc895b 0x1d406785b5153d 0xa7c40f87170fea))) (q (q (w 0xd3c3cf862d0c26 0x7c43a787290e6e 0x1d343a882271096 0x1ca60f883448c5b) (w 0x146c31686cd0046 0x1d443a7875309b2 0x7ec415462d8e9a 0x18f20fdc17b0c7a)) (q (w 0x1d2a0fdc1fb1332 0x28bc4e48429102a 0x1cc41a1820b0c7a 0x1d3c3a984d90a36) (w 0x1d343c184990ea2 0x5ec31687490b2a 0x15c40fd86cd0046 0x159c2b6869d0ae6)))) (q (q (q (w 0xe3c575879283f7 0x1d4437f81f1066e 0x184c2ea88310d0a 0x5b43d0862b0c02) (w 0x1b3451480750046 0x12b44cd893d040e 0x49c41887530e9a 0x15cc09a81950262)) (q (w 0x7ec10e826f0ae2 0x137c20987f8866f 0xd0e23e8a6f0892 0x1702209c33507ed) (w 0x297454f4429866a 0x89c0e3823f1562 0x75c3a444498ae6 0x8c3a8847d102a))) (q (q (w 0x1d340b686010a42 0x201433d832889bf 0x12c414b8717065a 0x100421581c90a5e) (w 0x225c3a489390f26 0x5cc0b48adb0a16 0x9b426f874b0356 0x18043a8817b032a)) (q (w 0x1d4c366816d0f4e 0x20c43a681fb095a 0xd0c3a541ab8ae6 0x22b43c9844503f2) (w 0x82c3bf81f102be 0x17e430e81ab04de 0x14840b687a10c02 0x12b422486cd0046))))))) (q (q (q (q (q (q (w 0x1a1441887530e9a 0x12fc2b987510e8e 0x57e2b8833703f6 0x1f341d887931159) (w 0x92c11789e28357 0x7e61348573049a 0x7e4366802312f9 0x9143a5851d08fa)) (q (w 0x2ac20fcc5730ea6 0x1ca2100c17b0402 0x75c215829d0b62 0x1e54200840b0e92) (w 0x1d4437f8587026e 0x180429080230d0a 0x1d4c3a6816d0f4e 0x1e0c09180ef1062))) (q (q (w 0x163409a824502f6 0x1b3401187530a42 0x1d3425681f90402 0x20c40fd815f04d2) (w 0x5dc3ca422f8ae6 0x8bc0f4863c853b 0x1d3425681f90402 0x5ec2b982691062)) (q (w 0x159c2b8815f03f6 0x7a60e280e282bf 0x1d220fcc115085d 0x1d4c3a7874d154e) (w 0x1d9c250871e83f7 0x1ddc53642018f0e 0x100c2fa422f82a6 0xea4396433788fa)))) (q (q (q (w 0x112601186cc8763 0x12b608a888d15b9 0x137e3a484a10e2d 0x7c436b844903f5) (w 0x142e02488d68893 0x1d322c3c495161d 0xdac55845c18f06 0x1df428d87808beb)) (q (w 0x13643c987aa8c5b 0x1d3c3a687510ea6 0x2bcc312472d95a2 0x178a3bbc1c70c36) (w 0x1d6c2f38509088a 0x3c457145e795a2 0xeac2d681248eff 0x49610b8215075a))) (q (q (w 0x10243f1812d114d 0x6742144215936e 0xeae1af83cc842f 0x27442cb860d130d) (w 0x23cc06780d30166 0x165420343ad810a 0x145528630879b 0x28f426944298062)) (q (w 0x271c0e483a1086a 0x10a4157836302f2 0x21406780d30062 0x20a41b74429870a) (w 0x281421e820889a7 0x18c44c38119056e 0x33c04e80d3055e 0xe140428a310d1e))))) (q (q (q (q (w 0xc5618a8294855f 0xabe51882af0851 0x1c6a214c3a31441 0x1254368443d893a) (w 0x149c3a745ad8daa 0x14ac3a547838d9a 0x57c35147878d9a 0x17d439646a38ae6)) (q (w 0x28c455845f58416 0x15cc2b885670bea 0xdae1b58a308beb 0x1a8c2b886a50be9) (w 0x1e242da80e48beb 0x2141d688f3042a 0x15cc2b887470cbe 0x18f210ac5f50d46))) (q (q (w 0x15642c7826f049e 0x8542b985670eee 0x10d44a980de875b 0x52c4cb86350232) (w 0xd6457986250bda 0x2a1435183ad0702 0x52e2b38215038e 0x57c2fa83cd0cbd)) (q (w 0x8562b9814b124e 0x161c44984290e4d 0x33c105821d0062 0x13cc0428a3101a6) (w 0x1d440af87490d3a 0x148401185710e9a 0x1d4c0a589270d9a 0x197a1acc5670ae6)))) (q (q (q (w 0x57c10a8359055e 0x15c42b3814b124e 0x61411e414b8ae6 0x5144c9415f8406) (w 0x1a0419b85e6830b 0x22743ad89910bc6 0x2a0409b81450eaa 0x9a411784c70f9e)) (q (w 0x82c10c826d043a 0x2114033873e842b 0x9344ca4337847e 0x1e8c08483370496) (w 0x2a140e387bf1336 0x28b448243378ace 0x159c0e3833704d2 0x15c42b38214866f))) (q (q (w 0x17fc0af4215866e 0x57e13781a1034a 0x88c1018a39040d 0x9ac0cd8acf0212) (w 0x8543a3870102be 0x2982084c14b0ae6 0x80c56e81c50372 0x514540415f822a)) (q (w 0x57c13682690ba2 0x4544468abf0836 0x4260a585710212 0x22fa0afc03b031d) (w 0x159c22441b98392 0x8562b987510ae2 0x12445e88050e95 0x12c40eb881708fa)))))) (q (q (q (q (q (w 0x9a63438749092a 0x1c5c024815f1179 0x88c07e888f053e 0x13cc3438269032a) (w 0x1ca20afc749092a 0x1d4a134ca6309ae 0x15cc3a6856702be 0x297a0afc1350ae2)) (q (w 0x57c567811310ea 0x1d1c0a5821504d2 0x17bc3d085fd0f26 0x1d3424a80230c56) (w 0x1d443a484f30ae2 0x1d4c08486cd0a42 0x4920afc5730ace 0x1d3c0fd872d09b2))) (q (q (w 0x1e4c34286ff0e8a 0x8c3d0861d0bfa 0x13cc2b8874d092a 0x1b3429087510e92) (w 0x15cc2b387530212 0x1244e2874a824b 0x75c196881708fa 0x205a0fdc4950962)) (q (w 0x1d2c299832d10ee 0x10b414b8401158e 0x65411180fd111e 0x1a1c24a84f303f6) (w 0x1e842fe85670ea6 0x1d3424a862b0bde 0x7ee27985710ae6 0x116456781bd14bd)))) (q (q (q (w 0x57c09281b903f6 0x1d243c980230a42 0x1d343a386cd0ea2 0x15cc2b885670ea6) (w 0x27ea092c1090296 0x164c343867b003e 0x181c49284970e2e 0x8c27884d90986)) (q (w 0x1d3436687510e9e 0x6f436b838b0ea6 0x1a4200841b14c2 0x80c55f8add035e) (w 0x49408a8a41111a 0x52c2b985710ace 0x3843ca41258212 0x13441be82c682bf))) (q (q (w 0xd8c4e381c900fe 0x80e03f884c8373 0x44c55c8a210321 0x6ac1d181b903f6) (w 0x13cc24a85870e5a 0x82c0a587490f26 0x15c43a6812504da 0x159c3a985210ea2)) (q (w 0x15cc08486cd0046 0x82426582de8357 0x20c40dc8997043e 0x5241c5874b1596) (w 0x88c0c68401026e 0x278c0d5811503f2 0x8743a9874d0d9a 0x424092821904da))))) (q (q (q (q (w 0x159c2b885730296 0x186c4a386248213 0x1cfa092c1c71242 0x6ae54280e504ca) (w 0x6e610480711349 0x1b8a0fcca471489 0x27c1b941fb8a52 0x8fc0e280e0842b)) (q (w 0x2ac2dc42198482 0x19d429685b2843b 0x9a60e28242843f 0x3b4112426d82a6) (w 0x1bc2163c73f01d2 0x1b8a16fc6ed0a46 0x1b7a19bc6c70a5a 0xd6637686e31246))) (q (q (w 0x18421d6c3a313b1 0x1c821e6c0ab015e 0xec4de4429853e 0x148e1a78ade8893) (w 0x10641c784290ed1 0x55452a8ac68853 0x38c46f86248a67 0x156607280e101da)) (q (w 0x236a2c7c5630de9 0x2a8c10c803b0016 0xbbc46d459391ee 0x4940d545b98016) (w 0x174654686de824b 0xc8a21ec43d0ec9 0x128438e45e3867e 0x22f221ec43d0936)))) (q (q (q (w 0x19d224dc0390062 0x13522f3c0150a56 0xfaa2fac06d00de 0xad4207467b8fce) (w 0xc17488d10b52 0x1a8e13287a28d03 0x6440c9812f0309 0x1c860028932830b)) (q (w 0x24a2393c3df0c65 0x1440fc47298162 0x2c05b88da83f3 0x9dc13c83228e5b) (w 0x9ec13b83968e7f 0x1d9605888388eab 0xf423b4cb0713a5 0x39420447779262))) (q (q (w 0x1e2615889cf1456 0x211a1b0c36111cd 0xc3e18781c7015e 0x1cb23cac93f1391) (w 0xecc3aa479f85d6 0x162c1e9895c8f57 0x10c10b47bf8fce 0xdce0598372842f)) (q (w 0x272a153c2a70485 0x3ac0af47e380fa 0x37c074842e82bf 0x57e072815e8feb) (w 0x47a3fcc0b112f1 0x4c51d480582a2 0x342406c27d04f6 0x20c2da481591a6)))))))) (q (q (q (q (q (q (q (w 0x106c20f8470903f 0x20c62cc86ae9057 0x20e657a84970edd 0x211600d8017073d) (w 0x197432c85a10ccd 0xe7c42282ba8cb3 0x2402333c0850fc2 0x187423383c30452)) (q (w 0x18bc3d085f90bc2 0x33423e802302da 0x8a6109860a82db 0x102c18587e707e1) (w 0x106c33043f1930a 0xa2414583ea88cf 0x1b7c24e86ec8c17 0x14042cf81828cc3))) (q (q (w 0x19ea2cfc0cd020a 0x19ee4c2840b0616 0x211e36f84a10dd5 0x1bb40b6c2d702d9) (w 0x196c425c6df0dde 0x21361eb82270e0e 0x218a18ac8910629 0x196c4268227055e)) (q (w 0xf5c425484d8ca6 0x199c05d82ba9097 0x2ee042839f0c2a 0x33c422809d058d) (w 0x2ee04280bb01a6 0xd8c42587d70cca 0x213430d87e70b16 0x1b8c32d82270e0e)))) (q (q (q (w 0x2bd441c871c8577 0xaee32d82bb0c2b 0x5b43a646658ae6 0x89c38387170e96) (w 0x424432416d8c2a 0xf5c332816d019a 0x1cda0b6c2bb0cb6 0xaec0b686658ae6)) (q (w 0xaee32d86ee82db 0x1694223ca73088d 0x1bac4fe82bf0b62 0x1ba433b86db0d5e) (w 0x105c24084db130a 0xf5c29c853708f6 0x2494417845d097e 0x334011862b0bde))) (q (q (w 0x25bc4b4895e89b7 0x111c2be471d819a 0x14241b885bf0b4a 0x111427188310b0e) (w 0x27f415f871d0dd6 0x1b9c33b86db0d5e 0x136c12382490dd2 0x1b7c22e84bf07ae)) (q (w 0x17f449285dd02da 0x18ac2f787a10c26 0x8c11387070cb6 0x18e41f383e50576) (w 0xabc05d4247819a 0x196c11387e3048e 0x1bba05dc6f30ca6 0xfc431f4247892e))))) (q (q (q (q (w 0x1b7c12380bb09e6 0x1892157c65b02da 0x25fc1cf80f503fe 0x261420582ab0922) (w 0x1ba443186eb13fa 0x2ec27982af07ce 0x196c0b686df048e 0x19f416e40bb8de6)) (q (w 0x1ae4083888e848f 0x16c4073829b0002 0x91c3a4844501ae 0x24dc1a483bf04e2) (w 0x105c04c80950cce 0x334240848309ba 0x2ec37240018cbe 0x3e420d86248133))) (q (q (w 0x35e2b980988177 0x1ae4108810103e9 0x14e429b80010e92 0x20bc2ee858d0b5e) (w 0x8c31585ef124a 0x11d2000c0cd00ea 0x30407a8a7f0f6e 0x33c3a68001048a)) (q (w 0x42422e822701a2 0xefc16983c1012a 0x24942ee89370692 0x197c06680230402) (w 0xdd41f5830b061a 0x2641eb893706c6 0x35c33d860b07da 0x89c383865b02da)))) (q (q (q (w 0x1f5a000c0d70ea2 0x35c33d80010212 0x6066816d0132 0x404cc6650dc5) (w 0x344019815e8003 0x15ac00040d794a6 0x406034868881cf 0x1b92083c5010e91)) (q (w 0x6000856d01ce 0x16842ee871d0ee9 0x1dec24b8763124a 0x1bd2073c6c5019a) (w 0x43a985730002 0x1d320b6c3f90003 0x5b43724211946a 0xdec2b683b6848f))) (q (q (w 0x91c000816d0c16 0x5b616b89028003 0x162c123c3490b41 0x1e043b6861b09e6) (w 0x10744d142718eea 0x1d2a14dc41b01e6 0x2682157c717093a 0xfa437242dd810e)) (q (w 0xfa600083718c72 0x25fc1cf801d1491 0x105e20583f18556 0x6000856707d1) (w 0x1c6444882470ead 0x2a143d583ea848f 0x195a1f4c285050e 0x89c000880d074e)))))) (q (q (q (q (q (w 0x71c3134001870a 0x187c39243a7923e 0x111e06686150d66 0x168447684d70b79) (w 0x120616b89250c42 0x120226dc0010d8d 0xb2c0f94481819a 0x138e3c6865889bb)) (q (w 0xfb61f685730c71 0x15f60e081450121 0x27722deca891565 0x15f411f45bf931a) (w 0x5444ab457d8482 0x1fc13281ab0f5a 0x45422c82091336 0x1f7c34c41ab838e))) (q (q (w 0x464043863484cb 0xdc05180e08c3f 0x852310c7991362 0x18fe32f8627849e) (w 0xf941f384c10629 0x8fc2ee892c8caf 0x111c3598245124a 0x5b232cc0cd0c2a)) (q (w 0xefc36c85df0bf2 0x1bb406682d70b42 0x132c32c80e781ce 0xf9c1f283d70802) (w 0x27e44c643bf8692 0xaac4bf8a2b0216 0xefc37483f913fa 0x6ac1fc8309062a)))) (q (q (q (w 0x1b7a0d5c3e707ca 0xf941eb885901ce 0x1a841a4840107ce 0x27f432b82ab073e) (w 0x39e0d5841b0982 0x6ac26083f113f9 0x18820d5c6e901ce 0x6ac30f891f0a92)) (q (w 0x28c07240e781ce 0x1b1c07386e48357 0x41f687430cb6 0x1d34432848081cf) (w 0xc5638b87530e96 0x1f721dfc37b076d 0x9542f643f1856e 0x28c070823c87f3))) (q (q (w 0x26342df80a38fbe 0x39e2d580e68903 0x1d4a0d5c0a50355 0x29405142118422) (w 0x1b8a2dfc2650147 0x4cc13740e781ce 0x45c21f845b034a 0x1b341278481056e)) (q (w 0xa0406045df8ae6 0x7042df8241005a 0x1b3412780a3047e 0x196c2b9860b0bbe) (w 0xb61f680e70002 0xc521dfc3bf1269 0xf5c3a186150c3e 0x4366861f14ae))))) (q (q (q (q (w 0x182c2ef86cd0c4e 0x196c07383ed0ae6 0x39c332802d0002 0x3060e080c0805b) (w 0xb42b5863f0d99 0xb61f6800101ce 0x39e36685730d8d 0x1dba10ac2150ca5)) (q (w 0x14dc34687730b62 0x168415f81230a72 0x9cc4fe8091105e 0x91c492844704e2) (w 0x189448f87d70612 0x91412982550a92 0xd2430a874307ae 0x33430d87e70b16))) (q (q (w 0x196c01680e7042a 0x48e2b983ed0002 0x2a0a10ac09f13c9 0x48c3724247813e) (w 0x254060823e84e3 0x1e3449285dd0782 0x185424086a30fae 0x306066824f0c36)) (q (w 0x3041d387d709c5 0xfac18682710c4e 0x41eb80e70246 0xd2432d874307da) (w 0x186c3f3858b06c6 0x1b32016c099005a 0x1f7c12140998ad6 0x48e0a880e08183)))) (q (q (q (w 0x1b94138c56b0059 0x2fc091824284e7 0xafe0e384590c42 0x264138863f04e5) (w 0xb601683ed0002 0x136a04cc6270cb9 0x302138c00113d2 0x30604f8247107e)) (q (w 0x8f449a84cb1439 0x91e0a98481131a 0x90c15f84cb0b79 0x91c05f88b9139a) (w 0x15bc233811d0182 0xb40a983ed07ce 0xc2c180885c817f 0x91e28f86f48183))) (q (q (w 0x1b94530824f14d9 0xdfc26881c10396 0x3041f5846706ea 0xb41f68153017e) (w 0x130420b40bf84e2 0x306205829b0f7e 0x166406b807509b9 0x27c3f189eb019e)) (q (w 0x9c431587ff0ca6 0x15bc06087d70402 0x21641f684c1005a 0x15cc12380cd017e) (w 0xfb41f3802d08ce 0xb740d581248183 0xe9c26089fd138e 0x3040e383810176))))))) (q (q (q (q (q (q (w 0x9c401683ed07ca 0xdec49b40bb817e 0x85432940c186ea 0x24dc1b18559108a) (w 0x11d40ab80c1076e 0x3041f5830b0602 0x19ec305827107da 0x3062b8802d0176)) (q (w 0x1b9206bc51f0ea5 0xd241df41258176 0x8fc04a80a30782 0x28e066824f07ae) (w 0x1f7c3df84cb077d 0x1774051824f131e 0x295c10087d7124a 0x182c06b80cd0c4e))) (q (q (w 0xb405d867b0182 0x2fc1f68271024a 0xa4414983ea805b 0xb40a586e48147) (w 0x33405f80bb0146 0x4366402d8ad6 0x41435f40a3805a 0xb437240bb8ece)) (q (w 0x2fc31f80a2817f 0x1b8c016c02d07da 0x436583ed0132 0x10c2d14001805a) (w 0xb637785f7066a 0x42b383710001 0x26c401b87988003 0x28e06681088133)))) (q (q (q (w 0x9ec1f4853d0999 0x1df2000c00104fa 0x1b0a05fc4f709fa 0x30605f86c109e2) (w 0x35e391849d0ee5 0xe42084c0cd071d 0x3341c64125819a 0x6ae06683c48297)) (q (w 0xc620e0c0cd062d 0x33418d4215819a 0x9c6066860e848f 0x1f92139c0cd0b6d) (w 0x3343d04291819a 0xa6e06687a48527 0x18aa15fc0cd0b19 0x33449242dd819a))) (q (q (w 0xc36066862e8603 0x76218ac0cd0abd 0x33449741d9819a 0x32606680c8862f) (w 0xd1217dc0cd05f5 0x3343fe4319819a 0xd1606689108637 0x1c0a1b8c0cd11e1)) (q (w 0x334577437b819a 0xe0606687c086ff 0x1af21c6c0cd104d 0x3340d9438f819a) (w 0x8b6066822c8367 0x9721c8c0cd0b0d 0x334456425d819a 0xd660668358874f))))) (q (q (q (q (w 0x18121dbc0cd0851 0x5c41e40cd819a 0xf062f0830c877f 0x104021818f124d) (w 0xf9613e850c878b 0x1e721f4c5d90211 0x139435d43eb8042 0x5c39043ed9042)) (q (w 0xb5c09f831a882f 0x2fc2b686f08853 0x5e408a8406817f 0x28c3784179800a) (w 0x2fe05f86c10ad6 0x1dfa159c0870565 0x2c0454407825e 0x2fc3a744478006))) (q (q (w 0x119e2b9874e817f 0x1bc226dc0af13e9 0x3c422d446788ce 0x104509863889bb) (w 0x4942eb85c9048e 0x8c363855b0aae 0x138e14f82d70ca6 0x8c3638a5b0c71)) (q (w 0x138e27180750ca6 0x98a272c0b307a1 0x248426d86f1035e 0x14361d4890684c7) (w 0x1b8403a840104c6 0x201c49085b90dc6 0x214040885b00f6 0x15bc2b288b884c7)))) (q (q (q (w 0x204403815710b6 0x1b942a8826300f6 0x14de345867884c7 0x22a2a8c1c51105) (w 0x285c195455b877e 0x2d403582f28abf 0x138e1a784e28b0f 0x18e22c6c087100d)) (q (w 0x1ec18440a5814a 0x16c632980230d8e 0x54454e88eb0019 0x8c18486c68b6f) (w 0x138c39686e28b73 0x16c40408807070a 0x1b1c2dc82630dda 0x138e37886530046))) (q (q (w 0x138c0ff88af0dd5 0xcc40982430716 0x3440238035109e 0x1b1c42d8263070a) (w 0x16e404088070046 0x702131c5b10ca6 0x1bec07143858b86 0x164c0b58243038a)) (q (w 0x98c3d444e38166 0x98c04f863884c7 0x98e32980230d8e 0x11022c9c8f90355) (w 0xdac18445b1822a 0x20c03e880686d7 0x98c1b586e08b73 0x98e01186c70ca6)))))) (q (q (q (q (q (w 0x249a1b5c34f0355 0x1c43d45bd8302 0x3dc53a4007801a 0x26b2006c0f901e6) (w 0x11432945bf9522 0x177e03c86ae8baf 0x1ab2302cb011285 0xfce1f986d1071a)) (q (w 0xc02305c6010629 0x160418a44c5898a 0x74e0e981e48b03 0x51412681a114d9) (w 0x187e2fc83148c1f 0x147423e82930c51 0x73e03881ce8c43 0x704314c5cb0619))) (q (q (w 0x14a416b85808c57 0x1a5411e4581893a 0x127c149462f847e 0x128c3de463f8a3a) (w 0x9541298a688caf 0x1cec44383588cb3 0x8c18486ac86b3 0x10ae21586ea8cbb)) (q (w 0x199637885250dc5 0x12ce29486290965 0xa7c333c3e90619 0x149c14946798942) (w 0x15b4051467b8046 0x21fa33ec6ef0147 0x6b41114689918a 0xe6430d889e8d17)))) (q (q (q (w 0x5440a9899b022a 0x1a56249830c8d1b 0xc5a234c61f08d1 0x11e230fc4fd036a) (w 0xc12351c2ed02aa 0xe14257430585d2 0x1ab603389ba870b 0x1e2a359c5650f05)) (q (w 0x49c3dd46bb85d2 0x90235ec153031e 0x162360c259013e 0x55c5354059867e) (w 0x2b9c2b38664867f 0x1b2e0d180908ccb 0x52a368c4fb017d 0x64a36cc6791102))) (q (q (w 0xc3237dc04702a2 0xfa61f4870384c6 0x18f238cc8170e99 0x54c239471d813e) (w 0x1c9629687368e43 0x264a39dc3350429 0x4223abc1291162 0x7ac184476380f2)) (q (w 0x98c01189e88ecf 0x1443f587f28edb 0x1d9e3b3876c8eeb 0x98a3b6c10f135d) (w 0x19763b3865d0146 0x2004285815510fd 0x142e0288a47010a 0x126a3b3c0030935))))) (q (q (q (q (w 0xcaa24dc03710fe 0xca23bdc27704f2 0x199a17fc32b05fe 0x10cc1d246678da2) (w 0x298c3ab8208874b 0x204c0b581c713be 0x10ce543806f1362 0x1df6010801f0c69)) (q (w 0x116a3bfc0a30ca9 0x1f6421f82d90a2a 0xf2c29f89b08a2b 0x186c44f84cf143e) (w 0x1e8c00181c705ea 0x9544ad85748f07 0x1e64121814f04b2 0x1e0c4688ad308de))) (q (q (w 0xca417f832b0a2a 0x740438081002e 0x1e8c0028003038e 0x16d405c414f8efa) (w 0x90c54885ed04aa 0x4343d1846f0f32 0x71c104801911a2 0x1f2c50f478d8efa)) (q (w 0xbfc19587830f1a 0x53c10480190232 0x53e3be87a3038e 0x16d408683f90171) (w 0x33205cc1c70412 0x1bcc37786e30a3e 0x1a942fb86eb0dea 0x2e4040855b124e)))) (q (q (q (w 0x11bc3cc82431522 0x140e388d10816 0x145205cc7a30efa 0xacc05c87830232) (w 0xbfc195832d07fa 0x15ac3be81c70652 0x1e8c0a78565143e 0x33600c86d28173)) (q (w 0x14fc3d681850c5d 0x133c50f851109d2 0x2e436f414f838e 0x1dfc051865d019a) (w 0x15440b586ac8173 0xace05186de830b 0xfe6288895b123d 0x186c48a80d1088d))) (q (q (w 0xfe411280f3029e 0x5ac0ab80330076 0x2640ee899b046e 0x53c0528242829f) (w 0xe5444f414f838e 0xfe619588bd0c36 0x133c4a384210c9d 0xcac1fc810f086a)) (q (w 0x24840b580330076 0x71c0a780a51026 0x17b442140a58132 0x71c409816b0eae) (w 0x287a0a7c1e10252 0x5ae0e384cf0a7e 0x10d42f688030b4d 0xe4018832b02d6))))))))) (q (q (q (q (q (q (q (q (w 0x81409481e1029e 0x71c04c80a50412 0x78c28882248133 0x106c04c80e50866) (w 0x71c10482050252 0x26c42fa80de814b 0x29444f816b04f6 0x2640e38209040a)) (q (w 0x39413d889e814b 0x4a63cc86ad01c2 0x227c0b583991335 0x11bc02988bc82d7) (w 0x266c346810f02b6 0x17b42a8807b132e 0x39421981e7030a 0x294094816b0836))) (q (q (w 0xa3c51340538132 0x14c288854909de 0x18c0f3853f15da 0x106c072843300ce) (w 0x264052812902d6 0x71c05180b90566 0x8240a789b080a7 0xa9a031c1c7040a)) (q (w 0x3d454a40998166 0x131c2b382de814b 0x4a635680d48173 0x191a0a7c41f1365) (w 0x14ac376415b8152 0x1594063416b8d8e 0x2bec39b41858f0e 0x78e0fd86ec83c3)))) (q (q (q (w 0x8fc05480b30c65 0x7ee12786408153 0x1f2c0fd851d0c8d 0x1d0c0548185049e) (w 0x253c054c1850f96 0x61428e86ec830b 0x147434140a98152 0x2c4ef4185802a)) (q (w 0x876057821c83f7 0x1cea11fc2670cad 0x1d5451542a7892e 0xb7e24a888e8567) (w 0xc3a1fcc4f11185 0x14a4199430f8006 0xff600585868667 0xeda1c8c4f30721))) (q (q (w 0x143c743b78da2 0x111e251859e8867 0x1a214c0230851 0x13fc33c400781f6) (w 0xe1624b838481f7 0x148a24dc0310935 0x14438644c78a52 0x145624c85a28a23)) (q (w 0x12ca291c0af0b6d 0xcd412e44b3893a 0xb6131802c84bb 0xb7a2adc153031d) (w 0x146c1fc42df89e6 0xcce24e833287f3 0x1882133c267088d 0x3c18244478926))))) (q (q (q (q (w 0x126e001849a860b 0x148a263c4f9098d 0x13fc25944f9808a 0x976021825c8967) (w 0x123a016c4a50059 0x14a4384448f82ee 0x13c58445238dfa 0xad43ee8ab50262)) (q (w 0x2b415b80e48b0f 0xd7c57288850742 0xc3da82b28b3f 0x153c20488c50562) (w 0x1e2c4ea83268a9f 0x169e1248a428b47 0x1b32164c2c90749 0x104a1d2c7530a42))) (q (q (w 0x1b92209c4ff0c52 0x28c32945b78146 0x3160ba80c48c43 0x288a0bac2590901) (w 0x56212cca110262 0x49c49d448194e2 0x1d2c10885808c5f 0x18aa108c7370e2e)) (q (w 0x205c0e0462b85ae 0x118c2fd81c08c83 0x191e0d386ca8bf7 0x193e39184a10ed5) (w 0x78432bc5650e85 0xf444dc83d483c3 0x11c40a784788cf3 0x55c3b8898e829f)))) (q (q (q (w 0x2b4403468d85da 0x234446346cb8162 0x1b2c058801d003e 0x14406880d30166) (w 0x6ac2c282308da7 0x1bba118c34f036a 0x12ee18b84950976 0x1bac25d81af15a5)) (q (w 0xcdc11886f10882 0x209409b846f0d8e 0x20c0c987bb0dc2 0xb4c403801d1572) (w 0x1b8c19283290b06 0x34404a87750da6 0x144069850b0d5e 0x7c39588068977))) (q (q (w 0x34c06887750976 0x125437544bb80a2 0x226c1b345858dde 0x1c3657c871e8da7) (w 0x1bc2359c6b30dad 0x28c378c6c70a4e 0x1cee29086f48e57 0x52a3aac3dd0f0d)) (q (w 0x15ac1d247578692 0x19c07284d48ee3 0xbbc1cd83cf1472 0xbbe1d5835f126a) (w 0x5923b8c5610ee1 0x1df622283f70b86 0xe3e021819d071d 0x1bbc37589db0de5)))))) (q (q (q (q (q (w 0xc542e482468f07 0x1e360f182d70f17 0x12aa3c7c2d70381 0x19841e044ab88fa) (w 0xd66368866506b2 0x1baa0d9c13f0365 0xf0619b86ef0722 0xc22368c11d12d9)) (q (w 0xd43c447998146 0x1e263d988090652 0x1e7637785f70ff5 0x1e8656888b30f99) (w 0xbe617c82fd08c5 0x1bca17ec40b0be9 0xacc4bf47a38ace 0x1e9620582ab059e))) (q (q (w 0xa1c4078a0913e1 0x4fc11f47a986ae 0x125c2b186ee8f57 0x237c37a47b38dbe) (w 0x147c09b85f70802 0xc540c181810862 0x171c2e488290bde 0x41425282630b9a)) (q (w 0xa9c2b786ee8863 0x1bb2218c29f0862 0x98c1dc84310f1a 0x194a218c29f094a) (w 0xd40f1816b09ca 0x1bb4294851d0fd2 0xd9405688fc8a53 0x13522e3c6df109e)))) (q (q (q (w 0x22122e6c7df11fe 0x1e2a3c6c6e90b72 0x98c3758a8d09fe 0x15ac4b7478b8dc2) (w 0x171c02086e90f16 0x1b1c4f685cc8f6b 0xf643f487b50a42 0xee436e86e507ba)) (q (w 0x162a3dac3c705a6 0x1bbc3d985691046 0xc441e387b5092e 0x27b440347b38b8e) (w 0x1dc23dac3d506ca 0x1df435786f300c6 0x17dc19a8413071e 0x1ed23dbc2630dde))) (q (q (w 0x19543db47b38f66 0x6c22087b58dd6 0x249c44580170032 0xf3c1b28a7b100e) (w 0xc4437080410f66 0x5c3da47b38b8e 0x12c493804d1116 0x1ed60208005109e)) (q (w 0x1ed23dbc3dd0dc9 0x1b8400187b30816 0x1b8420982ba8f6b 0xaee188888b04c6) (w 0xaec3deca8b0dd5 0x1b2c00c801b0096 0x1eca3dfc5c70082 0xf423d9c40b11a6))))) (q (q (q (q (w 0x211c3c582d30b36 0xc4402087bf0f66 0x19c43c6459b8b8e 0x19c61af86310d96) (w 0x132c519817708ed 0x148436384db067e 0x1b943db83df0dea 0xcc01a83d507a2)) (q (w 0x1b1a23bc6710b36 0x17343db873b8e76 0x11dc4038365079e 0x19c42cd86dd0f6a) (w 0xcd43be87bc88ef 0x1bd42b186ef0bee 0x1dc449385210de6 0x6400d804b0d8e))) (q (q (w 0x166c23b86cb0166 0x1042e386710dc2 0x10c621886e488ef 0x145422285610de5) (w 0x1bbc2fb8105066a 0x33437a858f0d5e 0x1bac02083370a3e 0x1442780191516)) (q (w 0x98c02589270dc6 0x17da066c01b08ee 0x1bac020838d0caa 0x12c49380191516) (w 0x1bca066c0cd0036 0x98c32a83c114b2 0x18d44b1820b0746 0x1b741cf80cd0d5e)))) (q (q (q (w 0x6c54580170006 0xaea066c4770032 0x10c43578635066e 0x249c06686e109fe) (w 0x11dc025884f0dc6 0x1bac00b80050082 0x194c00c801b1516 0xaee1af8630819b)) (q (w 0x194a1e0c7df13dd 0xa8c2bb443188ee 0xd441a683330052 0xf0c12382f90582) (w 0xb5c3c785a10806 0x178418a85f90b92 0x22641204029861a 0x2574185849108d6))) (q (q (w 0xe9c1c381f48547 0x10b406e85eb041a 0xafc2d783150f4e 0xb061a085f681bb) (w 0x11e217cc24b1431 0x2832172c47105ca 0x144c3b4434d85da 0xb3c14a4351886e)) (q (w 0x27b431142cf9416 0x1e4432943878142 0x24321e1c0a3100e 0x592216c6ef0bee) (w 0xf0a0b2c4990c16 0x17fa23bc0050006 0x107410382090266 0x145617085a889ff))))))) (q (q (q (q (q (q (w 0x23022bbc5d90295 0x14c0b5458f802e 0x166e05183110172 0x2e405481c702d5) (w 0x21c09545a18146 0x4ae39286cc810f 0x2b4c037806b00c5 0x14a037c1c7113e)) (q (w 0x178c15145c78622 0xe541aa84750a86 0x17944bd8157016e 0xba4415800f0f3e) (w 0x11e42a880e48547 0xf5403580e08aa3 0xa8c2a8823711ee 0x2e433282e908ee))) (q (q (w 0x1f1c3bd42a38b8e 0x11dc2a880e111ee 0x171c05c866505d2 0xa8c42082a30d5a) (w 0xa8e2e386650172 0x12402c868d1465 0x150c0bb830b1012 0x103c120864b0486)) (q (w 0x2dc394835508ea 0x17944bd8157161a 0x20ac051800f0f3e 0x2d4134405985d2) (w 0x103a134c47901ca 0x146c3a745438eda 0x152c13083df0ea6 0x19ac008854308e2)))) (q (q (q (w 0x23dc1e8821901c2 0x9a40a6882b0146 0x199417482a300b2 0x5362e380b908ee) (w 0x1640a680b5100d 0x171c05c86650546 0x1cac02cc4770146 0x283c05187b6816b)) (q (w 0x2d40e480a905d2 0x8661bb8204829b 0x1dc41b284d1029a 0x2d40e480a900b2) (w 0x53602c80a3066e 0x14ac2a287c50e11 0x19d454283e51036 0x2d40a6821f01c2))) (q (q (w 0x53602c877108ee 0x19d429585550029 0x86210fc21f01ca 0x1ebc26884750a8a) (w 0x2a43b8836505d2 0x1640a6821f0392 0x164051833708ee 0x11d42a08a0e8433)) (q (w 0x2e436b866505d2 0x11dc0a6821f0432 0x27cc46b414d80b2 0xf4401b803102d6) (w 0xbac02c80a30756 0x235c1e4844a8063 0x102c218864b064e 0x28c018859b060a))))) (q (q (q (q (w 0x2d40a682eb001e 0x107c2388618816b 0x3e420d80f301ee 0x53402c82eb016a) (w 0x28c02c8336816b 0x28c05a833681e7 0x19c47e40b580b2 0x1f2c34140f780d6)) (q (w 0x16423b86750a42 0x3e605a80f301ee 0x3c1f084310d75 0x235a0a6c2e91056) (w 0x20ac182840b0862 0x21403b421985d2 0x28c018814d0432 0x3e407980b500b2))) (q (q (w 0x1de02c80a30de2 0x16406387550061 0x179c03b80b901e6 0x1dc05c80a90392) (w 0x2012018c47700b2 0x1b4a02cc0030092 0x15a42b5832911a2 0x2d628e869480ef)) (q (w 0x18e2079c0f110f1 0x12dc21c40f9955e 0x53608b88c50322 0x13341e7853d0b15) (w 0x8662fa83651046 0x2aea10fc01d11b1 0x10ba130c8c5022e 0x64a134c4390266)))) (q (q (q (w 0x44c06a82090472 0xa7423942a38096 0x20c03e8610853b 0x2b405988b485d3) (w 0x25aa182c8850b3e 0xc1417480b106be 0x2fc3eb84f70ec2 0x7ac281813509fa)) (q (w 0x29241ca8a3a860b 0xd8c3d1896e864f 0x234c46287a90c22 0x140c09a84f70ec2) (w 0x1f5c27e80bf0816 0x17d406a437783d6 0x233c41f43ab80fa 0x34c04182e9064e))) (q (q (w 0x102c1bb83ab09ee 0x4d427e80bf0fae 0x342193c1eb0a06 0x4d427b8083079a) (w 0x34c19383770a06 0x544500432786ee 0x18da1bbc33b09f2 0x4d406982e91496)) (q (w 0xeae27b81eb0a06 0x18421e4c56f10c9 0x13402382e9140e 0x7ac2b2886487c3) (w 0xe1422f831a87cb 0x1144938335033a 0xf2220fc0410aae 0xd4c2c943c983d6)))))) (q (q (q (q (q (w 0x50c308827f00be 0x16ec2f984ab0096 0xba42ee85fd124e 0x67c0ce85e90b22) (w 0x9d420f85c510da 0xcd42fd878f070a 0x1b141e4877908fa 0xf8439182d707ca)) (q (w 0xc9c3b983ab0082 0x19b43eb83050d6e 0x140427b854d0aa6 0x2fc0f58503026a) (w 0x143c4b340bf89fa 0x67e2b686e48287 0x41a13fc69b017d 0x41e0f587d70ad6))) (q (q (w 0x22bc00f82a30b29 0x38a151c1150b62 0x9b420a87bb0096 0x6f4569426d93de) (w 0x624575821485d3 0x170c29743058082 0xa7444b822e864f 0x23f4332422f82a6)) (q (w 0x7c468429d8172 0xe1604e883e86a7 0xeae00e80170f75 0x26ba1e4c3a90ec5) (w 0x5c44ab43e1822a 0x28c42d88a887cb 0x23841f2823c883f 0x194a1f2c115031a)))) (q (q (q (w 0x1eec0e2844b94f6 0x201a22fc0a3022a 0xf9403383bf119e 0x54c22f882d13de) (w 0x110c18243bf8146 0x28c225887e860b 0x112e03d865287cb 0xf9641680a307ca)) (q (w 0x55422fc9ab0ca5 0x20b405186dd07ca 0x125c31482a687cb 0xae416284bd0dde) (w 0x64443e8041052e 0x4cc54986df08d6 0x89442f893f0c5e 0x258c16381db00da))) (q (q (w 0x194c2ca84151472 0x45436e82630a0a 0x219c1df86f107ca 0xc1425842c58146) (w 0x19ec18a85fd0b92 0x6542338497066a 0x11ae27686de860b 0x63432386ef060a)) (q (w 0x88453a81491536 0x98c00581bb05ee 0xf9436381150dd2 0x1bcc43383bf0de2) (w 0x194a182c0a3058a 0x86c2b4868b0fb6 0xc140e880f101ea 0x45436e82c50de6))))) (q (q (q (q (w 0x1a7c05183bf07ca 0x4cc0a342c58146 0x28c256818d156e 0x5cc4344305822a) (w 0xc14098809714ea 0x1ba4547840b037a 0xc161f281150146 0x2440dd8a7f0ca5)) (q (w 0x28c1f286e90dba 0x24240bc805488e3 0x404002800b00e2 0x11c407a82f703a2) (w 0x101c1f2811510fe 0x269202ac3bf060a 0x55404b81bb0b1a 0x28c374840700aa))) (q (q (w 0xc141f283bf022a 0x115c30383bc80ab 0x1bba0bcc301062e 0x1b8c0bc84970efe) (w 0x218443e88c9052e 0x4cc36f84010de6 0x2424036893f0442 0x1040dc89a50122)) (q (w 0x4040ed81370292 0x154256818d0322 0xc1423386f1058a 0xefc36383e5035e) (w 0x1a7c08a86e904c6 0x76c11240558146 0x406051869f095a 0x22bc123820314f9)))) (q (q (q (w 0x15437681150dbe 0x28c34f85b1052e 0x124c18a85c909da 0x40428285170fde) (w 0x1bb4211826303d6 0x231402087ed0172 0x1a7c25680550716 0x145c1cd41018146)) (q (w 0x1c4080886110ce 0x12b40ae80eb1472 0x1b740c38033118a 0x1541c587950fda) (w 0x194a080c0a30d3e 0x28c099c8af0fc2 0xcb44fb4179822a 0x1b8417d85fd0962))) (q (q (w 0x1fbc24981790812 0x108c13181eb0a0a 0x1fb422184670dda 0x6440ca80550716) (w 0xc051869f022a 0x4ce48e813282f3 0xec0bc842f0972 0x6444638003006e)) (q (w 0x1fb408a87950202 0x28c34f80550716 0xcec3dc8ab88203 0x8cc11c85ff09fe) (w 0x1ba436e8101028a 0x1541c587ed022a 0xcea080c0a30d3e 0x29dc07681dd00ce)))))))) (q (q (q (q (q (q (q (w 0x5e605186dd02a2 0x57605187ad02b9 0xec25c80330265 0x1fb4134815d0446) (w 0x238400f893f02f2 0xe2c2d88101105a 0x28c34f811500aa 0x88c0fe86528267)) (q (w 0x1ba410d809714ea 0x238449f882d022a 0x1a7c02a838b0202 0xdc09940978146) (w 0x24fc0bc809702ba 0x40441688e1003e 0x1541c585b1022a 0x21fa04bc0a30d3e))) (q (q (w 0x28c34f80970bae 0x40422580ec8203 0x1b7421781a314ea 0x1a2412c8115031a) (w 0x1a7c04b80550716 0x28c22541018146 0x57619382a68267 0x4cc40380490dbe)) (q (w 0x7ac08085050fde 0xa5c3f684430846 0x1541c586890b62 0x6340ca887f0082) (w 0x28c34f8115012e 0x1bbc0ae846a8093 0x290441681db0c8e 0x63402081950092)))) (q (q (q (w 0x110c14b809710fe 0x1ba41c587ed0b62 0x28c02a869f022a 0x194c05186ce8093) (w 0x28c024869f022a 0x1b8c48586e0812f 0xc54379833309ea 0x17142e4851911da)) (q (w 0x98c18882a70726 0xdea080c2970926 0x1bcc19686f509ea 0x16dc2b584490aca) (w 0x40436f82b10dc2 0x13240b580370076 0x23844cd83eb1472 0x4c4097840110fa))) (q (q (w 0x1bbc0d687b90c5e 0x15437686dd04c6 0x21fc0b481370092 0x45404b8191032a) (w 0x22a04bc0a30d3e 0x2c0018915107e 0x25a045c03b006e 0x18d204bc0a30caa)) (q (w 0x28c36e88c708be 0xc4c08441018082 0xc3420085d908d2 0x22c33086df115e) (w 0x1bb413180750752 0x5440b58003026e 0x21fc08a80490202 0x15434f80970082))))) (q (q (q (q (w 0x22e05186e109ea 0x124416862f028d 0x1a7c08a819110fe 0x15ac2db41338146) (w 0xc099808b0de6 0x21fc02480550202 0x1a7c08a80970082 0x1a8431740558146)) (q (w 0x45402081910146 0x6f4350882c8117 0x5a402a808b14ea 0x25c020887f0322) (w 0x124051869f022a 0xea427a83e88093 0x22e05187c880ab 0x222c09f8aff0305))) (q (q (w 0x25e07e826302f6 0x1b8c47284e301a9 0xa5c084841100ea 0x141c1058443086e) (w 0x1b7413184d904e2 0x219c37084670dd2 0x1e72080c0a310b6 0x1b7c08086f30ad2)) (q (w 0x17641bf86130bfa 0x22c04b86c70dea 0xafc414838b115e 0x222c433870304c6) (w 0x1bb437080b902f6 0x28c001804908ce 0x22e05186e10a1a 0x111a04bc5f706dd)))) (q (q (q (w 0x7da080c4f109b2 0x6042ce87ff0596 0x51e201816c8267 0xd1411683bb0989) (w 0x148427b84d9036a 0x5b6545846682d3 0x5e613e82791559 0x1d020c1c0790d7d)) (q (w 0x424092834f0752 0x63621081de830f 0x119a0d1c3dd079d 0x162437b41bb89aa) (w 0x1c120e8c27704f2 0xd242bb41db9602 0x77e19a838e83bb 0x19b20fec0ab0cd9))) (q (q (w 0x19b2101c8eb00a2 0x3aa0fec1fd0fe6 0x5c44748acd009e 0x1c445018241113a) (w 0x1912027c1fd0406 0x13e027866d013e 0x1e820b8c0af0cd9 0x71c22c861100fe)) (q (w 0x1fe3eb8ad10f9a 0x1fc0fec17b0091 0x2112101c04f02e2 0x64c25b813112ca) (w 0x18444b0811707e2 0xdf44c1420b8e22 0x28941cd84d10a7e 0x82c1b1806700da)))))) (q (q (q (q (q (w 0x1fc10180c10faa 0x1b0a03fc04f02e2 0x2b420b8c1fd017e 0x1fc0b887d71026) (w 0x1d8427c866c80ff 0x2bf431541719406 0x23a20fec7730e82 0x23ac44e42038096)) (q (w 0x1f7c336804b0406 0x90c501824102e2 0x28c37941718e22 0x140b889890407) (w 0x2894308420b8482 0x191c56a421b8416 0x51c29887790052 0x1d8434b875f0e1e))) (q (q (w 0x6bc16e86090986 0x17e420182d708c6 0x26043794029862a 0x6fc39180290f02) (w 0x119c3b5820b0c22 0x1fc027864f02e2 0xa417987408053 0x82c30880710ee6)) (q (w 0x14e43c04029809e 0x1ccc1b083d70a96 0x1af40208247053e 0xb4c23d8177113a) (w 0xa45568a1d0e42 0xc3414985cb0c3a 0x193c3b5807f0e46 0x6fc0b8840f009e)))) (q (q (q (w 0x86c122820b0c22 0x18b416186448053 0xc240b880290cca 0xa61058611038a) (w 0x5c401482030a8d 0x183c37940298486 0x246c379404f8e22 0x13c44e40298052)) (q (w 0x54c01481531406 0x19b402583cc8053 0x1e6437940298052 0xcd42b88778809f) (w 0x1c41da81fc80e3 0x1bcc05186c3017e 0x11439180d70c22 0xa402080510096))) (q (q (w 0x1f7c05c4029809e 0x13e00580050152 0x19b2038c9cd08cd 0x14fc4c1407f8052) (w 0x17d4267880f0502 0x40437740bf8396 0x1bba06bc6f50dda 0xa840e041018856)) (q (w 0x25bc2758966828f 0x5de021867e82e3 0x119a0e2c86908cd 0x6f423341cb86be) (w 0x70e0e18466837b 0x119a0fec4e908cd 0x13342334203899e 0x86e26884668417))))) (q (q (q (q (w 0x119a110c40b08cd 0x12fc1c542238fbe 0x8ce2658466845b 0x119a11cc35708cd) (w 0xd74233424786b6 0xa8625f836c84b3 0x119a161c36508cd 0x71c23342c586c6)) (q (w 0x7260e48466838f 0x103a165c4bf10cd 0x227c23342f7897e 0xc16411846685f7) (w 0x119a189c58b08cd 0x18d423343179256 0xcee4b78466864f 0x119a1a2c97308cd))) (q (q (w 0x203c23343578f36 0xd764b8846686b7 0x119a1afc4bf0b29 0x278423343639042) (w 0xdb6504846686cb 0x1f4a1bec95f08cd 0x12fc2a3437f897e 0xa0614084668717)) (q (w 0x119a1c7ca7908cd 0x1894233439389c2 0xef632484668777 0x119a1dfc4bf0cc5) (w 0x28ec23343cd92ea 0xf5e4428466879f 0x119a0fdc1fb08cd 0x2b4c23343dd95c2)))) (q (q (q (w 0xfa64f9846687cb 0x119a1f5cad908cd 0x12fc39843f19586 0x101e25f8ad08807) (w 0x1b5a204c96708cd 0x12fc1db440b897e 0x103e25f8416876f 0x119a0dcc4bf0371)) (q (w 0x12fc34044118ab2 0xc3e1878466882f 0x302210c4bf0e59 0x423340c1897e) (w 0x10ae2be84668003 0x119a21bc80d08cd 0x99423344478fc6 0x1126409846684cb))) (q (q (w 0x16fa1b4c4bf06d1 0xfb4233444b897e 0x115e547846687db 0x199a22cc4bf0db1) (w 0x14c233445f897e 0x18e031846680a7 0x1832231c4bf1315 0x12fc332446b897e)) (q (w 0x2e625f80b888e3 0x292255c94108cd 0x12fc33c40a5897e 0xd6625f8358895b) (w 0x119a0bac17508cd 0x12fc36842ef85de 0x12de25f86b28963 0x119a25cc7a508cd))))))) (q (q (q (q (q (w 0xba423342f985f2 0xbf617e846685d3 0x119a167c2cf08cd 0x33423344318862) (w 0xa8e25f82a2819b 0x119a1e0c3c108cd 0xfbc23344c98f52 0x73e25f81ce87df)) (q (w 0x119a14ec4bf0539 0x864233406f80de 0x50e0a184668433 0x119a265c6c908cd) (w 0x21bc23342bb8576 0x22e25f808a899b 0x119a05fc0bf08cd 0x1e142de417182e2))) (q (q (w 0x12fe4f3863c88cf 0x8ba267c04b1499 0x38c07281a904a2 0x54c05580af12c2) (w 0xbdc1e0425182f2 0x106c2f684f91236 0x94450181790c1e 0x15c411744d182a6)) (q (w 0x54c128898109a2 0x48c12044d5899e 0x2642d944e18502 0xcd42e581af0f1e) (w 0x19fc301830d04e6 0x185427b8213002a 0x23cc03a8673030a 0x11402880290612)))) (q (q (q (w 0x133c06880cf0082 0x159c2b884d50146 0xa6267821d0ada 0x201a04cc4cf0439) (w 0xa647984cf0052 0xa20c2ca990ce5 0x47a014c099107e 0x266001804502aa)) (q (w 0xa6a08fc1b504e5 0x87610d87d509ae 0x86a26ac2891129 0x8e409044e3835e) (w 0x268a1cbc3970f12 0x9d423444e9845e 0x13ae03e8a3688d3 0x78e23880cd03c5))) (q (q (w 0xa9c213843f0dd5 0x20a42e5844308ce 0x98c15f830d02ca 0x1a7c25385f7094a) (w 0x2cc2074427866a 0x6419382cb1152 0x10fc3c14467802e 0x17f412b84ff0d36)) (q (w 0x70409b886d1546 0x22a425682d30636 0x11c428d80b30dea 0x98c1938467084e) (w 0x6c00b84a50082 0x1a7c25385f70032 0x95e427833514f6 0x78e00b895903c5))))) (q (q (q (q (w 0x2094119855d02c9 0x2cc15d82f30d32 0x6c001831104c6 0x33442783350032) (w 0x1abc0f1838d0dd6 0x1a7c25385f70082 0x9fc18a42bb94f6 0xaec371878f0b92)) (q (w 0x10413180cd0dda 0xcd453d869f094a 0xaee0f186af109e 0xaec27e89c302c9) (w 0x1abc0f1838d0dd6 0x6400d804104c6 0x29ec34f84a70bee 0x78e12b884f066a))) (q (q (w 0x17f4045825b095d 0x11c420982930dd6 0x112421086e10596 0x12941888263083e) (w 0x1bb2045c33510b6 0x70423d846108ea 0x17f42e5817f095e 0xafc149830d1052)) (q (w 0x129c2fb84a504c6 0x14a20e0c3350d3e 0xcc01a846307d2 0x95c13f81c084af) (w 0x17dc04586af10b6 0x201c01a8033094e 0x213c53d869f03c6 0xb9429441c18082)))) (q (w 0x90c23188f50466 0xe34370813300ea 0x1bac28081df020a 0xcd404586af0382) (w 0x216c01a80330bee 0xc4425281e3100e 0x129c53d884f0d3e 0x45c04104c6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,995415378846400626),(3,8412526041763293757582),(6,1876160),(8,1026919682631073939),(10,1053922586415644778),(17,516155),(18,225993278109537287556041821817481411195216556070158342),(19,129208119705714),(20,118210050777247),(22,8855301903688946540582),(23,56221839824645732097507474),(24,13893034107),(36,15503646766),(39,1053948977983152251),(41,102816619053134),(42,58032940892052219406893078),(44,8486434621845811880075),(45,117659959279767),(49,842273745968218226),(50,72846525446946367144100034),(55,8338910223695779127410),(56,842266599142613106),(59,616565171852178573245583343758),(63,1116995523670302840),(67,968389382498607239),(69,7084391984855759577201),(70,8707921672962785788108),(72,1026919683100868776),(75,91282754682809839562121230),(76,8671005642625087955083),(81,1581239),(82,9334894774494520754291),(84,15704932475),(90,15790975941927567712318),(92,15704481907),(93,8855473083357954695207),(95,1117016964952383602),(96,136351656632435),(98,623988277804297955955510034580),(99,138554170097787),(100,4243233078742872473638),(102,1058451475146006642),(107,623994323982949520452337778748),(108,1117010367546597430),(109,2028404386284037923462673126735878),(110,6127193109887676862546272231309878979940887817534254212235298),(111,873790146729820294),(112,873792345753075846),(113,873796743799586950),(114,124804368777350),(115,1523770),(116,873791246241448070),(117,873793445264703622),(118,873797843311214726),(121,131954281717937),(123,1058466322848080019),(124,156),(125,36876037923889975262691350),(128,108207716328598167253434438),(131,15436013623),(132,12618104419557713690646),(136,1117024664621293736),(141,819750800968704134),(142,8412728726839155589314),(143,2474746160255451018338861972906006),(144,8412728724089973891266),(145,7158178969948368552070),(146,12618104419007622332438),(148,6936818032266620067982),(149,123159933567099),(154,1753174),(158,247607957310063223079140941863),(161,9187537021627946123378),(163,3724374189013255139572726779368664047034712078),(165,12618104419557713788950),(166,1085494518957334663),(167,1058470170803470504),(172,837765199746654346),(173,1135027515171233916),(174,4169432578455012507662),(175,76171182131329593450250374),(176,106115489988665),(178,302093037066743997640271593519),(179,128452353101016640017219596),(180,2535600816706641872498391851163703),(181,128655746875515),(182,1058472919313989746),(184,623996741871657937073822146674),(186,76471716269595242729095282),(187,7600716159789226647567),(188,129205704024239),(193,1080963973643952151),(194,7932816104309470052406),(195,846825948315328119160984616982),(198,134702188298408),(205,68915893012529460567990440),(207,2040032),(209,1139534415481421978),(213,12765696388194831515674),(217,302093036956077033001578782746),(219,2312442300355490579888528234397714),(220,7785363769252576936051),(221,124258908258418),(222,100617462112370),(225,99517816004722),(226,1062978720179241074),(227,102816619585650),(228,100617327632498),(229,120410953375858),(230,837769598330101906),(231,950359589014364275),(232,132506252238926),(233,594277717488728188311731126412),(235,13577348635934797389872),(236,544999332425383991),(237,15570853990),(238,15828256739641262792726),(239,4169428079254035685423),(240,15705260155),(242,8117522242974917017740),(244,7158178974346951868550),(248,136354475982937),(252,7637740263871517638790),(253,134150553231474),(254,139104664068210),(256,131956832059503),(257,134155586650226),(261,134155586912370),(262,123617129618052973334986786),(264,5111761502069503500065463886921770),(266,12322920481182758518798),(267,4612194984014454939695),(268,1117016967099867250),(269,134154512908402),(270,2765583721219808321520590669933612880617783352),(271,127008760848519),(272,129208120270962),(273,7158178972145177116786),(276,571996609764109550678333382678),(277,65894353330339971014918343),(278,15705333875),(279,9298240006267967332527),(280,2474738725360811892185242351779866),(284,118211795902578),(287,11142297321521979711530),(291,120410819158130),(296,71031513187841264158204038),(300,117112149532786),(302,36876406930837839584673839),(303,126456051982451),(304,9150666051479267565703),(305,1572927),(306,579414578187675272741955616882),(307,4501469454986473979918),(308,9150666051479267647654),(310,581890458266286577235151544474),(312,37783396492997435614281784),(313,302093036955874368819055443990),(314,194621209362531),(320,846779544618819698),(328,36876702105755819467792434),(329,1860053724233056318),(333,302093943945630209039195947064),(334,945869731537051763),(336,981902380672106611),(337,571996610354788219239751999603),(339,1504264403250888718),(343,128657894522991),(345,972895730300936330),(348,963883583378350214),(350,1035945575462789254),(351,1945622117153095742),(352,8301976199303757439023),(353,120410684416114),(354,118211661160562),(355,74960559017599351705911430),(356,131957033328807),(358,128104850071694),(359,71032915325061543570718834),(360,118211594494102),(362,100615985414279),(364,127007620407462),(366,1891578921624649790),(367,13208413754460270542886),(370,39050656700914261128406907082330464270),(372,68312352552513623454531698),(375,71032509456158976296632434),(376,981897982156300426),(378,1053962173263995018),(379,15436898419),(380,869297544567799922),(381,1017928977057505394),(382,1058472916428152946),(383,113813212414094),(384,1873564523115167806),(386,1017933926604423282),(388,12550848575),(390,1927607718643613758),(391,7932942225441410867314),(393,9298276030116244635762),(394,1909593320134131774),(395,71031550081331611405697138),(396,36876702132791713634910270),(399,1053968769527734371),(402,932356186829086879),(403,842273746773524594),(407,4746653365566915461945481910894726),(409,13355924648408021327914),(411,119859653853307),(413,623996741871657937073956601970),(415,1058449279075737739),(417,34714767716475112885402438281566097306805923577890),(418,1139534964968824946),(422,1058459725174530187),(424,1080990919330308294),(425,8670956116771471474823),(427,1058473471284658290),(428,579421832443650278667359600666),(429,124259109585010),(430,1062978720179503218),(431,8523233532200489115763),(432,990912328974688403),(433,9003029041347177382002),(434,614090803705735665615608791154),(435,981902380739747986),(436,579422134970316159343226077299),(437,104576584920183399508426778),(438,124259378307186),(439,11142315338119512449038),(440,4353913519544891490351),(441,986394983640031391),(443,4624869766891562727773359695814790),(445,37783285803524144297918512),(446,76171182131349938308202610),(447,58337570698438026057629811),(448,302093036955874364420471996454),(449,68917073748282960992985282),(450,96217939026059),(451,120407194837127),(453,6899902034917157068915),(454,4501469454986541129742),(455,9298276030114432434290),(456,36876702119275416187813944),(457,1139547610090455154),(459,4685801187111497316487635278512242),(460,116009685147786),(466,138553499009147),(467,302093943945603184142896840760),(469,1058448728514551943),(470,118211593576471),(472,1035945570160394329),(474,1053962723153666195),(475,846820507706404471567714803734),(477,9298276030114096889970),(478,71032952232058840738758770),(479,9298239943588489093232),(480,581890458266250536891381235826),(481,113811735593098),(482,96768432398351),(484,12618117946849270218807),(486,1139534962686836850),(487,8338874179505261527154),(489,1026942225236975816),(491,8412701704137785655410),(493,1058469622188753101),(494,1139534962821079154),(496,8523238035801190350995),(497,76472970792326687528386754),(498,8338910223695174844530),(500,1058472919582457970),(501,76171477238696330990370930),(502,5050884560279532621497785340199026),(503,986407080079573106),(504,990912327095312498),(505,6125867125761287662359525789655054),(506,111829918476942290041921591),(507,12322888959833724805134),(508,13651153631026661179442),(510,8634062628076712550547),(513,136353804116083),(514,194620672491619),(515,136354877857907),(516,1099007517198532722),(517,138550948356211),(518,68613440138143526198296711),(519,981902925864427635),(520,614091105937023891002551746674),(521,302091525798784515161350193166),(522,1058442130840871051),(523,581898014790542441863391010931),(524,12618090910408166268950),(527,968376736504078470),(532,264946674421302480245042307086),(533,68915708536074926610923634),(534,111230030706461119770918959),(535,9150666051479267508390),(536,1058466321841381490),(537,1035928531287400595),(539,107214867447922),(542,128658297176175),(547,972895727683526770),(549,6936818046562150465651),(550,1121528813870399654),(555,1058473471284396146),(556,465544497674590020982447058760333257064470),(557,1117024664621220008),(559,302092130261626768480923009046),(561,6899902032168378056819),(564,58820813559642480595759583246024163370),(565,981904029939548275),(568,14630740083),(571,13893034119),(576,56221766037669437796352171),(578,69823509818040105039192202),(580,1085496717980573866),(583,1135037413930401981),(584,1135039063399170220),(589,7896138809287613046923),(597,1121520564311597170),(600,4685801187111571103462281050603635),(601,32342566113845914806902846),(603,12483256435),(604,8671010164368401842290),(605,1058459724771877023),(607,123159732019347),(608,68917073748281861346967709),(610,302093037177474018172446687282),(611,111829881547431942942285874),(612,8338896712343852466290),(613,824250001945419890),(614,1058472920119394418),(615,118209245339783),(616,71032767593466472315478150),(617,15975362285431414972430),(618,136354476007629),(621,1058448728715944075),(622,1117024664621220021),(623,126458871267439),(624,58639839069350577686233202),(625,134154512384051),(626,990912328102273183),(627,13355929156955920621615),(628,5111761502372030161432095437013160),(629,1008924524702523530),(631,1135043461982617780),(636,8412557569709665673355),(645,8670902060383414247575),(646,12885631063),(648,4746653365566915461932288912212102),(650,71032730763038616022532234),(657,128657491779707),(663,1657386792259280944),(665,1135036313881665675),(667,8486326530506415587471),(669,9150688574425945243852),(676,136355885326525),(679,571997215260460432665081200814),(685,1058448728581857422),(687,8634058125027579117706),(699,15827837888383175770134),(700,9298028306845622304814),(701,14315123789751604543522),(703,1013430326776037530),(704,35667296657286675126796330),(705,113812742332555),(706,131956831944815),(707,9150666051477992497287),(711,114363102060679),(712,3187043),(715,7933045820878834753671),(716,136352327213111),(720,15704973435),(721,71637267482341324170477710),(722,14315123807345938333762),(723,114852565098911132379734061),(724,8670987639222433071242),(725,2040000),(726,1080990366889271354),(727,3547447),(728,1040455772025577647),(730,113810125013127),(731,1835191),(732,968379483672469642),(736,131956429144113),(740,3481935),(741,3514703),(743,711651764051501194),(744,1035945575865385031),(746,3449175),(748,3514711),(750,3416411),(751,105565330792471),(752,3514715),(758,124806650757288),(759,3449191),(760,114363102126219),(763,131954280636463),(764,3481963),(768,3481969),(769,1080944184179867760),(770,8560329705974331457736),(772,3449203),(775,873804443132747949),(778,131957100494959),(779,70730204160225930347012234),(781,15705358563),(783,36876480744811541320515610),(784,1499294),(785,120407194837134),(787,873804443132616861),(799,15237573619715878141999),(800,827011653689099968471068393486),(805,71032804604059206437519502),(806,1026919682631073959),(808,96768768598155),(811,128657961730171),(812,68915745429563624255717533),(813,241),(814,63),(816,128656686448751),(830,16107626608),(831,927821796849270862),(833,1134987379708313724),(835,123155101335686),(839,100615985537171),(841,963870385950048399),(845,249),(846,1581214),(849,1058470171138973835),(850,131956831797359),(851,131957100232815),(852,128657894260847),(853,87421711728787),(858,126458199982199),(862,1058448728514699406),(864,1139513521471742109),(869,986393882181984390),(893,7637794315864481456267),(897,1927646201819086958),(899,138553096355963),(902,8855473096552094556231),(908,131956429406289),(910,123157852971163),(912,1062978719843836079),(915,123709890977950),(916,986402128519151755),(922,8670843516337842946223),(925,138551351525499),(927,13960339651),(929,138554170359931),(939,12618523270815800811542),(941,1080962878159519856),(942,131955220668463),(946,990912328437588107),(947,1035945575932190859),(948,9150666051479267909830),(954,113811198828691),(955,990912325216321675),(961,911198831170329078189966098480),(962,105564794134577),(963,128657894359163),(967,100949364703452945466384398),(968,113811735699591),(969,1117019166458388585),(971,1058466323049701515),(974,111230030706461119770910767),(979,3481959),(981,91277847448039477437923375),(984,74962256293719262832951494),(989,1058448728514674830),(993,10671513742),(996,2072768),(998,136354878636151),(999,131957100691567),(1000,990912328638914707),(1002,136353804632183),(1005,58639691477383589835980938),(1008,968374535870169230),(1012,121508920787034),(1016,98416962257043),(1017,113811198828698),(1018,614090803558139176332473483398),(1019,8412710711340798935190),(1020,1058466873409265803),(1023,3449143),(1027,105562915291270),(1029,3481903),(1032,16617114724944771795730637837180223498),(1034,1058470167917576331),(1036,1022417731398590602),(1038,936862533691826311),(1039,118211392823431),(1044,3547439),(1048,136352328237113),(1049,123158255747121),(1050,113810125070475),(1051,113812004135051),(1053,932341891634380959),(1055,96217939001483),(1060,986391133402873998),(1063,864778549428609102),(1064,1843358),(1065,842260551895662682),(1066,842269348257251467),(1067,14430003350),(1071,932341340804694166),(1073,136352328237175),(1077,120410952949907),(1080,127243796441494256620191782),(1081,1085494517078286505),(1087,1040432130981970062),(1092,113262583472175),(1094,15503745190),(1099,9298240006267967250602),(1101,131956429463761),(1104,124807925784691),(1105,136354474958935),(1106,11437499272096421175334),(1109,8486484158686758821927),(1111,8523413693231168536710),(1115,100615985512595),(1116,76171182131347188388020378),(1117,136354475720761),(1122,127008760782983),(1125,986391685037965471),(1126,1040450275608436886),(1127,129207784136843),(1128,1058466322848465038),(1129,129207784038539),(1130,116009148301459),(1131,8671005660219421343883),(1134,113643491687327865483493432),(1137,986406529451647123),(1142,3416427),(1143,91819892392071),(1145,118210050646163),(1149,932332543839166510),(1158,13577366650333239574576),(1159,1013413832088191132),(1161,1139539913509396685),(1163,1040437628540108969),(1164,117659959222411),(1165,8671010152272834715817),(1171,1425454),(1178,118761685926023),(1186,1040455772629491847),(1188,10671472663),(1189,11437499272096421175318),(1190,16979968046),(1192,869297544366366874),(1194,1040450275608510671),(1195,8375664084311025746090),(1196,120409073901718),(1198,9298240006267967611082),(1211,1085496717980950733),(1219,1040450275608019079),(1224,1053941280395296874),(1225,1026919682631098536),(1230,1040450275608092807),(1231,972895730300870791),(1233,8560329705972183711912),(1235,927840490828922958),(1236,1085496717980852429),(1237,7158160953350030549130),(1242,819742003734659211),(1247,1058470171206344843),(1248,1008926177123721291),(1249,127006881923177),(1259,128655343706227),(1267,118208171581587),(1269,1490998),(1271,1058448728716075162),(1278,8412728729037172129949),(1279,986403780672577695),(1281,102816485294234),(1288,1044962122311000233),(1289,102815008792718),(1290,2072800),(1293,71032730812578762820239498),(1294,71032730812578761746538634),(1298,103366643761299),(1299,8117486213078185050250),(1308,873796744135131270),(1311,8633913992245169840270),(1314,7158124910807975280774),(1315,113812541137055),(1316,8523413684433464967302),(1317,87421711663243),(1319,8265109706362737246346),(1320,129207784546474),(1321,10671571079),(1322,1135036313881682090),(1325,102815008792726),(1330,986391134678106271),(1331,96217938968711),(1332,8412526042313250930856),(1341,864787346394071183),(1343,7158151948349799022735),(1355,995415378779332754),(1357,6862977020473640075402),(1358,842269349196808334),(1364,1085494518957334697),(1365,102815008710798),(1368,158),(1373,74962256293718159898493070),(1374,1085496717980590253),(1375,74962256293718161173700783),(1376,614090803558139179633424580776),(1378,1121523315976298665),(1380,5030631863957386563715866889134251),(1387,93696215663658443332698134),(1396,8634098644228005576842),(1397,127558852329543),(1400,932341891634348167),(1402,131955220668523),(1403,126457662529583),(1407,113262582947855),(1409,614090803558139169737283010694),(1410,138550948356203),(1413,1040450275608486038),(1414,1058470170803527819)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577750 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a099c4d709c5 0x12c34341c1859a 0x140c10841e3808a 0x197410842338d72) (w 0xa3420e86048423 0xa0c22d81da84af 0x96e057838a83b7 0x22ba13fc7bb0459)) (q (w 0x106c12b428d81ca 0x12c08b81928577 0x255c05587da8597 0x8b40a9826d082a) (w 0x4544468561157e 0x23ec146426d8ac6 0xb360a987bb0596 0x8b4217826101d1))) (q (q (w 0x22ba074c88d059a 0x33a166cabb00a2 0x8b4179c9ef1472 0x3a400280ab059a) (w 0x158c136825b111a 0x3e2074c94d0ac2 0x62c068431b8d82 0x37a18dc0ab0636)) (q (w 0x42c08b831b03b6 0x108c2b1856101d2 0x3a64a6826d04b6 0x2ac512818b0251) (w 0x76e05582f28253 0xdac00a82d70cfd 0x2e404a80ab10a6 0x177424e830084db)))) (q (q (q (w 0x2ac13680150cfe 0x2152136c0b909f6 0x1dd40fc82d79232 0x280a179c22d128a) (w 0x295452285ed0156 0x156c35e825b0596 0x14452382f302a6 0x26ac1f0812285e7)) (q (w 0x45423b887f0df6 0xbce1798051148e 0xb2c09b85730465 0x6a409a82d704da) (w 0x34405980a30612 0x6a41d582508353 0x3a417980d101a6 0x34c555808e8353))) (q (q (w 0x6a40518191022e 0x42c11682cc8353 0x8ce025856d1236 0x8cc53485ed04ad) (w 0x8ce125857105e6 0x8bc19a837b1321 0x269c2f6875b0612 0x8cc0ca81a50af2)) (q (w 0x4d427d82f30496 0x3a40d485710146 0x8be268822c834b 0x8ce051844b04dd) (w 0x8bc457818b0312 0xbcc0d481a50096 0xd3c26241a581d2 0x8b40ed80e48353))))) (q (q (q (q (w 0x12c17988af111a 0x1cd20edc0e9008a 0x6fc53d422f82f2 0x1974117826d0476) (w 0x6240c580450096 0x196431c41bf826a 0x62415d864d037e 0x3a417981db0216)) (q (w 0x5e41364189834a 0x2bc11b82cb148a 0xbcc06881bf8156 0x37a0edc263026a) (w 0x1eec19f81290596 0x342094c15302f2 0x98c09a822f84da 0x20fa11bc1170252))) (q (q (w 0x8de11b823b815e 0x117c125c2970881 0x232c125818684a3 0x94406c8273035e) (w 0x13ec16e85d51062 0x8b405c8263026a 0x8dc06980750252 0xbcc0ed81290cc2)) (q (w 0x36607481a50312 0x2b140c8844d0359 0x8ec11741db845a 0x98c09a81db022e) (w 0x6fc501411785e6 0x1eec35e81290c9a 0x36415d811702a6 0x3a4179813504c6)))) (q (q (q (w 0xa8a08bc189034a 0x62408b811504fe 0x3a649380e905e6 0x3600685730e8d) (w 0x289a061c0c30c71 0x1ce208bc28f06ea 0x16a094c73d092a 0x1ac2e7405b8c42)) (q (w 0xd5409083288313 0xcaa0d2c00d04f6 0x694194833905ea 0x69400b8088834b) (w 0x16c1ca862100d6 0x15bc0af40898cbe 0x15cc06141a58aca 0xf4c0c98149007e))) (q (q (w 0x9ec0908379067a 0x23443dd80bd001a 0xfe19482ff0656 0x197416081650cd1) (w 0x15ac0608341065a 0x11c421f84430ae6 0xcb41608782817b 0xa4c2fe85730682)) (q (w 0x2f412f856b0d4a 0x8e4238803f124e 0x234419481210682 0x19741cc80890312) (w 0xe54310806b04f6 0x26d4006865f00b6 0x291201fc06b0c42 0x1ac04183950b06)))))) (q (q (q (q (q (w 0x16e01f805104f6 0x7e41e5801f0655 0x16c15087650fe6 0x9ec090837500d6) (w 0x16e006803f00a2 0x11bc0a981cd0775 0x64c192855f01e6 0x7e41cc801f15e2)) (q (w 0x22601f805100d6 0x64c0e684350775 0x194401b876701e6 0x1fcc04480af0b06) (w 0x1ac2b985650ad6 0x8e401f80510682 0x9ec090805b048e 0x22ac0fa405b801a))) (q (q (w 0xafc2f085af0356 0x5b43528831061a 0x32c19582d305ea 0x140c07c8117012a) (w 0x1d44f5856b0b06 0xde419c83410692 0x197402d8927007e 0x91c3838239026a)) (q (w 0x226006827b0242 0xfc04485830731 0x1764353830c8113 0xaf4281812506fa) (w 0x27ac14b801f063a 0x19742b287070112 0xd0419e834900ea 0x91c2b9805b0672)))) (q (q (q (w 0x9ec0908239026a 0x32c1324089801a 0x160c17a832b002e 0xc342ec8125052e) (w 0x1d432e86a70e86 0x91c01f834904f6 0x13450980f8817b 0x140c05e883702be)) (q (w 0x4d4044856513d6 0xce41a0806b0472 0x16c01f827b0242 0x2cc1504089801a) (w 0x2f60358a530106 0x1a0c301837b0029 0x27ac27e80bd034a 0xcb40358565106e))) (q (q (w 0x9ec2b982c10682 0x197402d8927007e 0x252c36340158112 0x1a9c15f85af0b32) (w 0x2f627e865d00ea 0x23c060c3950b05 0x15ac05e806b034a 0x542b2840b13d6)) (q (w 0x2241a0805b0ae6 0xa82047c27b007e 0x23c0268083082e 0x102c4f5856b017a) (w 0x15cc04480150aca 0xfc035834100b6 0x17c40358806802b 0x16e01f85730b1e))))) (q (q (q (q (w 0x1543794015802a 0xa841be849b0d4e 0xa5c18e82bd01a2 0xb1c2c180470eca) (w 0x28c2b2856b026a 0xce41a0833d0062 0x3413d812106ea 0x54040808500b6)) (q (w 0x5601f806b00ea 0x2a5a02ac0a30dca 0x54343405b878e 0x1dc0f8408980d6) (w 0x7c026801500d6 0x1cda03bc03f0106 0x177406880950356 0x1d403b814b0ba6))) (q (q (w 0x140c02680150692 0x20c02a89eb026a 0x1c743834077807e 0x1dc068889b0ac6) (w 0x13400a836705ea 0x1ac01f808305a6 0x541e580d0802b 0x7c2c7832b05fe)) (q (w 0x5601f8089009a 0x5402a80c11231 0x12dc08f4015807e 0x1560068294807f) (w 0x1ec203bc00d0239 0x3419d4089801a 0x460068010811f 0x24205ec00d06c9)))) (q (q (q (w 0x341f14091801a 0x30e006819a8183 0xf5a065c00d0fed 0x344c94117801a) (w 0x47e006842a823b 0x27f2090c00d0981 0x340034149801a 0x62600683ec800f)) (q (w 0x19320cdc00d09f1 0x342a741ab801a 0x76e00685a2837f 0x192a0f8c00d0961) (w 0x34167422d801a 0x8de0068376845f 0xe5a0b8c00d02e1 0x341c1423b801a))) (q (q (w 0x3600681c08497 0x270203cc07915ad 0x190434381c1876a 0x172c02080450096) (w 0x1d2c2498787061a 0x94638b86cd0046 0x28fc07e894903e9 0x1d3424982dd0ffe)) (q (w 0x1e1c36685710046 0x8e05186b90e96 0x8c3a6805104a1 0x1d32011c71d0ae2) (w 0x8c3f9857104a2 0x172c0e0864084a3 0x15c4027830d0e9a 0x12c34382510612))))))) (q (q (q (q (q (q (w 0x1d2c3808041008a 0x1fcc38b82af0146 0x8e01180d10046 0x12fc34383850c79) (w 0x1ae42818135099e 0x22ea011c0230146 0x197c2b680230146 0x13e0a382148047)) (q (w 0x51e4aa80151615 0x1bfa0e0c5490435 0x6fa10ac6db0ae6 0x51e110814706da) (w 0x217c00a8a390999 0x6fe11089450d46 0x2922128c1a70321 0x9dc291817905f6))) (q (q (w 0x95e13e800904f6 0xacc1458367011d 0x15bc2b58351017a 0x14001816d0442) (w 0x14cc159425f8aca 0x5b42b7856506a2 0x98e12f82211492 0x14ec239818b0651)) (q (w 0xa2c1be836305e2 0x14cc22d81110512 0x4b42b7856b0aca 0x884524816d06ae) (w 0x23a088c26304be 0x12342b580bd0516 0x82c0dd818d0912 0x5b41ab812d0442)))) (q (q (q (w 0x122405e418d838a 0x8e417481ab0ad6 0xd5c09682210516 0x6ae088818d02da) (w 0x114c0ff853b0405 0xd9c02a8065073e 0x2944117818d0356 0xd5c0b68221038a)) (q (w 0x636005800f0222 0x19422d828906f9 0x6f425583dd06b6 0x63401d835d029e) (w 0xd5c0968221001e 0xeea0c6c11102da 0x5640e480f50aca 0xacc141806f01be))) (q (q (w 0x4b4110876908b6 0x44408a825f06ae 0x15ac2b7818d02da 0xd6c0e480de825b) (w 0x14ec1b14159850e 0xbc411780650476 0x7141f48a5104f2 0x6340ac856b025a)) (q (w 0x5b41ab825f0222 0x15ac04740658442 0xbc400583670aca 0xfa402a82a90556) (w 0x19413b822114a2 0x37c17683bc8223 0x3bc217845b0042 0x8613b82210922))))) (q (q (q (q (w 0x71412c82390ade 0xa2c0328a5107d2 0x4b62b582210222 0x116c0ff84e9079d) (w 0x84077839b085e 0xfa40e2856f0922 0x19413b8a51045e 0x884088835b0516)) (q (w 0x2b02010c12d0ad6 0x124444b818f01de 0x72417883210ade 0xfa40e280210016) (w 0xd6c145806514a2 0x15942b582210222 0xaa417080548043 0xb1407640ef84ee))) (q (q (w 0x121411583bb056e 0x234144856b011e 0x19413b822101de 0x841ae803b0aca) (w 0x4740068a1081df 0x7240e18ac90902 0xad418b81a50ad6 0xd6c046856f0642)) (q (w 0xec077828b051e 0x19413b822106ba 0x15bc1be400d8042 0x11b42b2828f011b) (w 0x268a077c021001a 0x44611080f1037a 0x4440a7810f0399 0xba087c22108ae)))) (q (q (q (w 0xb2422d826901e2 0x2b02017c221021e 0xbc1dd83eb01e2 0xb14070853302ae) (w 0x23c1158395056e 0x88402a84870ad6 0x11b42b2806504ee 0xbe0778021001a)) (q (w 0x11b42b282890119 0x13ba046c021001a 0x1bc08d80f10ad6 0xad42b2818b0a2a) (w 0xd8c02a8307137e 0xbc0ed82210562 0x11b40328277011a 0x4460778021001a))) (q (q (w 0x46e078845509dd 0x10e408d8189085d 0x26a4158811106c6 0x3bc0468055005e) (w 0x842b2800d02de 0x36110806504ee 0x1b82010c10b04a1 0x146c37a402f86b2)) (q (w 0x236041866e80cb 0x11c428d815b0815 0x146c067866e81df 0x28c37a40ef81de) (w 0xd8208dc51b0223 0x118c03481cf0196 0x46c20582431406 0x56c05c847105c6)))))) (q (q (q (q (q (w 0x32e28d84710816 0x46c05b837f00c9 0x11c420580cb11c6 0xab4046839e80cb) (w 0x1a0c49a835500aa 0x238c28d871300ca 0x196238840b0196 0x1c4c03280770ea5)) (q (w 0x139433740658a36 0x2e423a851b0616 0x194238840b0196 0x20c03e868280cb) (w 0x1940ab866f01de 0x19628d80b90816 0x1af454e8a03000d 0xb14070408d82a6))) (q (q (w 0x3be11083ba8197 0x72c17783db00ed 0xe406080c68237 0x1b415b80e3016e) (w 0x72c08b82d10742 0x1b642b81e10152 0x215c1f78913045d 0x8bc46640b78442)) (q (w 0x32a060c85700aa 0x32e42b839b130e 0x15c4372412d89aa 0x72c289800d017a) (w 0xadc25c83570742 0x4b205ec003130e 0x122c1ae82e70ac2 0x2dc060800d14a2)))) (q (q (q (w 0x23a05bc221068a 0x88400582c50992 0x73426e810e825b 0xeec0788b02821f) (w 0x29441818155021e 0xf3c11c80c10512 0x215c096815f0442 0x8e41cd410f817a)) (q (w 0x30642b822f0182 0x57c1818b0d021d 0x3041108857090e 0x9a087c0bd025a) (w 0xd74469810f0fc2 0x4b407080370076 0x30452880bd10ae 0x35401340378442))) (q (q (w 0xee11088cf11a6 0x38406582c50285 0x2f442b80370076 0x2dc11080c114a2) (w 0xee29281a8806f 0x2de0b881fd0811 0x5b2060c2151021 0x2f605e801d056e)) (q (w 0xfa411080391171 0x2b4334403982ae 0x43e06786688197 0x197406481ef0249) (w 0x190c1ef874c8193 0x1ac065810e824b 0x32c09287d08197 0x19f435f40cb8cd2))))) (q (q (q (q (w 0xc342e5804e821f 0x454265404f8cba 0x4b603e8036824b 0x1d320a1c7750c29) (w 0x32c0a1814f801a 0x50c3ba82008287 0x1a940a786a68287 0x7620a1c0cb0286)) (q (w 0x15ac2b28779077e 0x1d3404d88b70d7e 0x1cbc065873d069e 0x190a0a1c6430286) (w 0x190a0a1c14313ce 0x1644234414f8d56 0x1dbc2bd80db05b6 0x3fc0bf84cd032e))) (q (q (w 0x4f405d81050206 0x252c0f981f50362 0x20a435f87590d22 0x197429682bf0b5e) (w 0x15ac3a640bb842a 0x10405d82130ef2 0x1ac3ba80d1124e 0x32c39e814300d2)) (q (w 0x1afc03e872f0a06 0x53c03a806700f6 0x164413a833280cf 0xcc406085a50282) (w 0xd2c006804f0ede 0x52c07d82990e1a 0x1d6434884190212 0x17e418685d90e3e)))) (q (q (q (w 0x85439e852d062a 0x15ac3bc404f8cba 0x344020804f0752 0x279c39781830e9a) (w 0x19c065814300be 0x1cba027c1eb0136 0x43c027850313ce 0xe4c1e68224809f)) (q (w 0x13e027864280bf 0x19e32e810500f1 0x296c03489510ddd 0x13c36a80ab0c86) (w 0x1a632e8180809f 0x5f2035c65d02fd 0x19740fa407d8cba 0x2ee32e81f68137))) (q (q (w 0x9ca060c65d04e1 0x197414840db8cba 0x40e32e829281ff 0xafa087c65d0535) (w 0x197416e413d8cba 0x50e32e83008283 0xc520a5c65d0619 0x197418c414f8cba)) (q (w 0x197410a802482ab 0x55e32e8380804b 0x9720acc65d0721 0x19741d3415b8cba) (w 0x5be32e822882db 0x160207dc65d01f5 0x197431f41718cba 0x5fe32e84b282fb)))))))) (q (q (q (q (q (q (q (w 0x104a0c0c65d08b1 0x19740b241838cba 0x62632e82e482cb 0x37205ac65d0169) (w 0x19740b440dd8cba 0x35e32e80d682d3 0x87201fc65d007d 0x197403c418d8cba)) (q (w 0xbe32e802e80f3 0x8da01dc65d0075 0x4cc06d418f815e 0x2ac140410f821e) (w 0x21e04385968267 0xf220cbc49d0f1d 0x13d403c41a989ea 0x60e250818280f3))) (q (q (w 0xb1a033c4f300cd 0x13ec0c341ab8146 0x63e001818e830f 0x32206cc02901b1) (w 0x2c431940c989fa 0x1ca432f40a7814e 0x1c9c17583d5002a 0xf541e880150e52)) (q (w 0x1882053c0a705d6 0x4bc00341b18096 0x3ca003c191040e 0x2a6c00381910146) (w 0x44c0d887bb0006 0x20431040038ade 0x84c39140038006 0x3ce47781f8800f)))) (q (q (q (w 0x180a097c4bb0dbd 0x1bb20c8c67f092e 0x124c24b8927025e 0xf3a097c6ef0932) (w 0x74438541b18442 0x5c623e8170837b 0x201a0e1c5650e25 0x38607087010ae6)) (q (w 0x5020e2c4250985 0x13f401f41c98ffe 0x16d4343403f844e 0x73e4f3883509d6) (w 0x1d2c2b882170e99 0x103c05e41d18d9a 0x1d24419838c817b 0x1d4c0e880bd03b3))) (q (q (w 0x12c02089270ace 0x2740958687149e 0x28c4f5809f0142 0x2f60e7871713ce) (w 0x249c05181d913d5 0x84c2b687508257 0x74409583e9007e 0x28c4f586cd074a)) (q (w 0x159c3a9804100ea 0x129406880350066 0x33c2758385124e 0xfe0e78717017a) (w 0xcc01f824f0481 0x2f406780d109d6 0x4840f240338c7a 0x15cc019403f875e))))) (q (q (q (q (w 0xeb44a540338d3a 0x110c0b240bd8182 0x1b34269813c8183 0xeea090c74b0f0e) (w 0xe82071c0e501c6 0x1b2095c39f08d6 0x5b4379406d806e 0x15bc22188310eba)) (q (w 0x1b94493843f0766 0x34c0258019009a 0xe8c01989eb09fa 0x59604182b7133a) (w 0x33c104823506e5 0x4ac0b2811906be 0xadc0418009000a 0x15bc04586428233))) (q (q (w 0x34c06786e5013e 0x4ae04180050066 0x1b8c37683350851 0x10442786c70dde) (w 0x15bc49381658bee 0xcc06986e50096 0x4ae0958083000a 0xadc1d081cb006e)) (q (w 0x19201bc1190106 0xcc01b806d0f92 0x159403240378106 0x103c171847880cb) (w 0x15bc2fb806b026e 0x104032813d1052 0xcc372800900ee 0xfcc0dc808680cb)))) (q (q (q (w 0x249c00c80410106 0x17dc4ac80b90096 0x4f441480830ade 0x2bdc17b80650172) (w 0x101c0258927009a 0x1b9400d899f0766 0x34c20780370066 0x33409540198106)) (q (w 0xcc041801901a6 0xebc30d831280cb 0x72c125811b0766 0x1b942b2806507de) (w 0xcc04180370032 0xcc32940198012 0x1b9200cc019006f 0xcc40340658066))) (q (q (w 0xcc31c406d8032 0x1b2c019857e8107 0x1b2a043c0190066 0x1dda05cc0190066) (w 0x159406240cd87be 0x33407683df00e6 0x9ec1aa80b90106 0x21ac00c8033010e)) (q (w 0x622039c03700ca 0x5940f882f7066a 0x436f8aff006a 0x20d452589270f0a) (w 0x1bbc0978807070a 0x5244f380190066 0x1dc2b783ff0106 0x27401e803e8003)))))) (q (q (q (q (q (w 0xf9c4f383ff100e 0x20c00080190066 0x1b2000c0330dba 0x15bc0e9403d93ce) (w 0x20d4525802b07f6 0x20c000803d013a 0x601b806500e6 0x2bc068808b0ddd)) (q (w 0x401b88f30066 0x23cc00c8033100e 0x1942b78001006e 0x6607680e28003) (w 0xae06e88710281 0xce0938131087d 0x34a01bc775124d 0x249a01ec051002a))) (q (q (w 0x514493403f8c1e 0x1b635e892680cb 0x43a039c261124d 0x234493407783ba) (w 0x9e407084788107 0x16c04740878026 0x16e11083d912ba 0xc1412382fd0361)) (q (w 0x16c4493408d8442 0x11942008202813b 0x4ec2d3847f09ae 0xc7c08040b98a56) (w 0x3360118926818b 0x5b206ec2190d0d 0x1aa2076c0fd1386 0x125c3a640238046)))) (q (q (q (w 0xea439141018e2e 0x4662b98100821f 0x9f414182770111 0x3f42218aea8113) (w 0x49e034852f054e 0x884046897700a9 0x6540b0809a80ab 0x2372095c7ab020a)) (q (w 0x1c6c3918007021e 0x3c04340078e3e 0x3dc06740878012 0x3cc51f40ad815a) (w 0x3ce3f980510eea 0x75c11f81630055 0x20a43a685c10f26 0x249c08185fd027a))) (q (q (w 0x1d443a486850e8a 0x92402e816681ef 0xd4a02ec34306de 0x2b40af85b5009a) (w 0x13605385670ae2 0x2b63ba853303f1 0x4c63ba809903f1 0x3e41fa81cf0269)) (q (w 0x1d44366865f09b2 0x51607986a88277 0x4dc23782310625 0xc940c982d31136) (w 0x207400f801d026a 0x4c404a80d3103e 0x16b43f9803d00a2 0x15b405186a50252))))) (q (q (q (q (w 0xd32094c5670ae2 0x291405684151142 0x1443ba85870362 0x2c440a40ad807a) (w 0x52646788148163 0x3fa0b0c0ff0269 0x83405e4163836a 0xd2409a84050bd6)) (q (w 0xfe401d84c30492 0x6d421184d902d2 0x504304813d0b5e 0x16bc033403b89fa) (w 0x231406940bd8bb6 0x10c0904165843e 0x1cfa0b3c9270b82 0x5a61428283068e))) (q (q (w 0x136445281c50a11 0x11140ad416d836a 0x6c607287f48313 0x249a0dcc01f01a5) (w 0x44c493415382a6 0x12e02589268227 0x249a02bc17b00ad 0x64c49341a7834e)) (q (w 0x5460a889268327 0x1a9208ac115124d 0x11449341c582f6 0x62e0c58926808b) (w 0x249a028c051124d 0x684493410b8216 0x73e0bd86a68343 0x249a0e8c873124d)))) (q (q (q (w 0x5ec2d441d3881a 0x76e30b892683b3 0x29220eec38b124d 0x291c49341e582f6) (w 0x7c653d892683df 0x249a0f9ca1d124d 0x217c49341f5957a 0x7f653f892683ef)) (q (w 0x249a061c0c3124d 0x5ec4d141ff8a22 0x81e55489268407 0x249a105c17b0865) (w 0x14cc493420d907e 0x47e08f8926842b 0x249a10ec17b0a6d 0x66c493422593de))) (q (q (w 0x8a641d89268337 0x249a115c7f3124d 0x142c493422f8e42 0x8d61e089268463) (w 0x249a02cc059124d 0xe14493418f831e 0x5360a68926846f 0x249a11cc3ab124d)) (q (w 0x5e4493407f80fe 0x5d60ba892682f3 0x249a091c123124d 0x264493423b89c2) (w 0x8fe16589268133 0x249a0fcc1f9124d 0x36449340298052 0x91e12d892681b3))))))) (q (q (q (q (q (q (w 0x51a0f1c1e3124d 0x6fc493414782f6 0x860108926837f 0x249a092c125124d) (w 0x299c493424b922e 0xe0018926849f 0x249a01ec03d124d 0x5ec0b34251899e)) (q (w 0x3de0bd80f682cf 0x249a079c0f3124d 0x2b449341318262 0x5ee0008134815b) (w 0xf3c38381290c3d 0x1b3409b846f0ace 0x7c0c988d10656 0x4c40698095003a))) (q (q (w 0x1441158037007a 0x235a00ec65f0146 0x6740274037808e 0x16d4020815f071a) (w 0x6d405d807501a6 0x4f42d781690d9a 0x4140bd85030e0e 0xdc22e810501ee)) (q (w 0x1342b387070002 0x740e2865f02d2 0x763a4817b0a06 0x34c03a88a301f5) (w 0x21a01ec3f70082 0xf40bd404784fa 0x52c30985cb000e 0x8040bd85030206)))) (q (q (q (w 0x7432f8719074a 0x15b42b887490ace 0x4aa00ec0cd000f 0x25403a81b3048a) (w 0x99c02080d101a6 0x127c09e85af1052 0x2c143668749027e 0x1c3a5801d0ace)) (q (w 0x1e0bd85030cbe 0x92405c81af06e1 0x1a4c068401d8686 0x1c5a01ec001019e) (w 0x674065408782ce 0xe1c02081b10242 0x29c0a280f30c46 0x15b42b88089009a))) (q (q (w 0x5ec281865f000e 0x2c406e404d81f2 0x4640b1822102ca 0x15b42b8817b0ea2) (w 0x8640d840a78e96 0x102c11081650162 0x2242b3874b014e 0x197c003856d0ae2)) (q (w 0x332053c04d0d9a 0x29c22e8af5010e 0x15c40bd8503009a 0x6419087c2809b) (w 0x5940a481d903ca 0x1d3424c803b0442 0x1d143a887370ea6 0x28c3a580ad0d0a))))) (q (q (q (q (w 0x1c2b685710112 0x13438386cd0cbe 0x4ec00e40878ace 0x17f430e860911da) (w 0x1d3408181410286 0x8c06687370ea6 0x21c22e86850ea2 0x1c211817b0a06)) (q (w 0x1c1c366856d0ae2 0x1e200ec567009a 0x16bc0b288af01fa 0x1d4c01d813d0442) (w 0x1d143a887370202 0x140c000874b0d0a 0x1c2b6857102f6 0x13438386cd0cbe))) (q (q (w 0x332003c01d0ace 0x1c22e8211027e 0x159c366804d003a 0x27ac0bd85030ae2) (w 0xa5c07640078146 0xcd40218196803b 0x1e2b980068047 0x66403e403b8dca)) (q (w 0x4f401588290272 0x194a015c105088a 0x111c4034043800e 0xe8c1d486e104a2) (w 0x184c0ac816d009b 0x182409e85af0206 0x1c37a86c70282 0x41c00386eb1062)))) (q (q (q (w 0x1f60f580430132 0x1b82043c5d10351 0x1d41c483a3073a 0xfe405d81550692) (w 0x4f42d781b509b2 0x17bc16f82970c12 0x15bc01d40a78282 0x2c6003873a815b)) (q (w 0x1f205cc5650075 0x2e400386ef0b0a 0xec2b780b90162 0xac08280a680fb) (w 0x1b9c37586ef0dea 0x41c00386c70cee 0x2e40bd845d038a 0x2b405c80b100fa))) (q (q (w 0xac00386f28057 0x1f62b5803a8057 0x6d40b0402b8056 0x400386f30a4e) (w 0x1c021812f01ce 0x286c1f440a7815a 0x22bc1cc80d50316 0x86400881bf016e)) (q (w 0x81c208812d05fa 0x4611081f5029a 0x15d40d882190019 0x88410a801100e6) (w 0x3c40e680ee8023 0x23c22782c30406 0x44110808d00aa 0x1560038027086e)))))) (q (q (q (q (q (w 0x76400c83cb14a5 0x23c161805b0ff2 0xec006808d00aa 0x10dc00080b90022) (w 0x1c05380270442 0x6603e802b03d6 0x275c00380ff0de5 0x124c37640278032)) (q (w 0x15ac013402b8dde 0x5ec00386c7036a 0x64003802b0076 0x139c2548506804f) (w 0x7b420084d702ae 0x7ac0c681bb0436 0x50c47681030c26 0x1560d7813f0926))) (q (q (w 0x56431c82370099 0x1bbc01386eb1062 0x5ac0f586530de6 0x6a2026c0070032) (w 0x1e41d4801d803a 0x15dc0a5405b9062 0x10b40eb805c811b 0x17623e813f0bee)) (q (w 0x16a047c33502fd 0x2d409e85d90b5e 0xac37a804d0de6 0x7ac00386ef0dda) (w 0x2e4063817b0a06 0xae01d856b0032 0x36c1d4875700a9 0x7ac37988310bbe)))) (q (q (q (w 0x1bb4377800101ce 0x1c0b587030bb2 0xac0e7817b0a06 0x1362b080270032) (w 0x53c33b805d0de5 0x20a4081861d0bfa 0x50c47686ef027a 0x13437a856b0a06)) (q (w 0x9c00386ed02d6 0x73c0bd803b01ce 0x6605680190056 0x41f288d50375) (w 0x84c00e8078804f 0x52c2ec813d0b5e 0xae11880d2803b 0x407987670419))) (q (q (w 0x194c028802a809b 0xae00c800713d6 0x194a02ac32f0abd 0xae003802b009a) (w 0xac00c804913d5 0x1c00c86ae8057 0x11c3c881aa809b 0x402180370416)) (q (w 0x25a01bc02b009a 0x20d431c405b8082 0x34c040807b100e 0x20a436386ed00b6) (w 0x71400087cd027a 0xac01b86530062 0x6056804d000e 0x1e4434788350361))))) (q (q (q (q (w 0x1a3c41a86868057 0x3e2018c7910c7a 0x27ac02180890056 0xc42b780010032) (w 0x16ac021801913d6 0x43c1db4001800e 0xb54403402b8e2a 0x18e4347823703e2)) (q (w 0x2041274031800e 0x17443f4811a806f 0x574293852102d6 0x11142fb8aff02b6) (w 0x1bbc36f86eb0de6 0xee400080070d8e 0xf4401a8056809b 0xf7c0508623070e))) (q (q (w 0x1bcc19b8188806b 0x1c37786df0dd6 0x2bfc093405b8002 0x1e62b2840a80bb) (w 0x1b7c37682170de9 0x1ee00080070d8e 0x27aa026c04d00b5 0x13402180190062)) (q (w 0x17436f40318076 0x202c2e48001000e 0x13ec03c814f0c02 0x17dc000875d02f6) (w 0x27ac018803b0092 0x32026c0070032 0x159403d4035806a 0x40038639006a)))) (q (q (q (w 0xc401d8049009a 0x1bbc00c89eb0086 0x1c36e807d000e 0x600386e50ade) (w 0x61c0c0829f0761 0x2003c4030056 0x94c0004019844e 0xc60a980008057)) (q (w 0x201ac2230001 0x2bc000403b8166 0x12604f80008087 0x2026c0ab0001) (w 0x904000405b847a 0x1e6121800080bb 0x203dc1c70001 0x544000406580ca))) (q (q (w 0x226126800080fb 0x204bc2550001 0xc9c000409f85f6 0x29e50980008143) (w 0x2055c1d30001 0x774000407180e2 0x2be0f98000815b 0x2058c7970001)) (q (w 0xfc400040b38186 0x2e608f8000816f 0x2061c6270001 0x136c00040c7961a) (w 0x36e11280008197 0x206ec19b0001 0x8bc00040e787fa 0x1b6036800081db))))))))) (q (q (q (q (q (q (q (w 0x201fc03f0001 0x14c00040ef93fe 0x18e031800080a7 0x6da079c4630001) (w 0x29400040198032 0x3de17c8000814b 0x207dc2350001 0x63c000405980b2)) (q (w 0x1be037800081ff 0x2080c2390001 0x107c0004107861e 0x2fe05f8000821f) (w 0x203fc07f0001 0x2994000411982f2 0x47e0ba80008237 0x2090c1230001))) (q (q (w 0x8ec00041238466 0xa60148000824f 0x206cc0d90001 0x20dc0004129848e) (w 0x3a607480008257 0x2045c08b0001 0x95c000412d83d2 0x4e64248000825f)) (q (w 0x2041c0830001 0x4cc00040398072 0x4ce46780ae8003 0xbdc09980ad015d) (w 0x36c3f880f2815b 0xda2079c03b0062 0x4a4079822b076a 0x3ce32f80290076)))) (q (q (q (w 0x12d403685670359 0x8a40288a5502e6 0xbdc01880ed015a 0x131c1a780c880db) (w 0x152056c717053e 0x14402c81db0372 0x2b439b40558052 0x5042ea86090e92)) (q (w 0x1d2c4f58055087a 0x1f34079847100da 0x16632f8029026a 0x26407d804b0105) (w 0x3441da81e280db 0x197c01d806d0456 0x404098405980b2 0x15602880d300aa))) (q (q (w 0x52c14f85d90351 0x147c02a84df0e2e 0x1d2439b87510ea6 0x4d402c89eb142a) (w 0x16632f80290f9a 0x1b6040804b01a9 0x36c02580450259 0x16dc02c40458106)) (q (w 0x20e4288059833e 0x1bca04cc5d10189 0x1c0134087810e 0x52c2ec803d01ce) (w 0x36c054861b087a 0x1d403f804b1472 0x8ac10680cf01a2 0x20c01486b5026a))))) (q (q (q (q (w 0x394080824e800f 0x15cc0434027815e 0x52c2ec89eb00b2 0x10c0268027087a) (w 0x1c01d80550d6a 0x7840418029026a 0x10c0268055004e 0x15ac04180070076)) (q (w 0x684091400780b2 0x44c06f40278112 0x18c04c86f2807b 0x28c03e89ab03ee) (w 0x16843e7814f0f4e 0xa43e68007008a 0x4b2022c0790106 0x1c0368045041a))) (q (q (w 0x7e409940458106 0x134021803b0006 0xa423b81fe8007 0x82202ac0430076) (w 0x154017406d8102 0xa405182f70006 0x6aa001c03b012a 0xf4001807b00da)) (q (w 0x1640228043009a 0x162001c083000e 0x1642b580030ade 0x1bd40b886e28007) (w 0x332003c6ed0dbe 0x18e2017c0310ae6 0x9ac059403d812e 0x70405b40458496)))) (q (q (q (w 0x6c0e840558586 0x123c25e401b8042 0x114048805a80b3 0xc12580f7007e) (w 0xfc01380e8807f 0x2ac40148003005e 0x2ac00f8032805f 0x7e025807301aa)) (q (w 0x1f5408f822b000d 0x13c09b802f0052 0x48403e803500aa 0x19406c81270062) (w 0x18f2003c0031562 0x7c0938007121e 0xc03280d9023a 0x36c06b40079562))) (q (q (w 0x17451c807f048a 0x294067820d01a2 0x8fc017802901d2 0x7e5588003000e) (w 0x7c03880dd0361 0x2ac40018007047e 0x3440fd81fc800f 0x36405c81e7019e)) (q (w 0xc00380f101ea 0x8fc07540079562 0x134021800300ca 0x12407c401f9562) (w 0x1e5588007005f 0xa40748065004d 0x2ea013c0031562 0x172018c6af0bbe)))))) (q (q (q (q (q (w 0x19400f8027007a 0x2ac4014800301d2 0x1e34d8006803f 0xa2416c80590001) (w 0x6c02882b90242 0x8422881a703a2 0xa4032811d0216 0x158c2b485710022)) (q (w 0x1c5588003003e 0x38c02680708003 0x158c06e8001047e 0x7c2b480031562) (w 0xac31e4001800e 0x1c00f856f0172 0x2ac4017800101e2 0xdc07f828c8003))) (q (q (w 0x14c09280a10622 0xa40008115003e 0x1aa000c0031562 0x31a001c14f1016) (w 0xcb4060400785da 0x6e04586ee8023 0x1b9455880c30c79 0x6e2b7801a803f)) (q (w 0x6a010c573003d 0x7c00080570016 0x2ac406780d1002e 0x1264001400b8042) (w 0x4dc2b786ef0bee 0x5414e8a3900f2 0x7c000800b0256 0x5c020817b09f6)))) (q (q (q (w 0x2ac401080cf01a2 0xc02486388007 0x21a001c0211562 0x16e2005c6eb017a) (w 0xec0e581170162 0x5f42fe879c802b 0x111401640178dea 0x5400686eb020a)) (q (w 0x5637780030002 0x86409c821f0349 0x3411080390862 0x5409a800b0aca) (w 0x1b7c32980030002 0x16ac37986e50d5e 0x68a005c6e50ade 0x8a00ac03b0396))) (q (q (w 0x1b8c00dc14b0b96 0xc00080150cae 0x1bb400080170dda 0x1dc05a40158dde) (w 0xea42b286f50a3a 0x1bbc00a81350bbe 0x222436f86530006 0x20c437286af0002)) (q (w 0x1bb42d586f310c6 0x2e372856f0016 0xec08d89ab00c5 0xe3a00ac00300f6) (w 0x140868ae900be 0x21408780a1040a 0xb2002c07b020e 0x404280a101fa))))) (q (q (q (q (w 0x3437584450dbe 0x1bbc03d80cb002a 0x15ac37980030ade 0x206410e80d2802f) (w 0x54006801700de 0xc03d80010196 0x1f243ce8110801b 0x40c2fe86ed0dbe)) (q (w 0xc00286e109ea 0x342d0856b0de6 0x222400586530dca 0x16372856f0002) (w 0x5ba005c4310459 0x201c28685df056a 0x51c00380bf026a 0x14c4f580010442))) (q (q (w 0x1bcc00180050622 0xc01d800a800f 0x128c0e480668017 0x1bb400586e2801b) (w 0x1a005c51d0a3e 0x7437940078b56 0x1bb4372849f0ad6 0x140c000850d000e)) (q (w 0xc4402989eb02f6 0x1f2437a800b0006 0x14d2003c0050ca6 0x135c0cc8483004a) (w 0x184152821b0032 0x83c04681090692 0x1bbc0d781d50126 0x17642b480310136)))) (q (q (q (w 0x1bcc30e88290b5e 0x34081813d0296 0x1c37584a3020a 0x177c3e486f50016) (w 0x194c00086770dce 0x14c4f5817b0a06 0x8400180050622 0x2001c27d0003)) (q (w 0x9ec00040058012 0x2613b8000800f 0x2005c00f0001 0x9e4000400d8026) (w 0x1400680e0801f 0x149409740138016 0x200ac0010dfa 0x140c00d4017808e))) (q (q (w 0x540c8860302f6 0x1bf437b80170e12 0x140068ab101de 0x2c00780070002) (w 0x1ac405186dc8033 0x200cc0010032 0x24340e1401b8e02 0xcd40cb83c5032a)) (q (w 0x53c2e586010036 0x1ac437c85030296 0x1c2400c809d0052 0x3bc37e8015002e) (w 0x64430186f71562 0x2400280130002 0x2c003800f0006 0x27c3584013801a))))))) (q (q (q (q (w 0x1c4c2b386dc802b 0x3bc00cc6fd0a3e 0x3c00380011562 0x1bdc0ef817a803b) (w 0x3400987050c06 0x7e00080050016 0x61437c81770305 0x180c37b801d003e)) (q (w 0x2c55880130e0a 0x76000800d000a 0xa4384808f0df1 0x3bc37e801d0232) (w 0x180c00987051562 0x3400080050dee 0x16003800f0016 0x428184fb0029))) (q (q (w 0x12009c003000e 0x5618880058cb6 0x1c2200cc0190001 0x5e000849f002e) (w 0x6421d80110645 0x6740bd801301de 0x3c00d81bd1562 0x40018009000a)) (q (w 0xf0a001c007002a 0x26002800d0016 0xe3407e80030e09 0x5c09e882900d2) (w 0x3bc00c817b0026 0x6c0de8ab1033a 0x5400080090d62 0x18ea001c007001e)))) (q (w 0x2ac40018041014e 0x7bc00240038002 0x55880030002 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h8 h12 h16 h95 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577750 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1388 u95 95),Z2488,Z3829⟩,⟨Z555,(R u34 (R Z1729 u2 2) 34),Z2767,Z3996⟩,⟨Z926,(R u98 Z1936 98),(R u63 Z3036 63),(R Z4086 u48 48)⟩,⟨Z1154,(R u98 Z2161 98),Z3333,Z4167⟩⟩,⟨⟨(R u65 Z130 65),Z1429,(R u98 (R u82 Z2587 82) 98),Z3875⟩,⟨Z648,Z1764,(R u63 Z2823 63),Z4021⟩,⟨Z969,Z1997,(R u63 Z3128 63),Z4111⟩,⟨Z1210,(R (R Z2222 u111 111) u123 123),Z3542,Z1210⟩⟩,⟨⟨Z300,(R (R Z1497 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),(R Z3956 u14 14)⟩,⟨(R Z718 u80 80),(R u34 Z1800 34),Z2920,Z4047⟩,⟨Z1043,Z2045,(R u128 Z3217 128),Z4131⟩,⟨Z1268,Z2299,Z3665,Z1268⟩⟩,⟨⟨(R u1 Z426 1),Z1552,Z2710,(R Z3973 u15 15)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1881,Z2992,(R Z4068 u32 32)⟩,⟨(R u18 Z1081 18),Z2103,(R u128 (R u127 Z3291 127) 128),Z4150⟩,⟨(R u82 Z1325 82),Z2361,Z3739,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1393 u95 95) u123 123),Z2513,Z3837⟩,⟨(R Z559 u76 76),(R u98 Z1735 98),Z2783,Z4004⟩,⟨Z948,(R u98 Z1944 98),(R Z3093 u64 64),Z4094⟩,⟨Z1161,Z2185,Z3341,Z1161⟩⟩,⟨⟨(R u1 Z211 1),Z1455,Z2614,Z3882⟩,⟨Z654,Z1778,Z2872,Z4030⟩,⟨(R u82 Z998 82),(R (R Z2009 u111 111) u119 119),(R u63 Z3138 63),(R Z4115 u48 48)⟩,⟨Z1217,(R u12 Z2233 12),Z3574,Z1217⟩⟩,⟨⟨Z342,Z1509,Z2665,(R Z3961 u15 15)⟩,⟨Z722,(R u98 Z1828 98),Z2947,Z4052⟩,⟨Z1053,Z2064,Z3222,(R Z4135 u48 48)⟩,⟨Z1277,Z2309,Z3684,Z1277⟩⟩,⟨⟨(R u65 Z446 65),(R u128 Z1645 128),Z2726,(R Z3977 u15 15)⟩,⟨(R u82 Z901 82),Z1892,Z2998,(R Z4072 u32 32)⟩,⟨(R u82 Z1103 82),Z2114,(R u128 (R u127 Z3295 127) 128),Z4155⟩,⟨(R u82 Z1334 82),Z2371,Z3773,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1403,Z2539,Z3854⟩,⟨(R Z563 u76 76),(R u98 Z1740 98),Z2805,Z4009⟩,⟨Z953,Z1958,(R u128 Z3110 128),Z4100⟩,⟨(R (R Z1180 u95 95) u119 119),Z2196,Z3495,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),Z1473,Z2620,Z3886⟩,⟨Z659,Z1789,(R Z2884 u64 64),Z4037⟩,⟨(R u82 Z1009 82),(R u8 Z2015 8),Z3194,Z4121⟩,⟨Z1236,Z2254,Z3591,Z1236⟩⟩,⟨⟨Z346,Z1530,Z2680,(R Z3965 u15 15)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1850,(R (R Z2961 u123 123) u125 125),Z4059⟩,⟨Z1063,Z2083,(R u63 Z3240 63),(R Z4139 u48 48)⟩,⟨Z1286,(R (R Z2326 u111 111) u125 125),Z3716,Z1286⟩⟩,⟨⟨(R u65 Z452 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2747 u119 119) u125 125),Z3982⟩,⟨(R u82 Z907 82),Z1900,(R u63 Z3019 63),(R Z4076 u32 32)⟩,⟨(R u82 Z1113 82),(R u34 Z2131 34),(R u128 (R u127 Z3299 127) 128),Z4159⟩,⟨Z1363,Z2380,Z3789,Z1363⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1421,(R u34 (R u18 Z2561 18) 34),Z3864⟩,⟨Z638,Z1751,(R u63 Z2815 63),Z4014⟩,⟨Z963,Z1983,(R Z3121 u123 123),Z4107⟩,⟨Z1186,(R Z2218 u111 111),Z3536,Z1186⟩⟩,⟨⟨(R u65 Z238 65),Z1490,(R (R Z2642 u119 119) u123 123),(R (R Z3946 u14 14) u32 32)⟩,⟨Z666,Z1794,Z2904,(R Z4041 u48 48)⟩,⟨Z1025,Z2039,(R Z3201 u64 64),Z4127⟩,⟨Z1262,Z2276,Z3632,Z1262⟩⟩,⟨⟨(R Z350 u72 72),Z1536,Z2696,(R Z3969 u15 15)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1867,Z2966,Z4064⟩,⟨Z1070,Z2094,(R u63 Z3244 63),Z4145⟩,⟨(R u18 Z1303 18),Z2356,Z3722,(R u18 Z1303 18)⟩⟩,⟨⟨(R u12 Z522 12),(R u98 (R u65 Z1692 65) 98),(R (R Z2752 u119 119) u125 125),(R Z3988 u32 32)⟩,⟨(R u82 Z914 82),(R u34 Z1906 34),(R u63 Z3029 63),Z4082⟩,⟨(R u82 Z1121 82),(R u98 Z2152 98),Z3324,Z4163⟩,⟨Z1369,(R u128 Z2473 128),Z3806,Z1369⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1389 u95 95) u123 123),Z2499,Z3830⟩,⟨Z556,(R u98 Z1730 98),Z2768,Z3998⟩,⟨Z934,(R u98 Z1937 98),(R u63 Z3037 63),Z4090⟩,⟨Z1155,(R u98 Z2163 98),Z3335,Z1155⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),Z1438,Z2594,Z3876⟩,⟨Z650,Z1765,(R u63 Z2824 63),(R Z4025 u48 48)⟩,⟨Z970,(R (R Z2005 u111 111) u119 119),(R u63 Z3135 63),Z4112⟩,⟨Z1212,Z2223,Z3543,Z1212⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z1499 u95 95) u125 125),Z2647,(R Z3957 u14 14)⟩,⟨(R Z719 u80 80),(R u34 Z1810 34),Z2934,Z4048⟩,⟨Z1048,Z2054,(R u128 Z3219 128),Z4132⟩,⟨Z1271,Z2300,Z3680,Z1271⟩⟩,⟨⟨(R u65 Z434 65),(R u63 Z1566 63),Z2721,(R Z3974 u15 15)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1886,Z2994,(R Z4069 u32 32)⟩,⟨(R u18 Z1083 18),Z2106,(R u128 (R u127 Z3292 127) 128),Z4152⟩,⟨(R u82 Z1329 82),Z2363,Z3756,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1394,Z2525,Z3840⟩,⟨(R Z560 u76 76),(R u98 Z1736 98),Z2787,Z4006⟩,⟨Z950,(R u98 Z1948 98),(R Z3094 u64 64),Z4096⟩,⟨Z1167,Z2191,Z3488,Z1167⟩⟩,⟨⟨(R u65 Z221 65),Z1469,Z2615,Z3883⟩,⟨Z656,Z1780,(R Z2880 u64 64),Z4033⟩,⟨(R u82 Z999 82),(R (R Z2010 u111 111) u119 119),(R u63 Z3139 63),Z4117⟩,⟨(R Z1231 u72 72),(R u12 Z2239 12),Z3575,(R Z1231 u72 72)⟩⟩,⟨⟨Z343,Z1527,Z2671,(R Z3962 u15 15)⟩,⟨Z761,(R u98 Z1836 98),Z2958,Z4055⟩,⟨Z1057,Z2065,Z3223,(R Z4136 u48 48)⟩,⟨Z1280,Z2320,Z3686,Z1280⟩⟩,⟨⟨(R u65 Z447 65),(R u128 Z1647 128),Z2733,(R Z3978 u15 15)⟩,⟨(R u82 Z902 82),Z1893,Z3001,(R Z4073 u32 32)⟩,⟨(R u82 Z1107 82),Z2115,(R u128 (R u127 Z3296 127) 128),Z4156⟩,⟨Z1341,Z2376,Z3774,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u12 Z1404 12),(R u34 (R u18 Z2551 18) 34),Z3858⟩,⟨(R u16 (R u12 Z584 12) 16),(R u98 Z1742 98),(R u63 Z2808 63),Z4010⟩,⟨Z960,Z1971,(R u128 Z3114 128),Z4102⟩,⟨(R (R Z1181 u95 95) u119 119),Z2205,Z3496,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),Z1478,Z2630,(R (R Z3940 u14 14) u15 15)⟩,⟨Z660,Z1790,Z2898,Z4038⟩,⟨(R u82 Z1011 82),Z2017,(R Z3198 u64 64),Z4122⟩,⟨Z1247,Z2255,Z3595,Z1247⟩⟩,⟨⟨(R Z347 u72 72),Z1532,Z2681,(R (R Z3966 u15 15) u32 32)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1852,(R Z2962 u123 123),Z4060⟩,⟨Z1064,Z2088,(R u63 Z3241 63),(R Z4140 u48 48)⟩,⟨Z1288,(R Z2327 u125 125),Z3718,Z1288⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R u34 (R u1 Z1668 1) 34),(R (R Z2748 u119 119) u125 125),Z3984⟩,⟨(R u82 Z909 82),Z1901,(R u63 Z3023 63),(R Z4077 u32 32)⟩,⟨(R u82 Z1115 82),(R u98 Z2145 98),(R u128 (R u127 Z3300 127) 128),Z4160⟩,⟨Z1364,(R u63 Z2394 63),Z3793,Z1364⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1424,(R u98 (R u82 Z2577 82) 98),Z3866⟩,⟨Z645,Z1752,(R u63 Z2817 63),Z4016⟩,⟨Z964,Z1984,(R u63 Z3125 63),Z4108⟩,⟨Z1189,(R (R Z2219 u111 111) u123 123),Z3538,Z1189⟩⟩,⟨⟨(R u65 Z239 65),(R Z1494 u95 95),(R Z2643 u119 119),(R Z3948 u14 14)⟩,⟨Z669,Z1795,(R u128 Z2905 128),Z4044⟩,⟨Z1032,Z2040,(R u128 Z3214 128),Z4128⟩,⟨Z1264,Z2283,Z3635,Z1264⟩⟩,⟨⟨(R Z351 u72 72),Z1538,Z2699,(R Z3970 u15 15)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1872,Z2977,(R Z4065 u32 32)⟩,⟨Z1072,Z2096,(R u63 Z3245 63),Z4146⟩,⟨(R u82 Z1316 82),Z2357,Z3724,(R u82 Z1316 82)⟩⟩,⟨⟨Z550,(R u98 (R u65 Z1694 65) 98),Z2753,Z3992⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1916 34),(R u63 Z3030 63),Z4083⟩,⟨Z1129,(R u98 Z2154 98),Z3325,Z4164⟩,⟨Z1370,(R u128 Z2475 128),Z3808,Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1390 u95 95) u123 123),Z2511,Z3832⟩,⟨Z557,(R u98 Z1731 98),Z2781,(R Z3999 u48 48)⟩,⟨Z935,(R u98 Z1942 98),Z3071,Z4092⟩,⟨Z1156,Z2170,Z3337,Z1156⟩⟩,⟨⟨(R u1 Z206 1),(R Z1446 u76 76),Z2598,Z3880⟩,⟨Z652,Z1766,(R u63 Z2826 63),Z4028⟩,⟨(R u18 Z981 18),(R Z2006 u111 111),(R u63 Z3136 63),Z4113⟩,⟨Z1213,Z2226,Z3559,Z1213⟩⟩,⟨⟨Z340,Z1500,Z2652,(R Z3959 u14 14)⟩,⟨(R Z720 u80 80),(R u98 Z1826 98),Z2935,Z4049⟩,⟨Z1051,(R Z2060 u72 72),Z3220,(R Z4133 u48 48)⟩,⟨Z1273,Z2302,Z3682,Z1273⟩⟩,⟨⟨(R u65 Z441 65),(R u63 Z1568 63),Z2722,(R Z3975 u15 15)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1887,Z2995,(R (R Z4070 u32 32) u48 48)⟩,⟨(R u18 Z1087 18),Z2109,(R u128 (R u127 Z3293 127) 128),Z4153⟩,⟨(R u82 Z1331 82),Z2368,Z3763,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1398,Z2537,Z3848⟩,⟨(R Z561 u76 76),(R u98 Z1737 98),Z2788,Z4007⟩,⟨Z951,(R u98 Z1949 98),(R Z3096 u64 64),Z4098⟩,⟨(R (R Z1177 u95 95) u119 119),Z2193,Z3491,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z226 65),Z1470,Z2616,Z3884⟩,⟨Z657,Z1781,(R Z2881 u64 64),Z4034⟩,⟨(R u82 Z1000 82),Z2011,(R u63 Z3140 63),Z4118⟩,⟨(R Z1234 u72 72),(R u12 Z2243 12),Z3577,(R Z1234 u72 72)⟩⟩,⟨⟨Z344,Z1528,Z2678,(R Z3963 u15 15)⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1837 98),(R (R Z2959 u123 123) u125 125),(R Z4056 u48 48)⟩,⟨Z1058,Z2070,(R u63 Z3237 63),(R Z4137 u48 48)⟩,⟨Z1282,(R (R Z2323 u111 111) u125 125),Z3688,Z1282⟩⟩,⟨⟨(R u65 Z449 65),(R u128 Z1650 128),Z2736,(R Z3979 u15 15)⟩,⟨(R u82 Z903 82),Z1894,Z3016,(R Z4074 u32 32)⟩,⟨(R u82 Z1108 82),Z2116,(R u128 (R u127 Z3297 127) 128),Z4157⟩,⟨Z1343,Z2378,Z3784,Z1343⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u12 Z1410 12),(R u34 (R u18 Z2557 18) 34),Z3860⟩,⟨Z618,(R u98 (R Z1745 u66 66) 98),(R u63 Z2811 63),Z4012⟩,⟨Z961,Z1979,(R u128 Z3115 128),Z4104⟩,⟨Z1182,Z2211,Z3517,Z1182⟩⟩,⟨⟨(R u65 Z233 65),Z1479,Z2636,(R Z3942 u14 14)⟩,⟨Z663,Z1791,(R u128 Z2900 128),Z4039⟩,⟨Z1021,(R u8 Z2021 8),(R Z3199 u64 64),Z4123⟩,⟨Z1248,(R Z2273 u76 76),Z3596,Z1248⟩⟩,⟨⟨(R Z348 u72 72),Z1534,Z2682,(R Z3967 u15 15)⟩,⟨(R (R Z776 u95 95) u111 111),Z1854,(R (R Z2964 u123 123) u125 125),Z4061⟩,⟨Z1065,Z2091,(R u63 Z3242 63),Z4142⟩,⟨(R u18 Z1290 18),(R (R Z2328 u111 111) u125 125),Z3719,(R u18 Z1290 18)⟩⟩,⟨⟨Z512,(R u34 (R u1 Z1669 1) 34),(R (R Z2750 u119 119) u125 125),Z3986⟩,⟨(R u82 Z910 82),Z1903,(R u63 Z3024 63),(R Z4078 u32 32)⟩,⟨(R u82 Z1119 82),(R u98 Z2148 98),(R u128 Z3316 128),Z4161⟩,⟨Z1366,(R u63 Z2396 63),Z3801,Z1366⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1425,(R u98 (R u82 Z2583 82) 98),Z3873⟩,⟨Z646,Z1754,(R u63 Z2820 63),Z4017⟩,⟨Z966,Z1985,(R u63 Z3126 63),Z4109⟩,⟨(R u8 Z1192 8),(R Z2220 u123 123),Z3539,(R u8 Z1192 8)⟩⟩,⟨⟨Z282,(R (R Z1495 u95 95) u125 125),(R Z2644 u123 123),(R (R Z3952 u14 14) u48 48)⟩,⟨Z670,Z1796,(R Z2908 u119 119),Z4045⟩,⟨Z1037,Z2042,(R u128 Z3215 128),Z4129⟩,⟨Z1265,Z2294,Z3639,Z1265⟩⟩,⟨⟨(R u8 Z357 8),Z1540,Z2700,(R Z3971 u15 15)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1875,Z2978,(R Z4066 u32 32)⟩,⟨Z1074,Z2100,(R u63 Z3246 63),Z4148⟩,⟨(R u82 Z1319 82),Z2358,Z3735,(R u82 Z1319 82)⟩⟩,⟨⟨Z551,(R u98 (R u65 Z1695 65) 98),Z2755,Z3993⟩,⟨Z917,(R u34 Z1917 34),(R u63 Z3031 63),Z4084⟩,⟨Z1151,(R u98 Z2157 98),Z3328,Z4165⟩,⟨Z1375,(R u128 Z2478 128),Z3826,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1392 u95 95) u123 123),Z2512,Z3835⟩,⟨Z558,(R u98 Z1732 98),Z2782,(R Z4000 u48 48)⟩,⟨Z937,(R u98 Z1943 98),(R Z3092 u64 64),Z4093⟩,⟨Z1158,Z2179,Z3339,Z1158⟩⟩,⟨⟨(R u1 Z207 1),Z1447,Z2604,Z3881⟩,⟨Z653,Z1777,Z2859,Z4029⟩,⟨(R u82 Z997 82),(R (R Z2008 u111 111) u119 119),(R u63 Z3137 63),Z4114⟩,⟨Z1215,Z2231,Z3572,Z1215⟩⟩,⟨⟨Z341,Z1507,Z2656,(R Z3960 u14 14)⟩,⟨(R Z721 u80 80),(R u98 Z1827 98),Z2938,(R Z4050 u32 32)⟩,⟨Z1052,(R Z2063 u72 72),Z3221,(R Z4134 u48 48)⟩,⟨Z1274,Z2307,Z3683,Z1274⟩⟩,⟨⟨(R u65 Z443 65),(R u63 Z1571 63),Z2724,(R Z3976 u15 15)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1888,Z2997,(R Z4071 u32 32)⟩,⟨Z1100,Z2112,(R u128 (R u127 Z3294 127) 128),Z4154⟩,⟨(R u82 Z1332 82),Z2370,Z3765,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u12 Z1402 12),Z2538,Z3849⟩,⟨(R Z562 u76 76),(R u98 Z1739 98),Z2804,Z4008⟩,⟨Z952,(R u98 Z1950 98),(R u128 Z3109 128),Z4099⟩,⟨(R (R Z1179 u95 95) u119 119),Z2195,Z3493,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),Z1471,Z2619,Z3885⟩,⟨Z658,Z1782,(R Z2883 u64 64),(R Z4035 u32 32)⟩,⟨(R u82 Z1007 82),Z2014,Z3177,Z4120⟩,⟨Z1235,Z2250,Z3579,Z1235⟩⟩,⟨⟨Z345,Z1529,Z2679,(R Z3964 u15 15)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1839 98),(R (R Z2960 u123 123) u125 125),Z4058⟩,⟨Z1059,Z2076,(R u63 Z3239 63),(R Z4138 u48 48)⟩,⟨Z1285,(R (R Z2325 u111 111) u125 125),Z3704,Z1285⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1653 u80 80) u95 95),Z2745,(R Z3980 u15 15)⟩,⟨(R u82 Z906 82),Z1898,Z3017,(R Z4075 u32 32)⟩,⟨(R u82 Z1109 82),Z2117,(R u128 (R u127 Z3298 127) 128),Z4158⟩,⟨Z1355,Z2379,Z3787,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u12 Z1414 12),(R u34 (R u18 Z2560 18) 34),Z3861⟩,⟨Z637,Z1746,(R u63 Z2814 63),Z4013⟩,⟨Z962,Z1982,Z3117,(R Z4105 u48 48)⟩,⟨(R u8 Z1185 8),(R (R Z2217 u111 111) u123 123),Z3531,(R u8 Z1185 8)⟩⟩,⟨⟨(R u65 Z237 65),Z1481,(R (R Z2641 u119 119) u123 123),(R Z3944 u14 14)⟩,⟨Z664,Z1792,(R u128 Z2903 128),Z4040⟩,⟨Z1023,(R u8 Z2030 8),(R Z3200 u64 64),(R Z4124 u48 48)⟩,⟨Z1260,(R Z2275 u76 76),Z3620,Z1260⟩⟩,⟨⟨(R Z349 u72 72),Z1535,Z2694,(R Z3968 u15 15)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1866,Z2965,Z4062⟩,⟨Z1069,Z2093,(R u63 Z3243 63),Z4144⟩,⟨(R u18 Z1299 18),Z2329,Z3721,(R u18 Z1299 18)⟩⟩,⟨⟨(R u12 Z515 12),(R u98 (R u65 Z1689 65) 98),(R Z2751 u125 125),(R Z3987 u32 32)⟩,⟨(R u82 Z912 82),Z1905,(R u63 Z3025 63),Z4080⟩,⟨(R u82 Z1120 82),(R u98 Z2151 98),Z3317,Z4162⟩,⟨Z1367,(R u63 Z2399 63),Z3803,Z1367⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1427,(R u98 (R u82 Z2586 82) 98),Z3874⟩,⟨Z647,Z1763,(R u63 Z2821 63),(R Z4019 u32 32)⟩,⟨Z967,Z1991,(R u63 Z3127 63),Z4110⟩,⟨(R u8 Z1201 8),(R (R Z2221 u111 111) u123 123),Z3540,(R u8 Z1201 8)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R (R Z1496 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),(R Z3955 u14 14)⟩,⟨Z707,Z1799,Z2912,Z4046⟩,⟨Z1038,Z2043,(R u128 Z3216 128),Z4130⟩,⟨Z1267,Z2297,Z3641,Z1267⟩⟩,⟨⟨Z406,Z1548,Z2707,(R (R Z3972 u15 15) u48 48)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1877,Z2990,(R Z4067 u32 32)⟩,⟨Z1076,Z2102,(R (R u63 Z3247 63) u64 64),Z4149⟩,⟨(R u82 Z1323 82),Z2359,Z3738,(R u82 Z1323 82)⟩⟩,⟨⟨Z554,(R u34 Z1720 34),Z2762,Z3994⟩,⟨Z922,(R u98 Z1932 98),(R u63 Z3035 63),(R Z4085 u48 48)⟩,⟨Z1153,(R u98 Z2160 98),Z3331,Z4166⟩,⟨Z1381,(R (R Z2483 u80 80) u111 111),Z3828,Z1381⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
