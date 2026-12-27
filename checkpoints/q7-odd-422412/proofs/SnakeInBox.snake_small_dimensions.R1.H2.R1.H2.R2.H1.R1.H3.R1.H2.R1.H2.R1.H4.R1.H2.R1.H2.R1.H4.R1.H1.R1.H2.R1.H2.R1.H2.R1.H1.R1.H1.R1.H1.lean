import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2574514 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119856431841296) (lf 155655) (lf 155655)) (lf 8486322024707362447522) (lf 58829979607051) (lf 1974479)) (node (node (lf 43433863553039) (lf 102266258800686) (lf 43433863553039) (lf 43433863553039)) (lf 11745419407) (lf 133605092925651) (lf 136905641238745)) (node (node (lf 10671546503) (lf 131956025983066) (lf 10671546503) (lf 10671546503)) (lf 93696104730989123407757334) (lf 50033349713947) (lf 3490079)) (node (lf 1286173) (lf 139100906021021) (lf 15638257891) (lf 3490139))) (node (node (node (lf 4765048839) (lf 10469810204) (lf 4765048839) (lf 4765048839)) (lf 12416524425) (lf 7315496973) (lf 13577380161132188991536)) (node (node (lf 113811198828687) (lf 119858981978166) (lf 113811198828687) (lf 113811198828687)) (lf 11879653521) (lf 7852499029) (lf 114852675792889672658288700)) (node (node (lf 14563860629) (lf 16242262122) (lf 14563860629) (lf 14563860629)) (lf 1515703) (lf 51133398294557) (lf 3408175)) (node (lf 18144022454287) (lf 1540280) (lf 136905372803273) (lf 3359083))) (node (node (node (lf 11342520455) (lf 10604027934) (lf 11342520455) (lf 11342520455)) (lf 129205167022219) (lf 12322848423588720590862) (lf 1099011914909499570)) (node (node (lf 1204243) (lf 16241868858) (lf 1204243) (lf 1204243)) (lf 133602945163411) (lf 103367511432038939215151126) (lf 1007679)) (node (lf 50029725442059) (lf 67623924949035) (lf 16980353181) (lf 3359035)) (node (lf 158331889238044) (lf 56630687899719) (lf 13355992207350703931434) (lf 3342709))) (node (node (node (lf 13624369291) (lf 14362001443) (lf 13624369291) (lf 13624369291)) (lf 12684992653) (lf 14027448525) (lf 1135041812513849524)) (node (node (lf 10537312403) (lf 128656685744206) (lf 10537312403) (lf 10537312403)) (lf 12416622741) (lf 136903762043093) (lf 3482023)) (node (lf 102814874558603) (lf 1548349) (lf 133606435250403) (lf 3457359)) (node (lf 1482925) (lf 7047028807) (lf 62129722466349) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 131951059927056) (lf 1335431) (lf 1335431)) (lf 3288670247) (lf 120410282221707) (lf 1925295)) (node (node (lf 25840603750407) (lf 119858445107246) (lf 25840603750407) (lf 25840603750407)) (lf 62125695688749) (lf 120410953375891) (lf 136905573990584)) (node (node (lf 14429642887) (lf 15435874405) (lf 14429642887) (lf 14429642887)) (lf 100617327796375) (lf 104576584825608357357895706) (lf 3293473)) (node (lf 51131384602653) (lf 16980091053) (lf 1044962122311188646) (lf 3514795))) (node (node (node (lf 11208302727) (lf 16241623068) (lf 11208302727) (lf 11208302727)) (lf 32438747504683) (lf 13758980237) (lf 16175145169)) (node (node (lf 1187857) (lf 131953610063926) (lf 1187857) (lf 1187857)) (lf 1466419) (lf 14295916693) (lf 139104664395965)) (node (node (lf 14564139145) (lf 136355548954736) (lf 14564139145) (lf 14564139145)) (lf 1515701) (lf 12839352759550854397980) (lf 3522863)) (node (lf 86441664234464075638292494) (lf 614467) (lf 1080992019110232232) (lf 3539307))) (node (node (node (lf 1812062219) (lf 16241639454) (lf 1812062219) (lf 1812062219)) (lf 1417261) (lf 14027448519) (lf 68727597867061)) (node (node (lf 5570256915) (lf 14362001475) (lf 5570256915) (lf 5570256915)) (lf 8929043885775664726162) (lf 119311441748119) (lf 14093889000144529768510)) (node (lf 32437673615371) (lf 94905178124558541550665754) (lf 6376087583) (lf 3522875)) (node (lf 417827) (lf 56630687883271) (lf 130307900334251) (lf 3449251))) (node (node (node (lf 9887797121271134789642) (lf 15435874339) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 25841409253391) (lf 16174948557) (lf 8121147447)) (node (node (lf 1237015) (lf 138552290541646) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 1777879) (lf 3522823)) (node (lf 120407194820755) (lf 68723570860077) (lf 827491) (lf 3244369)) (node (lf 56628003282983) (lf 13490512009) (lf 139104396091627) (lf 3506559)))) (node (node (node (node (lf 89070240874630) (lf 86871887822876) (lf 89070240874630) (lf 89070240874630)) (lf 7046832169) (lf 129207314768011) (lf 1080992568866095278)) (node (node (lf 87420906365067) (lf 131953073193006) (lf 87420906365067) (lf 87420906365067)) (lf 62125695672337) (lf 981902380739747986) (lf 8389615675)) (node (node (lf 118209782145171) (lf 16643981413) (lf 118209782145171) (lf 118209782145171)) (lf 101167352037526) (lf 121510733373595) (lf 3227941)) (node (lf 121506572181645) (lf 4228341807) (lf 66527500755017) (lf 3309923))) (node (node (node (lf 13355835527) (lf 10940039198) (lf 13355835527) (lf 13355835527)) (lf 58827831894059) (lf 15906611405) (lf 1085497268139327664)) (node (node (lf 97316511015049) (lf 12482797626) (lf 97316511015049) (lf 97316511015049)) (lf 11289668610479358230546) (lf 16443482325) (lf 139104597278908)) (node (node (lf 118759605059720) (lf 138555109113976) (lf 118759605059720) (lf 118759605059720)) (lf 16711622825) (lf 14832853149) (lf 3359031)) (node (lf 86441664369572064459407374) (lf 11953940565911115726914) (lf 59930565173291) (lf 3285391))) (node (node (node (lf 5033517067) (lf 11678277678) (lf 5033517067) (lf 5033517067)) (lf 7315267629) (lf 1712209) (lf 136905641320661)) (node (node (lf 12013707411) (lf 16107044931) (lf 12013707411) (lf 12013707411)) (lf 4094074931) (lf 118761685926038) (lf 3162371)) (node (lf 50031738707979) (lf 103916399648923) (lf 14832836817) (lf 3227973)) (node (lf 1466531) (lf 127008023109831) (lf 1062978719843958954) (lf 3187075))) (node (node (node (lf 112711552966797) (lf 16107044899) (lf 112711552966797) (lf 112711552966797)) (lf 11142112669538808283150) (lf 16174948497) (lf 2039929)) (node (node (lf 30238650327047) (lf 128657222615126) (lf 30238650327047) (lf 30238650327047)) (lf 34638441930775) (lf 16711885013) (lf 3244301)) (node (lf 120409073868947) (lf 12685107381) (lf 1892455) (lf 3359063)) (node (lf 56628540137479) (lf 15638143177) (lf 139104396091565) (lf 9663963152)))) (node (node (node (node (lf 1543626759) (lf 102265050841116) (lf 1543626759) (lf 1543626759)) (lf 15637749927) (lf 1679437) (lf 62129722499121)) (node (node (lf 96217938911371) (lf 102266795671606) (lf 96217938911371) (lf 96217938911371)) (lf 11879702673) (lf 5973385299) (lf 2072701)) (node (node (lf 118209782145159) (lf 16242229350) (lf 118209782145159) (lf 118209782145159)) (lf 66524279136297) (lf 120960977551514) (lf 3211559)) (node (lf 990895282651873428) (lf 4228243487) (lf 108807751456828358694338600) (lf 3457383))) (node (node (node (lf 7305658333200028598407) (lf 10603749406) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102815948431499) (lf 44535523139599) (lf 133605898215603)) (node (node (lf 936828446616682632) (lf 12483076154) (lf 936828446616682632) (lf 936828446616682632)) (lf 102816485367955) (lf 48934106488855) (lf 1056863)) (node (lf 50029859676187) (lf 33539064487979) (lf 16980353237) (lf 3506487)) (node (lf 10671571086) (lf 14228750536) (lf 58830516477995) (lf 3457393))) (node (node (node (lf 10403045515) (lf 12483584058) (lf 10403045515) (lf 10403045515)) (lf 15906218155) (lf 44535523123217) (lf 139104933028053)) (node (node (lf 12013756563) (lf 117661569302606) (lf 12013756563) (lf 12013756563)) (lf 12685058227) (lf 1777753) (lf 3326211)) (node (lf 102815008792731) (lf 103366643826858) (lf 1769680) (lf 3260747)) (node (lf 1417379) (lf 1035941177416278150) (lf 68726792478797) (lf 3416479))) (node (node (node (lf 25839664226311) (lf 16644333688) (lf 25839664226311) (lf 25839664226311)) (lf 97318524477583) (lf 50033618214931) (lf 113643749955258445950943320)) (node (node (lf 10256632915856606773254) (lf 138552827412566) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 65424633258007) (lf 2040025) (lf 3490077)) (node (lf 8043618172539944263826) (lf 103916399665309) (lf 13208400238713586335814) (lf 3539287)) (node (lf 100617059360903) (lf 58829174317131) (lf 1135037413930401964) (lf 102264245534736))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 9664503824) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486285992611741450374) (lf 99740291179273090748661770) (lf 1974447)) (node (node (lf 25840603750411) (lf 11677491246) (lf 25840603750411) (lf 25840603750411)) (lf 792729753094504590) (lf 133605361361107) (lf 136905641107641)) (node (node (lf 12282224791) (lf 16242131034) (lf 12282224791) (lf 12282224791)) (lf 93696104730988573316399126) (lf 67626072694811) (lf 3522847)) (node (lf 33537319477275) (lf 12685058205) (lf 128108608643271) (lf 3539291))) (node (node (node (lf 79187223900077411688054791) (lf 126454307012636) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15637881001) (lf 14027432139) (lf 13577380161132188794928)) (node (node (lf 7600842263877932630150) (lf 12214640694) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 16174686377) (lf 14564368595) (lf 114852675792889672121417788)) (node (node (lf 12416376969) (lf 136355146301546) (lf 12416376969) (lf 12416376969)) (lf 16711622839) (lf 68725718605901) (lf 3440943)) (node (lf 17044242358287) (lf 1540272) (lf 136905372803241) (lf 3391851))) (node (node (node (lf 13490266249) (lf 126454441230366) (lf 13490266249) (lf 13490266249)) (lf 6862972516324592599178) (lf 12322848423038629232654) (lf 133605831098546)) (node (node (lf 1812127763) (lf 136351925076026) (lf 1812127763) (lf 1812127763)) (lf 133603213598867) (lf 103367511432038939215052822) (lf 974943)) (node (lf 50031738724379) (lf 67623924949019) (lf 9298154428528259072156) (lf 3391803)) (node (lf 158331889238032) (lf 56630687948871) (lf 15906726115) (lf 3252619))) (node (node (node (lf 13624500363) (lf 14362632278) (lf 13624500363) (lf 13624500363)) (lf 15906349229) (lf 14027448521) (lf 1135043461982617780)) (node (node (lf 12147990677) (lf 131955220676686) (lf 12147990677) (lf 12147990677)) (lf 16443187381) (lf 14564384981) (lf 3514795)) (node (lf 120407060603019) (lf 33539064504349) (lf 128658297348258) (lf 3490127)) (node (lf 98967590600866) (lf 14027399367) (lf 110016382146554406048989228) (lf 3408255)))) (node (node (node (node (lf 1204363) (lf 16241524752) (lf 1204363) (lf 1204363)) (lf 3825541159) (lf 129206375243915) (lf 1892559)) (node (node (lf 43432789794823) (lf 11677769774) (lf 43432789794823) (lf 43432789794823)) (lf 26941189333009) (lf 133605092909203) (lf 136904768684216)) (node (node (lf 14429905047) (lf 15704342629) (lf 14429905047) (lf 14429905047)) (lf 828762948696850582) (lf 104576584825607806998102042) (lf 3326241)) (node (lf 85837127663781805736280076) (lf 16980091037) (lf 1908841) (lf 3162467))) (node (node (node (lf 13355786375) (lf 136349911810076) (lf 13355786375) (lf 13355786375)) (lf 58827026571307) (lf 14832771277) (lf 16175145137)) (node (node (lf 44533509398537) (lf 16241836086) (lf 44533509398537) (lf 44533509398537)) (lf 32439284441139) (lf 14832836821) (lf 139104127525053)) (node (node (lf 101165137297544) (lf 138554572243056) (lf 101165137297544) (lf 101165137297544)) (lf 16711622837) (lf 14832853205) (lf 3162419)) (node (lf 86441664369572614550798358) (lf 680003) (lf 1117020816129196200) (lf 3178861))) (node (node (node (lf 5033287691) (lf 136350046027806) (lf 5033287691) (lf 5033287691)) (lf 3288703019) (lf 14027448463) (lf 13724918087123332661300)) (node (node (lf 5570453523) (lf 14630469699) (lf 5570453523) (lf 5570453523)) (lf 8929061900174174208146) (lf 119311441649815) (lf 8658067577)) (node (lf 50029859659787) (lf 94905178124558541550600218) (lf 6376054863) (lf 3350935)) (node (lf 811043) (lf 118211393167559) (lf 15772442827) (lf 3473785))) (node (node (node (lf 95118293049483) (lf 15436374118) (lf 95118293049483) (lf 95118293049483)) (lf 11142112670088899674150) (lf 14027432081) (lf 7986798679)) (node (node (lf 30238650327059) (lf 119861129461846) (lf 30238650327059) (lf 30238650327059)) (lf 31339772796967) (lf 136903762043081) (lf 3178761)) (node (lf 102815008776331) (lf 68723570860061) (lf 860261) (lf 3162451)) (node (lf 56628540153895) (lf 14564335817) (lf 139104127639757) (lf 3539327)))) (node (node (node (node (lf 1105927) (lf 10940022812) (lf 1105927) (lf 1105927)) (lf 7046897705) (lf 981897982156300426) (lf 1974385)) (node (node (lf 87420906365063) (lf 16241770542) (lf 87420906365063) (lf 87420906365063)) (lf 62125695639569) (lf 1089988771796639890) (lf 8255266907)) (node (node (lf 100615985488007) (lf 16912449637) (lf 100615985488007) (lf 100615985488007)) (lf 100617260679318) (lf 120960977617098) (lf 3260709)) (node (lf 121508719730837) (lf 4228341791) (lf 66527500754985) (lf 3342691))) (node (node (node (lf 11208417415) (lf 95668115193886) (lf 11208417415) (lf 11208417415)) (lf 58827831861259) (lf 14832738445) (lf 134706483716307)) (node (node (lf 114908697059465) (lf 113262180548666) (lf 114908697059465) (lf 114908697059465)) (lf 102816619602099) (lf 14832803989) (lf 139104060407996)) (node (lf 118759605043336) (lf 2039993) (lf 139103053766869) (lf 3408183)) (node (lf 87421577519247) (lf 1679561) (lf 67627280850987) (lf 3375473))) (node (node (node (lf 9597722763) (lf 12214255651) (lf 9597722763) (lf 9597722763)) (lf 7315365933) (lf 62127843434573) (lf 136905641320629)) (node (node (lf 10403111059) (lf 1982531) (lf 10403111059) (lf 10403111059)) (lf 7852171315) (lf 972895731106496662) (lf 3187075)) (node (lf 85232590957988797898440714) (lf 103916399583387) (lf 14765719760) (lf 3260741)) (node (lf 1859747) (lf 118211393151111) (lf 1941613) (lf 3219847))) (node (node (node (lf 1171471) (lf 16107462768) (lf 1171471) (lf 1171471)) (lf 97318524510375) (lf 8855378520966094717072) (lf 66528440393833)) (node (node (lf 47830836371463) (lf 131955757547606) (lf 47830836371463) (lf 47830836371463)) (lf 31339772698647) (lf 1777877) (lf 3490065)) (node (lf 120409073868939) (lf 12685107373) (lf 65427989127267) (lf 3424599)) (node (lf 88859811120682653817520134) (lf 14564270217) (lf 139104127393965) (lf 10939924496)))) (node (node (node (node (lf 4764852231) (lf 113260167282716) (lf 4764852231) (lf 4764852231)) (lf 12416589993) (lf 6241755211) (lf 70926084153425)) (node (node (lf 113810124955787) (lf 12214362166) (lf 113810124955787) (lf 113810124955787)) (lf 16174686383) (lf 6241820755) (lf 68726792364093)) (node (node (lf 7896026205551422750854) (lf 136354877866086) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1405189058262892584) (lf 120410617757850) (lf 3162411)) (node (lf 990895282651873420) (lf 12685090993) (lf 136905372803303) (lf 3506535))) (node (node (node (lf 1188989886728839174) (lf 113260301500446) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 129205167038635) (lf 43435743043599) (lf 134156727894226)) (node (node (lf 936845489248256140) (lf 126456320278586) (lf 936845489248256140) (lf 936845489248256140)) (lf 133603213615283) (lf 65426781003847) (lf 1056831)) (node (lf 32437539397651) (lf 33539064487963) (lf 14832803997) (lf 3522871)) (node (lf 10671538318) (lf 1630279) (lf 13355992207901063921738) (lf 3482023))) (node (node (node (lf 11476787339) (lf 1335363) (lf 11476787339) (lf 11476787339)) (lf 12685025453) (lf 62127843434513) (lf 139104933028021)) (node (node (lf 14161240211) (lf 119860592590926) (lf 14161240211) (lf 14161240211)) (lf 12148170901) (lf 66526426882133) (lf 3350935)) (node (lf 120407194837147) (lf 103366643826842) (lf 1859683) (lf 3359055)) (node (lf 1482915) (lf 1035945575462789254) (lf 68726792478765) (lf 3473789))) (node (node (node (lf 43431850270727) (lf 16912449571) (lf 43431850270727) (lf 43431850270727)) (lf 11879702695) (lf 12470386349580669698066) (lf 113643749955258445950943288)) (node (node (lf 10671546515) (lf 14630559834) (lf 10671546515) (lf 10671546515)) (lf 65424633159703) (lf 1794139) (lf 3408159)) (node (lf 8043618172539944263818) (lf 139100906021045) (lf 13208400238713586335782) (lf 3359067)) (node (lf 127005875364007) (lf 58829979639883) (lf 1135039063399170220) (lf 9664225296))))) (node (node (node (node (node (lf 1138823) (lf 126453501706256) (lf 1138823) (lf 1138823)) (lf 8486322021408760414342) (lf 120410416455883) (lf 1925351)) (node (node (lf 43432789794827) (lf 113261375242286) (lf 43432789794827) (lf 43432789794827)) (lf 1450033) (lf 133604958691475) (lf 136905574121688)) (node (node (lf 14429708439) (lf 136354072559706) (lf 14429708439) (lf 14429708439)) (lf 101717107957911) (lf 104576584825608357357961290) (lf 3178785)) (node (lf 51129505521691) (lf 16980091061) (lf 15504007367) (lf 3244381))) (node (node (node (lf 9597689991) (lf 128653330300956) (lf 9597689991) (lf 9597689991)) (lf 8560118009301034123400) (lf 14832738507) (lf 13577380161131920359472)) (node (node (lf 7600842271574581174410) (lf 126456051843126) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 16174686353) (lf 14832804051) (lf 139104664527069)) (node (node (lf 14564139159) (lf 138554169589866) (lf 14564139159) (lf 14564139159)) (lf 12416639145) (lf 68725718605853) (lf 3457327)) (node (lf 52228882915343) (lf 1507504) (lf 132506789159081) (lf 3457387))) (node (node (node (lf 900812294115631238) (lf 128653464518686) (lf 900812294115631238) (lf 900812294115631238)) (lf 8633859947400709554314) (lf 114912858300615) (lf 2007157)) (node (node (lf 3422740499) (lf 138550948364346) (lf 3422740499) (lf 3422740499)) (lf 6863008549520194945170) (lf 103367511432038389123694614) (lf 974911)) (node (lf 32437673615379) (lf 67623924883483) (lf 6376087639) (lf 3473723)) (node (lf 319523) (lf 47834057990151) (lf 15906726091) (lf 3375481))) (node (node (node (lf 7453250302387237781643) (lf 14630469667) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1433647) (lf 16174948559) (lf 8121147495)) (node (node (lf 14295474325) (lf 16242032718) (lf 14295474325) (lf 14295474325)) (lf 12685058197) (lf 14564384969) (lf 3547567)) (node (lf 120409073885339) (lf 68723570860085) (lf 133056343859362) (lf 3539279)) (node (lf 1368103) (lf 14564270279) (lf 110016824868412175078228012) (lf 3441023)))) (node (node (node (node (lf 1335435) (lf 136349106503696) (lf 1335435) (lf 1335435)) (lf 7046766631) (lf 129207314800843) (lf 1892527)) (node (node (lf 43433863536647) (lf 126455514972206) (lf 43433863536647) (lf 43433863536647)) (lf 62125695688745) (lf 133605361344659) (lf 8389615723)) (node (node (lf 100615985488019) (lf 16107044965) (lf 100615985488019) (lf 100615985488019)) (lf 101167352135846) (lf 121510733439179) (lf 3178789)) (node (lf 103914386186389) (lf 9298010295745849426076) (lf 66528037642343) (lf 3195235))) (node (node (node (lf 10134610055) (lf 138548935098396) (lf 10134610055) (lf 10134610055)) (lf 58827831877675) (lf 15906513101) (lf 16174948529)) (node (node (lf 82209907429036952849072140) (lf 136351656640566) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 32439284424723) (lf 16443449557) (lf 139104597410012)) (node (node (lf 118757323341960) (lf 16644980856) (lf 118757323341960) (lf 118757323341960)) (lf 16711622837) (lf 14832853197) (lf 3277107)) (node (lf 86441664369572614550798350) (lf 811075) (lf 1117024664621220008) (lf 3309933))) (node (node (node (lf 2885902347) (lf 138549069316126) (lf 2885902347) (lf 2885902347)) (lf 7315234859) (lf 13893197967) (lf 13724936101521842143284)) (node (node (lf 10134659219) (lf 15435874371) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 118761685926086) (lf 8658067569)) (node (lf 50031738740763) (lf 94905178124557991190806554) (lf 6376054815) (lf 3547567)) (node (lf 1368227) (lf 127008023060679) (lf 15772442795) (lf 3506553))) (node (node (node (lf 112710479093899) (lf 15704342563) (lf 112710479093899) (lf 112710479093899)) (lf 11142112670088899674126) (lf 16174948553) (lf 7986798647)) (node (node (lf 47830836371475) (lf 14362124374) (lf 47830836371475) (lf 47830836371475)) (lf 31339772796951) (lf 14564384969) (lf 3227913)) (node (lf 120407194820747) (lf 68723570810909) (lf 893029) (lf 3293523)) (node (lf 30239724199943) (lf 15638077641) (lf 139104127639725) (lf 85771570872336)))) (node (node (node (node (lf 1543577607) (lf 95667980976156) (lf 1543577607) (lf 1543577607)) (lf 11879653543) (lf 1053955576194228362) (lf 62129722695761)) (node (node (lf 96217938927759) (lf 136351119769646) (lf 96217938927759) (lf 96217938927759)) (lf 11879702701) (lf 1089990970819895442) (lf 8255266875)) (node (node (lf 118208171532423) (lf 128658296356966) (lf 118208171532423) (lf 118208171532423)) (lf 1515577) (lf 990912328639266970) (lf 3309861)) (node (lf 846763051944411276) (lf 4228309039) (lf 66528037642313) (lf 3359079))) (node (node (node (lf 13355901063) (lf 100066161770526) (lf 13355901063) (lf 13355901063)) (lf 90068884532266470469812234) (lf 8707854109071898132620) (lf 134706483716275)) (node (node (lf 114910844559497) (lf 117660227125306) (lf 114910844559497) (lf 114910844559497)) (lf 100617462112403) (lf 1761367) (lf 1056891)) (node (lf 1269787) (lf 16711622825) (lf 139103053766861) (lf 3424567)) (node (lf 87421510402190) (lf 1745097) (lf 59930564976683) (lf 3408241))) (node (node (node (lf 10403029131) (lf 12215148598) (lf 10403029131) (lf 10403029131)) (lf 11879686315) (lf 44535523155985) (lf 139104664576213)) (node (node (lf 12013723795) (lf 16643981379) (lf 12013723795) (lf 12013723795)) (lf 4094107701) (lf 118761685827734) (lf 3293443)) (node (lf 87421711769747) (lf 102816351084699) (lf 1802456) (lf 3293509)) (node (lf 10773348927599370633250) (lf 127008023044231) (lf 68727060930667) (lf 3375485))) (node (node (node (lf 25839664226315) (lf 1982499) (lf 25839664226315) (lf 25839664226315)) (lf 97318524510351) (lf 1728595) (lf 66528306077785)) (node (node (lf 47832447049751) (lf 16242098262) (lf 47832447049751) (lf 47832447049751)) (lf 30239992635415) (lf 16711885001) (lf 3211543)) (node (lf 6862900449933387776138) (lf 12685107357) (lf 57731273482279) (lf 3473751)) (node (lf 100616656707719) (lf 1663051) (lf 1135039063399416012) (lf 95667175669776)))) (node (node (node (node (lf 2617434119) (lf 117658213859356) (lf 2617434119) (lf 2617434119)) (lf 11879653513) (lf 7315497035) (lf 62129454063665)) (node (node (lf 96217938911367) (lf 113261912113206) (lf 96217938911367) (lf 96217938911367)) (lf 11879686289) (lf 7852433491) (lf 114852675792889672658419804)) (node (node (lf 10134659209) (lf 138553901154406) (lf 10134659209) (lf 10134659209)) (lf 12416639157) (lf 1810525) (lf 3309867)) (node (lf 990895282651824268) (lf 12617973936) (lf 136904835915977) (lf 3539303))) (node (node (node (lf 9731907719) (lf 117658348077086) (lf 9731907719) (lf 9731907719)) (lf 102816082649227) (lf 12322848423588720623686) (lf 134156727894194)) (node (node (lf 936845489248256136) (lf 128655343566906) (lf 936845489248256136) (lf 936845489248256136)) (lf 102816619585683) (lf 47834326425623) (lf 1007735)) (node (lf 50029725442067) (lf 33539064422427) (lf 16980353229) (lf 3309881)) (node (lf 87421510402190) (lf 47834058006599) (lf 13355992207901063921706) (lf 3539313))) (node (node (node (lf 13624270987) (lf 13825064995) (lf 13624270987) (lf 13624270987)) (lf 11879686285) (lf 62127843385361) (lf 1135043461982863540)) (node (node (lf 14161436819) (lf 13825253454) (lf 14161436819) (lf 14161436819)) (lf 16443154611) (lf 66526426882121) (lf 3416479)) (node (lf 102814874558611) (lf 103366643761306) (lf 13060754226330580041762) (lf 3408207)) (node (lf 1417385) (lf 1646665) (lf 68727060930637) (lf 3539325))) (node (node (node (lf 25840603766799) (lf 16912769148) (lf 25840603766799) (lf 25840603766799)) (lf 11879702671) (lf 12470404363979179180050) (lf 113643749955258445950812216)) (node (node (lf 12282159251) (lf 126458467762266) (lf 12282159251) (lf 12282159251)) (lf 93696104730989123407855654) (lf 51133398278171) (lf 3440927)) (node (lf 8043618171440365453450) (lf 103916399599773) (lf 13208400238713586106406) (lf 3391835)) (node (lf 127005875298439) (lf 50033081278475) (lf 1974507) (lf 113259361976336))))) (node (node (node (node (node (lf 1204359) (lf 128652524994576) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 129207314784459) (lf 1925327)) (node (node (lf 43433863536651) (lf 117659421818926) (lf 43433863536651) (lf 43433863536651)) (lf 26941189365777) (lf 133605361377491) (lf 136905574121656)) (node (node (lf 12282159239) (lf 138553095848026) (lf 12282159239) (lf 12282159239)) (lf 101717107859607) (lf 104576584825608357357961242) (lf 3244321)) (node (lf 51129237069837) (lf 12684992669) (lf 15504007335) (lf 3318163))) (node (node (node (lf 10134560903) (lf 131951865233436) (lf 10134560903) (lf 10134560903)) (lf 1400875) (lf 15906480331) (lf 16175177937)) (node (node (lf 7600842271574581174406) (lf 128655075131446) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 8855234388183685070992) (lf 16443416787) (lf 139104664527037)) (node (node (lf 14564139157) (lf 16242311280) (lf 14564139157) (lf 14564139157)) (lf 16711622839) (lf 68725718556701) (lf 3506479)) (node (lf 52228882882575) (lf 581699) (lf 136904835670185) (lf 3506539))) (node (node (node (lf 1138699) (lf 131951999451166) (lf 1138699) (lf 1138699)) (lf 8633913990596238000266) (lf 14027448523) (lf 68727597867093)) (node (node (lf 3422773267) (lf 13825065027) (lf 3422773267) (lf 3422773267)) (lf 8929061901273753084066) (lf 119311441748167) (lf 778303)) (node (lf 50029859659795) (lf 94905178124558541550665770) (lf 6376087631) (lf 3506491)) (node (lf 352291) (lf 56630151012359) (lf 15906726059) (lf 3424633))) (node (node (node (lf 9887797121270329483274) (lf 14631067738) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 26941189349415) (lf 14027448465) (lf 8121147479)) (node (node (lf 954862087519248530) (lf 136353267253326) (lf 954862087519248530) (lf 954862087519248530)) (lf 16443220149) (lf 16711885015) (lf 3383707)) (node (lf 102815008776339) (lf 33539064438813) (lf 133056612294818) (lf 3178833)) (node (lf 30239724216359) (lf 15638012103) (lf 110016824881924623227781164) (lf 3473791)))) (node (node (node (node (lf 1335443) (lf 138548129792016) (lf 1335443) (lf 1335443)) (lf 3825606697) (lf 120410416439435) (lf 1695919)) (node (node (lf 43433863667727) (lf 128654538260526) (lf 43433863667727) (lf 43433863667727)) (lf 62125695688721) (lf 1089990970954121427) (lf 8389615707)) (node (node (lf 118208171532435) (lf 1982565) (lf 118208171532435) (lf 118208171532435)) (lf 101167352135830) (lf 121510733439131) (lf 3195173)) (node (lf 121506572230805) (lf 4228341815) (lf 62129454243881) (lf 3260771))) (node (node (node (lf 11208351879) (lf 10603487262) (lf 11208351879) (lf 11208351879)) (lf 32438747488267) (lf 14027432077) (lf 132507057660081)) (node (node (lf 82209907429036952849072136) (lf 138550679928886) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11289650596080848748562) (lf 14564368533) (lf 139104597409980)) (node (node (lf 118759605059732) (lf 16913416316) (lf 118759605059732) (lf 118759605059732)) (lf 1515689) (lf 16980353243) (lf 3309875)) (node (lf 86441664369572614550765582) (lf 696393) (lf 1925227) (lf 3342701))) (node (node (node (lf 5033385995) (lf 11677319203) (lf 5033385995) (lf 5033385995)) (lf 4094042157) (lf 936862535504150670) (lf 139104933028083)) (node (node (lf 10403094675) (lf 15704342595) (lf 10403094675) (lf 10403094675)) (lf 3825639475) (lf 972895731106496662) (lf 8658034801)) (node (lf 50031738707987) (lf 103916399648939) (lf 6375989279) (lf 3178821)) (node (lf 1400995) (lf 118210990497927) (lf 129207851638955) (lf 3539321))) (node (node (node (lf 112710479126669) (lf 15704809578) (lf 112710479126669) (lf 112710479126669)) (lf 11142112670088899641358) (lf 14027399313) (lf 7986667575)) (node (node (lf 47832446984211) (lf 126458199326806) (lf 47832446984211) (lf 47832446984211)) (lf 34638441930791) (lf 16711885015) (lf 3178765)) (node (lf 120409073901723) (lf 68723570745373) (lf 958565) (lf 3342675)) (node (lf 56628540203047) (lf 14027399305) (lf 139104396091597) (lf 86871082516496)))) (node (node (node (node (lf 2617319431) (lf 100066027552796) (lf 2617319431) (lf 2617319431)) (lf 12416524455) (lf 1053962173263995018) (lf 62129722695729)) (node (node (lf 113810124972175) (lf 138550143057966) (lf 113810124972175) (lf 113810124972175)) (lf 11879702697) (lf 1744981) (lf 8255135803)) (node (node (lf 118209782210711) (lf 131956831289446) (lf 118209782210711) (lf 118209782210711)) (lf 66524279136309) (lf 120960977617050) (lf 3326245)) (node (lf 990878240020267148) (lf 4228309023) (lf 66528037642281) (lf 3424615))) (node (node (node (lf 13356032135) (lf 102265185058846) (lf 13356032135) (lf 13356032135)) (lf 102816082665643) (lf 1695823) (lf 134706483585203)) (node (node (lf 792713258540826760) (lf 119859250413626) (lf 792713258540826760) (lf 792713258540826760)) (lf 133602945179827) (lf 48934106587159) (lf 1056887)) (node (lf 32437673631771) (lf 1531963) (lf 139103053766813) (lf 3473719)) (node (lf 10671571094) (lf 1745101) (lf 67627146567723) (lf 3441009))) (node (node (node (lf 13624254603) (lf 12482723875) (lf 13624254603) (lf 13624254603)) (lf 12684992683) (lf 62127843434569) (lf 139104664576181)) (node (node (lf 14161207443) (lf 16912449603) (lf 14161207443) (lf 14161207443)) (lf 12416622771) (lf 118211594469526) (lf 3318163)) (node (lf 87421711769739) (lf 846779546229620890) (lf 1802448) (lf 3342661)) (node (lf 1384611) (lf 963883583378350214) (lf 62129722712109) (lf 3391869))) (node (node (node (lf 43431850270731) (lf 1982627) (lf 43431850270731) (lf 43431850270731)) (lf 11879702699) (lf 50033618231379) (lf 66528306077753)) (node (node (lf 47832446984199) (lf 136353804124246) (lf 47832446984199) (lf 47832446984199)) (lf 65424633258023) (lf 1777865) (lf 3326235)) (node (lf 8043492070650799079562) (lf 16980091067) (lf 65427854647335) (lf 3490135)) (node (lf 127005875314855) (lf 50033081294923) (lf 1080994218401956012) (lf 100065222246416)))) (node (node (node (node (lf 4764917767) (lf 119857237147676) (lf 4764917767) (lf 4764917767)) (lf 15637815465) (lf 7315628109) (lf 13577380161132188991568)) (node (node (lf 113810124955783) (lf 117659958689846) (lf 113810124955783) (lf 113810124955783)) (lf 16174686381) (lf 7852466261) (lf 114852675792889672658419772)) (node (node (lf 12416376981) (lf 131957099724906) (lf 12416376981) (lf 12416376981)) (lf 12416639145) (lf 68725718605909) (lf 3359023)) (node (lf 1302559) (lf 12617973936) (lf 136904835915945) (lf 3178857))) (node (node (node (lf 92918464454791) (lf 119857371365406) (lf 92918464454791) (lf 92918464454791)) (lf 129205167055019) (lf 12322848423588720623630) (lf 134156727763122)) (node (node (lf 936845489248239752) (lf 131953878499386) (lf 936845489248239752) (lf 936845489248239752)) (lf 133603213631667) (lf 103367511432038939215151174) (lf 1007711)) (node (lf 32437539397643) (lf 32439015923739) (lf 14832738461) (lf 3326265)) (node (lf 18144022470673) (lf 56630151028807) (lf 13355992207901063725098) (lf 3277173))) (node (node (node (lf 11476885643) (lf 13825761358) (lf 11476885643) (lf 11476885643)) (lf 15906250925) (lf 12396716465226405969936) (lf 1117027414004367540)) (node (node (lf 7748434236364146507923) (lf 126457662455886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685090997) (lf 14564384981) (lf 3449251)) (node (lf 120407060603027) (lf 102816283967642) (lf 13060772240729089523746) (lf 3440975)) (node (lf 1482921) (lf 5436416071) (lf 68727060930605) (lf 3359103))) (node (node (node (lf 43432789811215) (lf 100067235512366) (lf 43432789811215) (lf 43432789811215)) (lf 11745452199) (lf 120410953392339) (lf 113643749955258445145505848)) (node (node (lf 14429642899) (lf 128657491050586) (lf 14429642899) (lf 14429642899)) (lf 93696104730989123407855638) (lf 51133398212635) (lf 3473695)) (node (lf 8043618172539877081226) (lf 139100906021037) (lf 13208400238163494748198) (lf 3473755)) (node (lf 6715398561535624495238) (lf 58829174300683) (lf 1974503) (lf 117657408552976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ea2f2c56d0bc9 0xee2499c1c50396 0x19942bc493587d6 0x24e603e826c926f) (w 0x1c8a49dc7e10f29 0x24fe3cb893d8f92 0xee23e3c7c90f8d 0x1f8438f44ed89da)) (q (w 0x163433286789283 0x23f40a688ba9287 0x1b9c3ef86c8928b 0x25263f087de928f) (w 0x15e44a5c93b0f89 0x2536332858d1286 0x1e624a7c7e10e81 0x25243e249518dc2))) (q (q (w 0x144a4a9c6c91293 0x108c49a4955881a 0x25663f087b292af 0x1b24312895b8fbe) (w 0x257e372870292bb 0x9aa379c7890de5 0x25043d9496183de 0x25963f486c892c7)) (q (w 0x1c0c36486e50fd5 0x1c943dd86fe8e07 0x25a608081ba92cf 0x22da4b5c10909a9) (w 0x23ba4b6c6930d2a 0x23da4b7c6650cce 0x25be4b7891b0cd6 0x221a4b8c14d0359)))) (q (q (q (w 0x22b24b9c8950cce 0x227a4bac6670cde 0x25d64ba88f70cd2 0x25de33286691149) (w 0x25dc456866d1235 0x25e6118826c92ef 0x424bdc833106e 0x1caa4bec1d10586)) (q (w 0xabc386872b8fa2 0x45c0de497f83aa 0x260e17186629303 0x1b2c32483650d3d) (w 0xa342cb8620930b 0xf8c1f584d4930f 0x262e4ac87949313 0xb124c6c9670359))) (q (q (w 0x964357498f85ae 0x128c4ab499184ae 0x146428b85550aae 0x1e143e187509327) (w 0x1a2a294c5290762 0x193c31f478589de 0x265e19481e2932b 0x15624ccc4f90265)) (q (w 0xa6c1d2499b89ee 0x267e2328558933b 0x6da4d0c1050375 0x20cc44389a3820a) (w 0x40c082889e934b 0xcbc09949a7836e 0x26ae05081b89353 0x26a24d6c8630021))))) (q (q (q (q (w 0x26a61dc81e309ee 0x26be43f80a11139 0x21544d8c0990021 0x26c444b49b390fe) (w 0x218c4d449b190fa 0x26d63dd87609353 0x15624dbc2a30749 0x1e243b149b988da)) (q (w 0x1cd24ddc7270ec7 0x26fe18089bd8dbe 0x20da4e0c545107d 0x1f843bd49c3871e) (w 0x22dc34788c4938b 0x27263718746938f 0x1bec4e5c7d90e85 0x27264e48780939b))) (q (q (w 0x1f524e7c8670021 0x151447c49d1938a 0x21f400849d3920e 0x275e42c801093ab) (w 0xe841d2825b0719 0xec436d875693b3 0x118c1dc49db8e2e 0x277e29e853913bb)) (q (w 0x27724f0c5550ab2 0x1f9436449e38a5a 0x14f4230855693cb 0x278427b84f30772) (w 0x14f429c83b893cf 0x27ae12f83a293d3 0x265a4f6c3890d66 0x138c2764997865e)))) (q (q (q (w 0x13b624384cc89c7 0x23aa4f7c9e711b5 0x23624f8c5470a96 0x14bc4c949f393ce) (w 0x27de370872493eb 0x27e6373871f04dd 0x5e24fdc3150601 0xee20bcc17b0016)) (q (w 0x153446c417b88c2 0x152c41e49fd9076 0x424fec9fd0a9e 0x23ac4ffc16902da) (w 0x28062a3854b10c6 0x1ce2398c7e10e61 0x255c28947398dc6 0x281629785571407))) (q (q (w 0x1bf4503c7c90ee5 0x1dc2505c4c31413 0x199c4984a0d8fc2 0x26f437e4a0f91f2) (w 0x284e21686ac9423 0x1ef250ac3b90cbe 0xc0a50bc6250dca 0x227239cc7010e72)) (q (w 0x20f250cc8e70cd2 0x4250dc8350cde 0x1eec3f34a1d90aa 0x1c963648725143f) (w 0x40c0954a2184de 0x1b943944a238642 0x289e503875e944b 0xe8a514c4410986)))))) (q (q (q (q (q (w 0x28b61c48a2b852a 0x1f5a517c5350771 0x1b8c3804a318fb2 0xdc414b81e29467) (w 0x226442a887f146b 0x28d44434a3784b6 0x28d612d88b510c6 0x5ac51cc09b0371)) (q (w 0x22744f388ae9477 0xddc43e8996947b 0xa540f14a3f86e6 0x290e43e88971483) (w 0x265a522c52f13dd 0x215644c885506e6 0x2202523c16b0021 0x22644cb8395052a))) (q (q (w 0x282c0d44a4990b2 0x9bc37187268353 0xa5c44b46e38e02 0x218c0f147019486) (w 0x292e3a783b09487 0x265c0e781d106b1 0x21f643e81e2949b 0x23140f183890745)) (q (w 0xca419788591492 0x22bc1ca870090b3 0x25f40b58832949f 0x25f2528c87f072e) (w 0xe641ca883502d6 0x199c4614a5194a2 0x13e44ba4a53916a 0x212a52bc4e914ab)))) (q (q (q (w 0x1c5a52cc8350cd2 0x6e236dc1d50db6 0x3ec0db47178132 0x1a2252ec16714b7) (w 0x218c5234a5f8c9e 0x290614b8a40948f 0xdcc1cf825506b1 0x298e1bb835a94c3)) (q (w 0x2212532c3770741 0xc4a533c09b0132 0x273a534c1cd03a2 0x29ae0b7816b02ce) (w 0x5ac536c0990379 0x5ac0b3801094df 0x29ce05081bc94e3 0x18f253ac9cb0e65))) (q (q (w 0x1f843ad4a778c9e 0x29ee3ec877c94f3 0x15f253ec6cb1099 0xccc4cc4a7f8f2e) (w 0x2a0623689e89333 0x1bfa541c64f0d09 0x2a1e2208a85936a 0x23ba53fc6df14fd)) (q (w 0x1dd2544c8f30b36 0x24f439a4a8b92a2 0xb9c10f81e2927b 0x2a3612d86890d16) (w 0xe8a547c4250aad 0x2a4e1c48a91853e 0x2a560e681d10619 0xe841d284f9151a))))) (q (q (q (q (w 0x64c0734a8d8642 0xc3254bc2e50966 0x290413d8a9985b2 0x1a5c47f4a9b952a) (w 0x2a5a4b6c96d117a 0x4c42aa8a9d819a 0x5e40324a9f8266 0x2202550c4250a5a)) (q (w 0x20da551c8330726 0x2a8e55183990722 0x2a540fd8a991481 0x33c0c680e69483) (w 0x6dc25782e5152b 0xe840818a23153e 0x153c4194a238642 0x270441e4a99910a))) (q (q (w 0x15342a488ea9383 0x103c28949c19382 0x2a7e2c6857c881f 0x1892552c843108e) (w 0x16345528aa79316 0x42552c843108e 0x29a40084aa990a2 0x12cc0c780e694d3)) (q (w 0x217c0084aab819e 0xb6e16d80e6955b 0x2a9642586651549 0xe641378967035d) (w 0x2ac60e68202955f 0x22ec42181371045 0x1fa63c487e89567 0xd6255ac703035d)))) (q (q (q (w 0x1ee255bc3710566 0x10b42fd47b98dc2 0x1e863f087a09573 0x2aee1b582310695) (w 0x23f255ec05b0371 0xee255fc8a103de 0xaa41ac4ac188fe 0x2b1616f838c9587)) (q (w 0xd6a563c7c50cfd 0x9c2564c2d705be 0x1f44368493d927a 0x754001870d1597) (w 0x2b3e1188270959b 0xdc4257c4af01cd 0x2b461d0812b0262 0xa569c3f30089))) (q (q (w 0x1c8256ac6d30da2 0x80256bc7430fb2 0xe341cf4201839a 0x8c444a4ad98546) (w 0x5bc28b4adb9186 0x2b7e0f7827095bb 0x6f2372c6e50e91 0x7bc2bf41bd81d2)) (q (w 0x15960e985648e93 0x6ea570c94f0fa9 0x1b8439b4ae3813e 0x2b964b1826e8e6f) (w 0x1d6a573c58d0cfd 0x29d417e475b92b2 0x2af602f8abc92b3 0x144c517c533145d))))))) (q (q (q (q (q (q (w 0x2bae3638ade95d3 0x197a576c0d7036d 0xa6c4234aef895a 0x2bce287835c95e3) (w 0x1e9257aca75068d 0x2be63a28af78f76 0x16fa39bc7370f31 0x2be41a54afb8462)) (q (w 0x1f643d14af98b7e 0x2bf618f839e8f47 0x42317c62f0bed 0x1aca57fc10101f6) (w 0x1b941a34b018ba6 0x258e4b1826c9607 0xaa436f873505f9 0x2c1e25886b2960b))) (q (q (w 0x278a3b5c7d10ed5 0x2c262ac89e38a56 0x11942a94b0b8aaa 0x27c0508aa8961b) (w 0x2c46206851a961f 0x1ac2589c09f12d1 0xa143114b1586ee 0x1b0c35c8ae6962f)) (q (w 0x2c6e2ea86a29633 0x135258ec6630c79 0x146a58fc4e50796 0x17543114b21890e) (w 0x2c963e487969647 0x135a593c52d0771 0xee2594c033006e 0xf4c26b4b2b8956)))) (q (q (q (w 0x2cbe27a83b8965b 0x113c23084e309a9 0x2cce25283b89663 0x1a1434582e30cc1) (w 0x9ac2ba85bc966b 0x1ecc39087a50c42 0x1d1437386dd0dc2 0x17541a587410e86)) (q (w 0x1b1c35f86b906d6 0x14ac59346e18462 0x111622284cc966f 0x1cde2be87370601) (w 0x16a259cc6450d09 0x2cee34286890446 0x19ea59ec21f0d15 0x2bdc2df4b3f8c8a))) (q (q (w 0x14b44ee844e9683 0x277628d85130366 0x27720bdc46302f5 0x156429683b907ca) (w 0x188a4eec17b0aae 0x14ac2894b4392c6 0xa9a4eec9dd168b 0x14bc1c683a30c02)) (q (w 0x75c0ec81db0a26 0x25c0ad816f13fe 0x6ec0db809f0142 0x25c22749dd93ba) (w 0x98c4f549ff88ce 0x285c39449eb9572 0x273c2a289ac8e53 0xc3c10b8ab0942f))))) (q (q (q (q (w 0x11242664ab98626 0xb7c1d144498ab2 0x7841538b47874a 0x1f543514b4983be) (w 0x2b2c3a74b4b8dce 0xe823a7c3b10006 0x263c1628acb85b2 0x18343048562969b)) (q (w 0xaac1568acc969f 0x8342eb81ed16a3 0x1894311830105fe 0x1b9c36f87b30e6a) (w 0x8c4136871f0e46 0x1cd636386c30d72 0x16340f78aa70af5 0x2d4e1738662954f))) (q (q (w 0xe1c0ca4b558d52 0x2d3c31e4b5780d6 0x150a5accb4905b2 0x2a9a5adc37706ea) (w 0x1552553c6c30d72 0xee42688b5d894a 0x75c0084b5f89c6 0x2d86274855483af)) (q (w 0x2d7e4c48b5f0856 0x2d7c5b1c4e90ab1 0xee25b2c10516bf 0x2da65a48b6788da) (w 0xc4a5b5c0910371 0x13a426a4b6d857e 0x1564215855496df 0x236c2a288d896e3)))) (q (q (q (w 0x27c50b49f193e2 0x113a50bc9f10136 0x2dce231855907ca 0xee425685f70d59) (w 0x27844f6846116eb 0xa3c37089d313d2 0xf6c4ff844f0ffe 0x55c45a881d16e6)) (q (w 0x4d40088a7100c2 0x23c44318a170372 0x23bc30788870c0e 0x27c430088f30c16) (w 0x111c54746e196ca 0x1b824e9c607082e 0x2d9450b81bb0202 0x12c431d89028dc3))) (q (q (w 0x15642aa817b094a 0x1b842a288670ac6 0x2d944f886070c16 0x27fe279817a90cf) (w 0x219e4338b6513e2 0x1845b983db089d 0x274c2274a71939e 0x219c5388005006a)) (q (w 0x6e40dd86e10a8a 0x2d944f8860b142e 0x36432189028dc3 0x181c007856301b6) (w 0x2d944f886e10c16 0x1b82433c6e114b6 0x190c47a4a1794b6 0x151450b80db01b2)))))) (q (q (q (q (q (w 0x181c007856310ce 0x2d944f886e10c16 0x219e06981ba8dc3 0x5a452d4a178372) (w 0x1552547c6e114e3 0xed45b9c55712ae 0x2ab42a589ac96ef 0x2ddc28881b7005a)) (q (w 0x2d9454786e100ba 0x2de615f835e96ef 0x156c3028aa711bd 0x2d3439a863d11c2) (w 0x2374463885d1166 0xd725bdc89d10be 0x265c5bd8b7d86e6 0x4cc4738663062a))) (q (q (w 0x238c14789991446 0x2da41f7846d01ce 0x1ff427b855908a2 0x264048805b14ce) (w 0x152c556885f008e 0xb407483b300e6 0x264c2978531036e 0x1b845bb851b0926)) (q (w 0x2dee5b28a8f076a 0x156c3028aa711dd 0x2d3439a863d11e2 0xa3c18a8b7d116a) (w 0x23cc09988f70cc6 0x11b407389991352 0x15642288b6907de 0x2a3c08184f7134e)))) (q (q (q (w 0x6dc07483b50766 0x1b844c9852f0a62 0x2184464886311da 0x1cd65b287ff110e) (w 0xe824d4c9db03a9 0x1cd24edc3a504b6 0x11c04c809100b6 0xb42498b7b135a)) (q (w 0x2a3c37081b70a36 0x2ddc1da8b6500e6 0xa3c22d8b428e6b 0x23c447985d50462) (w 0x1b1c35c86050bfe 0xaa4189889e954f 0x1d04137834903de 0x18943d986e70e3e))) (q (q (w 0x1ae4147845b0b1a 0x18c238fc6c70d7e 0x1a8c13685d3050a 0x1b9c36e87d50e42) (w 0xfc41a587410e86 0x155c2ac82310a3a 0x17f423688f10dcf 0x1d0636386bf0d72)) (q (w 0x227c3ea81ef13f1 0x1a2c32283230d42 0x15541f6851d0d0a 0x1c7c47b84f50ab2) (w 0x23bc3a088f3051e 0xdac44387ff154e 0x22d404e802f0126 0x23644d6881d11f2))))) (q (q (q (q (w 0x2d9436386bf0d72 0x5b409a8073151e 0x1cd40ad816f0366 0x163c2bd47418dc2) (w 0x1c343c881d50abe 0x1b4436a86d30dae 0x7bc15582ad0006 0xc4c302889d11be)) (q (w 0x8bc11482a911c2 0x1e5c1a583490462 0x1c8c36e86df0e86 0x1b1c36186bf0e42) (w 0x1b0e46e88c710ba 0x237c0f78a231139 0x9bc11888e10c0a 0x1b1c14786c304da))) (q (q (w 0x22cc0d9813500e6 0x94017801302de 0x24c3fe809d110a 0x1b840b68a8f155a) (w 0x1b9c47046c38a96 0x1b0c47185fd08da 0x22cc04e836b110a 0x152c556881b11d2)) (q (w 0x1b1c35f86b90e82 0x5b409a8073151e 0x1b8439a815b02de 0x155c1f585548d73) (w 0x1ae4369c52f0da3 0xd8435946b98dc2 0x11cc361842d0daf 0x24c2ab86b911c6)))) (q (q (q (w 0x5b4547854b155a 0x1b76370852f1326 0xee436fc4ad0d59 0x4aa373c4690c4e) (w 0x11cc1db80e7132e 0x27404980251692 0x1b9c36e8863135a 0x264c0b681b302b6)) (q (w 0x14bc4f685570aaa 0x1ae45b28a8f0dc2 0x276c10f82a68dbb 0x2662373c3a50d0e) (w 0x1c7c1db88f701ce 0x155c4798b4908e6 0x20741b58993026a 0x221c3ff8aa711de))) (q (q (w 0x1c7e46c88f9116a 0xee420a84a30a25 0x1c7a39ac4690bfa 0x2740178093004a) (w 0x1b740398a8f135a 0x1cd40ad816f0366 0x155c2aa899302da 0x1c7e3708b650d72)) (q (w 0x22cc471836b0d85 0x1c7c2a5881b11d2 0x5b40b7815b0e6a 0x1b842ab85551326) (w 0x1ae459b86dd0d72 0x13d458e46b98dc2 0x441dc81d103a6 0x128c249852f0a5a)))))))) (q (q (q (q (q (q (q (w 0x2d244ee85570ab2 0x1134225809b013e 0x1ae43078601012e 0x112e54786e116ca) (w 0x1136288850f13b9 0x111c4ee84a302f5 0x6e422685570aaa 0x221a223c6e10896)) (q (w 0x217a226c8850a96 0x6ec57f81011402 0x1b8422581b902da 0x1562223cb65088e) (w 0x50c40e444b87da 0x151444446b991d6 0xf941eb46c3910e 0x1b8604d81ba8dbb))) (q (q (w 0xb7c11d821703c5 0xd6c1af830f0626 0x121c268471f857e 0x14d420385188e6b) (w 0x1d0e271896a8e83 0x145c42fc4b10c75 0xbc55448638906 0x6dc0dd80d900b2)) (q (w 0x265e29786b092d7 0x169e2d384eb0d09 0x277634282230d11 0x280626b83e509a1) (w 0x21fc547c07d0fed 0x6ac50484c0954f 0x145a35fc6bf0d7a 0x5d257fc51b084a)))) (q (q (q (w 0x190a0bac0d906a2 0xad41874b43857e 0x2da63ec86fa96cb 0x19f25bbc46b0aad) (w 0x1f8a4a4c6c91292 0x1b242828b7b94f6 0xfdc1fe874e96ff 0x2e0e27384d09703)) (q (w 0x145c28980610829 0xbfc50881ae970b 0xb7431b865e970f 0x17e621885f89713) (w 0x1dea5c5c16f06b5 0xd7a3bdc5051696 0x5bc28d8b4b8b9e 0x1a342ea85ba971b))) (q (q (w 0x5341c981aa971f 0x2da65b4877c9723 0x2e4e0a685091722 0x2e5623c84770e9d) (w 0x2e5e27b84f30771 0x2d9a597c4f1165d 0x4e42844b6788d2 0x1dfa5ccc69307f6)) (q (w 0x14143d2c7a50f76 0xd625cdc3fb0b82 0x6aa5cec2dd05ce 0x135a5cfc393026e) (w 0x8840224ba187a2 0x2e9615f863c9747 0x22225d3c15b0371 0x2ea63478893090e))))) (q (q (q (q (w 0xbfa5d5c21d0749 0x282c0d54a119422 0x2eb61cb80f51417 0x2ac25d7c2a10749) (w 0xe2c1d04bb1842a 0x2ed618f83a49767 0x1fa43bb4bb78546 0x1b223f4c4c30d92)) (q (w 0xf642694bb98fc6 0x7d419283109777 0xc961ba83a083eb 0x1f5e3eb87d90fc5) (w 0x2efe34e8bbd8d92 0x1a7a3abc7570761 0xe5c43f4bc18faa 0x1b2450f87989787))) (q (q (w 0x287e448858d126e 0x163449b894b0cfd 0x15e24a5c88d1122 0x1e243bb498b9316) (w 0x1b243eb86a28eef 0x3d41cb87e88faf 0x2f1607484c28fd3 0x2f1e25684b10aa9)) (q (w 0x2f265e385c30c75 0x15625e5c4ad0aa9 0x1b943f54bcd88a2 0x2f46364834d179f) (w 0xe3c5e9c3771101 0x2f5e43f86c917ab 0x1cea5ecc1b71065 0xbfc3f5873b8e9a)))) (q (q (q (w 0xdac40a4bdb8d92 0x2f4e34b8bd297bb 0x1f5a5efc9e90aa9 0x13642aa4be186d6) (w 0x133401a84d097c7 0x2f9e1b5834897cb 0xe925f4c3150749 0xa8c1d14beb8446)) (q (w 0x2fbe18a83a097db 0x15625f8c315073d 0xd644404bf389e6 0x155a5fac36106d6) (w 0xf642664bf788a2 0x139c59d4bf997ca 0x2ff6273855297f7 0x155a5ffc4d90aa5))) (q (q (w 0x300e2188c01885a 0x250a5e4cbc90772 0xcc558495392a6 0x2cea602c30d061e) (w 0xafc43f4c0789f2 0x6aa604caa3072e 0x5bc4194c0b81ea 0x256c3644c0d9102)) (q (w 0x303e274855292b7 0xee45aec4a316b9 0x21fa5e4cbc91806 0x214455183970e3e) (w 0xddc551471f9066 0x30462c689369807 0xec2609c31f0619 0xb9c1ad47518ea2)))))) (q (q (q (q (q (w 0x305e2cd8684982b 0x303260cc64f0d59 0xd32606c38f072e 0x27a460c4c1b829a) (w 0x2e260ec6cd112e 0x4d42844c1f807a 0x3a407b8b81036e 0x130c419847908ee)) (q (w 0x213c44187e9097e 0x1f8c3ec877d1116 0x30863f287c90ee6 0x3084611c4d90ab1) (w 0x1a3c44683c30cd6 0x3086448845708a2 0x149421a806f1029 0x116c3fa8c210a3a))) (q (q (w 0x6ea037c89108a2 0x130c419843581d2 0x13645b84c258fd2 0x11040398c25184f) (w 0x1f943e487730786 0x1b243f387bb0ec2 0x1d86347888d0cd6 0x3084037851d16e5)) (q (w 0x19ac1dc86c90ec2 0x1562037c68f111a 0x15523b0c42b09f2 0x1d863b0877389f2) (w 0x14b42894c218772 0x30a64448c25880e 0x20ca10cc2190b51 0x2f8c25f4c2b80fe)))) (q (q (q (w 0x30be0a68508985b 0x18ea3aac7550761 0x30ce3228c318ab6 0x1f143cb8943126e) (w 0x1f7c3f287e10f92 0x198a3f2c58d0d9e 0x30d631d864305ba 0x30de30384e917f1)) (q (w 0x173431f8ab70cc5 0x2a8c1cb887f057e 0x21fa61ccc351066 0xbc431f896b0622) (w 0x130c18a864501d2 0x1b3c26c894b129a 0x1eec3ba88870cca 0x22542c689370f32))) (q (q (w 0x30e45b8888d1122 0x1e643dd87e70d92 0x181c44283c3126e 0x1b3c1dc85450d1e) (w 0x224444a858d0cca 0x1a6461a855b111a 0x30a461b88871842 0x101c57442f18772)) (q (w 0x11e400e80f89297 0x12fc261857d0dea 0x67c3b887950fa6 0x300c17487e10f1a) (w 0x1b245eb87c50abe 0x220c3f28679129a 0x1b3c2d7888b109e 0x221c44a858d0cca))))) (q (q (q (q (w 0xf0c3228bd317c6 0x27a444286ad0d66 0x30dc44386c30c0e 0xbc444b894b1112) (w 0x30841dc888d1792 0x1e0200ec5fd1122 0x5cc28d40f98f12 0x1bd65e786c885e3)) (q (w 0xedc59783330d11 0x3d417f478d8ca2 0x1f963c6801c8f2b 0x287a4a5c9531121) (w 0x252a4a9c88d0cca 0x724a5c88d0cca 0x25ac1884a1f978e 0x2f3e279801c92d7))) (q (q (w 0x22025e9cc091065 0x294443f8bd7871e 0x6ec0dc81010206 0x1144220807317a6) (w 0x199434786c90ab2 0x1d7c3cc87bb0fce 0x163449b87970f92 0x223444383c31122)) (q (w 0x14e43564797912a 0x18fc3cb88970f93 0x22142fe863b0ab6 0x2d1444447978c0e) (w 0x181c2e58bf90f2e 0x18ec3f2801d1792 0x1ab23cbcbcf143e 0x137c5fc49378a66)))) (q (q (q (w 0x1e5c303844d143f 0x1bd41a44797803a 0x223460888908deb 0x2d165e1883294a3) (w 0x225c5e1c6550f91 0xd841cf4bcf8d96 0x22545e787969813 0x765e4801d0fca)) (q (w 0x1e5e3648b7b0a0d 0x21fa3f2c4f30aa9 0xbbc2bd4b7b97aa 0xbbe3cd87cd0cfe) (w 0x1f3621284230aad 0x10f25eac9e90d59 0x1f341dc4c218786 0xd3c12b82428f9b))) (q (q (w 0x76302801c9853 0x7261bc3d10999 0x6dc38f4c3996ba 0x35c06d89530e3f) (w 0x223444384910786 0x221444485470bfa 0xbbc43f4c3b8c0e 0x1e0401787890626)) (q (w 0x4d40bb85070376 0x214400888890cca 0x17f4448858d0e3e 0x181c44288890a8e) (w 0x4d409c8bd885df 0x1f8c3ec877d0a0e 0x136426482ef0d92 0x223433284750ab2))))))) (q (q (q (q (q (q (w 0x14fc40a842b0a3a 0x122c30388850a8e 0x14b4444868f1876 0x225c3668c390772) (w 0x22445e4863317aa 0x742ad86390bfa 0x191c09e8b8085df 0x1df435085050a0e)) (q (w 0x1f8c3f087d90faa 0x1b241df83c70fbe 0x222c427888312a6 0x223433288910d9a) (w 0xc3a3bec68f0a8e 0xdc443f81e3063e 0x2a8c1cb835906e6 0x6ea3c0c8511066))) (q (q (w 0x1e043ecc1b700b2 0xbbc3be85590992 0x20543478bf51876 0x10ac296853f1112) (w 0x181c44284750a3a 0x1b342e686390ab6 0x743198bd5112e 0xee42fe88911792)) (q (w 0x30ec5b082ef9872 0x1b3461c88890d1e 0x2f243198bd5112e 0x742ad85fd1122) (w 0x1eec3ba8c2c8efb 0x11341e18a510f32 0xbbc3be8487110e 0x221444684750cca)))) (q (q (q (w 0x17f400e855b0c0e 0xbbc603889485df 0xbbe2fe801d0c66 0x1f323bec42516e5) (w 0xbbc5e485d11872 0x1e6621585588f03 0xc3c18982170405 0x2f2438f806e8407)) (q (w 0x181c44285470bfa 0x374101887f1872 0x124400380d701b6 0x222400e88511872) (w 0xddc121406f910e 0x129c12b84910016 0x225c4f48bd50d66 0x2f24428878100de))) (q (q (w 0x4d41af406f803a 0x2f243be85d08407 0x1bc24083b905de 0xd540be471f803a) (w 0x1e5a3bec7d9036e 0x1df44198bd30272 0x225433287990992 0x223423a863717f6)) (q (w 0x14fc40a851d0916 0xee429e88970d1e 0xee23bec8890902 0x7403784810f32) (w 0x2d544c183a08f03 0x1df431e878109ce 0x151c17785fd0a7a 0xee430388851112))))) (q (q (q (q (w 0x1c7c00e806f0902 0x1df603f81ac8e3f 0x1be037871f16c1 0x90c38fc2550745) (w 0x17c42883551852 0x1e6629685548f03 0x1eee03f8a870359 0x250c3e6c4f91129)) (q (w 0x12fc3b887e10f8a 0x18f4322879909b2 0x14b42e885190f02 0xee433583c3080e) (w 0x121c2418887089a 0x7423a8bc900de 0x22443038885111a 0x225200ec2ef0bfa))) (q (q (w 0x74037cc1d0d9e 0x765e485fd1122 0xb6a177c3230d11 0x74c2b142db81a2) (w 0xb2e0e882ca8ac7 0x159a0ffc1cd03fd 0x744164456783a6 0x90e0e782428593)) (q (w 0x912123c1cf048d 0x7341024245839e 0xb1e0e882c6840b 0x263a162c1d10589) (w 0x26c587477183a2 0x1e660e98b4e8f03 0x30323efc4b116a9 0x1b3c4a147e1872a)))) (q (q (q (w 0x19362b7864c8fc7 0x100a428c6911309 0x71c11a44038752 0x16662b58598846b) (w 0xac2325c56f0c95 0x72415742b18392 0x179e2b685e6855f 0x11f22f1c56d0bc5)) (q (w 0xeac23d447d8756 0x7ce0e281f288f7 0x157a2aec1cb0ab9 0xc8442a455f8396) (w 0x250e2a48b9090ab 0x261a0fac10703e9 0x1b3c4a649858d9e 0x261e51f8a4c929b))) (q (q (w 0x2d324c7c3211491 0xe5c6054a4983a2 0x25fe0e4897e94a3 0x2aea520c39b1481) (w 0x1a5c5c94a878d22 0x25ee551897a9577 0x2a8242cc32110b1 0xe5c5c34aa18a7e)) (q (w 0x2d361d48b80961f 0x2e523bdc68f0ef5 0x19bc3f44b4f8756 0x1eee2a787ba8fd3) (w 0x2d62552caa51085 0x1b5400141db83b6 0xe36c80028dab 0x752011c6e90045)))))) (q (q (q (q (q (w 0x1c3c0ea46d98e1a 0x1c3638881d48dd3 0x752387c71303a9 0x1d4c1d841d58e2a) (w 0x1c463f586c88763 0x1be2364c7e70d91 0x1d3401146f98f12 0x1c4e3e8878a8047)) (q (w 0x1ba238ac7d10e35 0x1f0c37646e98fa6 0x1c363e1870c8ddb 0x1e3a38dc7c30ea1) (w 0x1ec43ac474d8f62 0x1c3e3d8870e8ea3 0x1c221d8c7b10761 0x1e1c3b647098f0e))) (q (q (w 0x1b563c386d48ea7 0x1bda3aac7870ea9 0x1d2c38546f78e96 0x1cfe3a5873e8e17) (w 0x42001c74b0005 0x74c00841cd839a 0x73e0e7801083a7 0x420e8c1d10021)) (q (w 0x216c00841d983b2 0x1d6641880108e97 0x423b6c86b0021 0x21cc008478790ee) (w 0x1e2e40980108f13 0x423c7c8790021 0x1fcc00847b190de 0x2600481e28023)))) (q (q (q (w 0x78a006c00d03c5 0xeb42ae400f801e 0x15761d6855e83c7 0x15720f1c56903c5) (w 0x129c5c4455d8ad2 0x18be216862e8abf 0x29423e1c3771499 0xe6c54d47d18a9a)) (q (w 0x1f9e1c88a868fa7 0x2a823f5c5491575 0x15343f447f38866 0x76e17381da8fd3) (w 0x204e26e84db0ea9 0x72418c7910ab9 0xfec610401d8c0a 0x158c5e3863a90b7))) (q (q (w 0x189c448486b803a 0x1a12437cbcf0d9e 0x2d7443546298c52 0x29ec3ae486b8772) (w 0x21de0a18be690e7 0x18ea43cc3050ee1 0x18f2526c01d0ac6 0x13a45b84a5181ba)) (q (w 0x158c5288491150f 0x744358a4d076e 0x3400481d0949b 0x18ec52884909537) (w 0x1e044e98b3094a3 0x152444288330dc2 0x21aa370c8890a8e 0x274e27c878196e2))))) (q (q (q (q (w 0x2a8623484610c21 0x151c4424abb8aae 0x252e23484611296 0x158c61a853d1575) (w 0x274c00e886b076e 0xc340898bb093a7 0xe3c43f83a5061e 0x1a82598c8811546)) (q (w 0x2d5628e853f17ba 0x7845acc05f0489 0x1f7c331835b06b2 0x35c55c4b8193d2) (w 0x17c0bb4ab9800e 0x260c5984b8786b6 0x2e262ab89e91702 0xd7c1ad82570489))) (q (q (w 0x2e4e00580db1723 0x139c34184911662 0x7455087811712 0x274c31b886b076e) (w 0x256c3114aa1949a 0xedc00e8b809663 0x252c4e985570c6e 0x1e0426c8aa1112a)) (q (w 0x223c3498a4d0c8a 0x2e264358889003a 0x122c26384c90dc1 0x2d543ea89470d86) (w 0x222434989e9112e 0x22042ab801d111e 0x2254332894b1712 0x2224349886b111a)))) (q (q (q (w 0x274c322801d111e 0x1e0426c8aa1149a 0x155a263c78109f2 0x225c448853d08d2) (w 0x1b8644a86cb0d9e 0xa8c54d478190d6 0x1a04341863113b6 0x155c234843116e2)) (q (w 0x742b186430586 0x252e43584690ca6 0x14fc5b8868313b1 0x2244234894b0aae) (w 0x194c32788970d9a 0x1cba3c0c86b0f02 0xa8c007472f8daa 0x18c424889db1297))) (q (q (w 0x2dc434084e70d06 0x155c23483b70862 0x225c366889108d2 0x1e0437086530c9e) (w 0x131e4358a4d098e 0x21ac296801d1575 0x1bc44844c7898e 0x1a062ab842d08d2)) (q (w 0x1b8643f87e11325 0x190a3c0c4a510bd 0x12423f0c63d094e 0x2f4c55186431726) (w 0x225c365889490bf 0x6b2435c6550ca2 0x293622189d3950a 0x1cc542c1350371))))))))) (q (q (q (q (q (q (q (q (w 0x3e421f85091543 0xfec5c787a70ec6 0x17fc22888851122 0x1a4c5e985590c16) (w 0x1cc54288329577 0x3e421f8b990a12 0x1a4c3648965136a 0x16043424b5587f6)) (q (w 0x2e5625a89731713 0x2d545d8c60b1109 0x1564447851d08a2 0x13325cac889172a) (w 0x2aec5ca88870b0a 0x225c444851d111e 0x221255dc55b0c7e 0x2aec2a386c3186e))) (q (q (w 0x12c43c08889102a 0x14ac29c853b094a 0xd4452446c38956 0xe941d180d9060a) (w 0x1cc14281b90376 0x1d8c3da843f0c46 0x17545c787a70f46 0xee436187e49577)) (q (w 0x1b22361c01d098e 0x223c4488b8f15ee 0x1ac413185f68fcb 0x14223e4c7c9172b) (w 0x50c3518bc793a2 0x305a5e4c36b0a4a 0xef43a74bcf8ca2 0x7f40e6474f878a)))) (q (q (q (w 0x6dc189805902aa 0x14c0cb4bd98376 0xe8a029c1570372 0x1e945c74bdd870e) (w 0x2ee25f3c55b1732 0x14945cc4c0794f6 0x303623a8c309817 0x13ec4198be710bd)) (q (w 0x1b0a42fc88f07f6 0xafc5fa4be796e2 0x19bc351822710fe 0x2ee43ea88810b7e) (w 0x29ec4e28bc915ee 0x1a4c2928b990efe 0x35c2484c1787f6 0x18f42ad8b8e983b))) (q (q (w 0x139c3bf8b8115ee 0x20cc5e9885f1732 0x147400e888f07f6 0x2e3c619869c90bf) (w 0x2e062ea87a31462 0x110c22b83c5169d 0x1cc5c0875d087e 0x11d409a81410372)) (q (w 0x213c44585050a12 0x12425c0c3fb0d26 0x19145fa863b01ba 0x1a8c34e855b044e) (w 0x2bdc3ea8b8f0b7e 0x2e045fac77f138a 0x13ec20c83b7110e 0x14741fd85d50d26))))) (q (q (q (q (w 0x217c274853f102a 0x14fc40a8bc91102 0x2f9c34986c3076e 0x22141fd88910baa) (w 0x7444784c70c16 0x89c1ba835890bf 0x1e8c60585bf102a 0x1fc21f875d14f6)) (q (w 0x2a8c5bb87f508b6 0x1754349883317a6 0x198c31f4bd387f6 0x30d42ad8abb1692) (w 0x155c248845108d6 0xedc00e888f14ba 0x221444886990d86 0x224255dc4c70c16))) (q (q (w 0x2fd4292888f1702 0x13ec20c83b7110e 0x1494361885f17a6 0x131c305888507f6) (w 0x223c34988910baa 0x2e065f384e9003a 0xc84081896b17b1 0x2aec440838f10fe)) (q (w 0x7f4188496b898e 0x13e4274896a9577 0x217c5e98b81102a 0x223c305888507f6) (w 0x2f9c27d86c3098e 0x1b5242fc01d1122 0x124404580850182 0x2fdc61a8791087e)))) (q (q (q (w 0x1d8c2ad81e30a7e 0x305c4b287e5102a 0x213c441888712e6 0x1a6434984fb076e) (w 0x223c1fd88910baa 0x78c001879292d7 0x2f4e29f8b769703 0x25ae27c84e912d5)) (q (w 0xdcc5ecc05b0489 0x2fd60dc835b06be 0x29742ad84911869 0x1b0c1db89730fca) (w 0x74447869309f6 0x13e460bc85f0d32 0x17545e4888117ce 0x7444786931122))) (q (q (w 0x20cc44783fb09d2 0x1b0c5f3885f12d6 0x308600e84c70ae2 0x1e4c11682110db5) (w 0x16fc42886230c3e 0x1e8c51887b303c6 0x2ee44a387e51102 0x222c44a8973182e)) (q (w 0x1a4c2638571109e 0x7444788910baa 0x2fdc27c84e910be 0x20cc61088150a7e) (w 0x1b0c263857112d6 0x223c1fd885f17ce 0x1f962638bb1003a 0x131a42fc0030edd)))))) (q (q (q (q (q (w 0x2aa23f2c7e50bfe 0x25ae006800f0012 0x2d3a5f3c4750c7d 0x945114c17877a) (w 0x40c0dd87d90146 0x10b43598c0316f6 0x182c29e855708d6 0x30625bdc4c70d86)) (q (w 0x4d40de4c019802 0x20cc5a7850b0982 0x1fc00d8077077a 0x1ddc21f843d00e6) (w 0x25941fd8a7b0ec6 0x11843fa88851772 0x213c445845108d6 0x136444786930832))) (q (q (w 0x744b98b710aae 0x2dec44386c30a7a 0x14f460087e5112e 0x1de36187e5112e) (w 0x5f20dec9d3087d 0x2a1c03b47e5800e 0x116c0de40778d86 0x17543eb41bd80fe)) (q (w 0x2f223ebc88f1122 0x41c5b649d38baa 0x7f60b98aa903fa 0x2aa408183211575) (w 0x1b840fe8aa302da 0x14b4289848d0a32 0x14b426385570846 0x2a1e1bb86b28dc3)))) (q (q (q (w 0x3d455a868d112e 0x205443f81bf00fe 0x5bc0b281fd1066 0x1a7c18a8c0883fb) (w 0x1d5c40986471292 0x8442ca86db03aa 0x188c30f82850522 0x2ee451885d510a2)) (q (w 0x2aee34a89470f66 0x314167859712fd 0x13044a4867905da 0x25943bb89470f8a) (w 0xd841a58349045a 0x225c5ea86b30c8a 0x2ee44e58c271576 0x222c0fe88810d2a))) (q (q (w 0x74447884f1106 0x1b842968419098e 0x4d436180771112 0x175459840c58fea) (w 0x221c4b980c483fb 0x221423a8487091a 0x118428985191122 0x11ac211842d08d2)) (q (w 0x1dc444852d08a2 0x155a062c8950d86 0x1b0c03b88890a5a 0x8541864077818a) (w 0x1b862118512818b 0x213e2968bfd090e 0x1de361876100ed 0x1d8644485471761))))) (q (q (q (q (w 0x135a226c60b0899 0x5a4554811507aa 0x144c20484051532 0x14b4226848715fe) (w 0x131c36180770ec2 0x22445e7889480ef 0x14e444b86cd0d96 0x17d4037444d8956)) (q (w 0x21ac00e88910f92 0x131c03b83b9089a 0x17d62788bce803b 0x17d444a886f0aad) (w 0x1dc1dc844d003a 0x11942ab401d898e 0x1bc2ff8890889b 0x1dc00e84c70862))) (q (q (w 0x1dc340801c80df 0x28cc0d5401d80de 0xd841d1406f92ca 0x1eea263c28500ef) (w 0xf1c2204681837e 0xa145f4407b80f6 0x1d8625386b08d87 0x21ae1e283bd1699)) (q (w 0x178e2f187550f59 0x6a23d6c0930375 0x26a20d4c3c300fe 0x1892437c5df0bba) (w 0xc5433b83a5050a 0xe8412d82a69533 0x2a6433f4abb874a 0x1f1433c87b30f8a)))) (q (q (q (w 0xa7c1b983a29533 0x256e4ad861e9663 0x144a5bdcb950d59 0x224a5cac47507ea) (w 0x14942834bb1803a 0xc7c1534bcf8272 0x2ae606e8ab89803 0xe82601c2e70cbd)) (q (w 0x4840cb4c098642 0x8741534c21836e 0xc841d083a504b6 0xc426b4c279446) (w 0x1ab460186b29853 0x30b61fd85049807 0x13425bfc3fb16fd 0x12ac36f4c31820a))) (q (q (w 0x175434e46df9806 0x30e623a84cc9867 0x125261dc38b0745 0x30f626a84cd01ae) (w 0xe8a61fc4750a0d 0xc5c33d4c41854a 0xcbc194896a9887 0x311e08284d4988b)) (q (w 0xf1426180190885 0x1954240863a8033 0x312e32b863c9893 0x16ea626c3830019) (w 0x133220fc41f0836 0x58c5904c4f879a 0x5cc208851898a3 0xd7c1bf824498a7))))))) (q (q (q (q (q (q (w 0x315e1bb835c98ab 0x3166358863706b5 0xd7462dc2d90591 0x5841ae4c5d86be) (w 0x124a630c24118bf 0x3094631c51901b6 0x31961db852d080e 0xe8a633cb670aad)) (q (w 0x185c33d4b17962e 0x31ae368801c98d3 0x254e44683c312a5 0x31b61da8b671335) (w 0x72637c893003a 0x31ce2ac8c7189ee 0x224a5c9c0dd1725 0xf0c2614c6b98d6))) (q (q (w 0xd6c12a8b5898eb 0x31ce639889298ef 0x1f5c2ea8361162d 0x1b243dc8891111e) (w 0x1e4420e88128faf 0x157421e861f1532 0x22344a983c30b1a 0x11443eb85af0c0a)) (q (w 0x2254441888b18e6 0x1d8c4a38887112e 0x224436487b912ca 0x31ac28e897318de) (w 0x4c454e81328faf 0x1a04419488b8742 0xd72340c13502de 0x222a54ec3730476)))) (q (q (q (w 0x1a0454e8b17988a 0x114423783ef0fea 0x1b4429888150ab2 0x181444683c309ee) (w 0x2204346888f110e 0x7434788890d22 0x1a0644b87d71126 0x1f5e22985dd0c3d)) (q (w 0x311663384df0aa9 0x26e2635c46d1761 0x31e65d88c6f89ca 0x269609a814d1349) (w 0x26944408b5b0745 0x1ee42838625050a 0x16345dc86c914f6 0x2696444851d0cca))) (q (q (w 0x26d408b8c2b087d 0x1414334877f10fe 0x181444783fb16fe 0x2ea444489a5111a) (w 0x1fd42668475090e 0x114423783e31312 0x26e42ac851d1122 0x12d444b88950aaa)) (q (w 0x7427283b50766 0x1462340c6811126 0x124c00580db082a 0x3a463a47f5970a) (w 0x20cc2ff81b7111a 0x29ec2848b99026a 0xfec4f28bb9140e 0x221c4b9888f0d26))))) (q (q (q (q (w 0x26e463c85fd09b2 0x22242a088150a3a 0x224c00e86d10a5e 0x1eac2f248338d02) (w 0x157421e871307ee 0x1a6444a89530786 0x26922f2c88d0d02 0x9442f288871872)) (q (w 0x22342c6861f0c4a 0xf8c5aa888f0c0a 0xecc44a855908a2 0x150440a851d076a) (w 0x74368852f1112 0x1ee44da86811126 0x94641988910d92 0x9422f2c141169d))) (q (q (w 0x946449801d09ee 0x1aba3d5c2bf0619 0x1edc2f687c7167e 0xc5410d8625054e) (w 0x2d6c1d183a1050a 0x11bc302888d0b1a 0x14bc1da83b308a2 0x266c448801d0da2)) (q (w 0x1a5c3498881111e 0x14bc444889504a2 0x1a04449801d0da2 0x42c26a42519066) (w 0x223443f84e5079a 0x944332866912e6 0x946449801d112a 0x4c409980cd01cd)))) (q (q (q (w 0x1a0615283a4819b 0x144a3dbc3cf09a9 0x13841dc481588ea 0x17c12144e189d6) (w 0x223619983a49067 0x223e255842b1269 0x1a2a49acc630a25 0xc1c0ff49538666)) (q (w 0x13542c48033042e 0x17b41bf86b2860f 0x1acc1a985d092e7 0x1d0620387410bd6) (w 0xd641ae80d90591 0x2cfe3028564934b 0x2cd61da83ed1669 0x19825aac2bd0625))) (q (q (w 0xed45d84b5b85ce 0x30ae09a81b69753 0x1ac261cc48d0c85 0x109c2894c6384c6) (w 0x14d460c4c798862 0x121c63c84e098f7 0x31fe28e86a298fb 0x18fa640c2bf06b5)) (q (w 0x31ea641c6530576 0x1aba63dc4e118fa 0x13d42254c7d8be2 0x32161288893003a) (w 0x3012643c4f50ab1 0xf8c2ac4c89857e 0x13d464289529917 0x9461288893003a)))))) (q (q (q (q (q (w 0x25522d4c21f0b51 0x101449a4c858946 0x323e2f686ae991b 0xd6a648c3ed0d09) (w 0x17ac6014c9381aa 0x12ac6424c958772 0xe241c2896a990b 0x164c0f5857a992f)) (q (w 0x326607a81ae8b27 0xe8264dc3230741 0x10945954c9d8666 0x259407c8508993f) (w 0x122c08884d09943 0x12340b8851a9947 0x329e151896a994b 0xb12654c48b09a1))) (q (q (w 0xb0c1af4cab85b2 0x32be5b481b0995b 0x1a12599c4251665 0x2c40224cb18b3a) (w 0x32d625184949967 0x32de1db85ef1805 0x32e62cf83350d15 0x17da65dc21503fd)) (q (w 0x138c6234cbd876e 0x32fe4be835a988f 0x1562660c10d036d 0x27241a54cc3972e) (w 0x2ea40bd8c729393 0x1332128c251110a 0x3252442c4870796 0xaa41864c7393d2)))) (q (q (q (w 0x33162978556992b 0x1f32663c4f51761 0x33262ac87cd8d96 0x22446358251112e) (w 0x332e12888970d9a 0x155c666c4f513d1 0x33466658ccf8ab2 0x942669c7630f4d)) (q (w 0xa7c6534cc99992 0x294432b86a50c62 0x27a427283f11126 0x17f42b185570a72) (w 0x225436788910bfe 0x944664889719a2 0x31ac44846a58ab2 0xd2a635c2510d9a))) (q (q (w 0xfac5d84ca78dca 0x743278c909763 0x2ec463588971126 0x14e42aa4cc98d4a) (w 0x2254367889116ce 0x31ac44b8bb11992 0x2e12352c2510d4a 0x17bc2f483b90946)) (q (w 0x17a6297801d0dbe 0x9443e68cc5112d 0x108c49a45ef8d4a 0x2ec659784e709e2) (w 0x22542f486cf1121 0x17bc1f5801d1762 0x9443e688970a5e 0x118459745e98d4a))))) (q (q (q (q (w 0x2244297844c8bdf 0x225436586cf112e 0x1a9412885e9198e 0x1136297855484a3) (w 0x94612886a51996 0x1ac42f4c2e30741 0x1f3612f86ae8d4b 0x1a241d084b116b5)) (q (w 0x19862568660912b 0x225e324864710dd 0x7325adc1430a0d 0x190a5d8c03301ae) (w 0x5bc4504b8d971a 0x31ae348868f1132 0x73a663c23f06bd 0xdac3514cc980be))) (q (q (w 0x16542cb886e9997 0x3346120835e90df 0x2c6a66ac6911131 0x1a5c6174b1b8d1a) (w 0x14fc29d83b8985f 0xd7416c835e99af 0x3c0068a1c99b3 0x337629c86b299b7)) (q (w 0x229a66fc6051149 0x9e465d4ce18c0a 0x122c5d04cbb805e 0x336e0048cda9743) (w 0x338e25684a30c75 0x1ac2672c4a30921 0x12ac5934ce785b2 0x146406d8512964f)))) (q (q (q (w 0xf9401a83da99d3 0x30762518c1c99d7 0x33b60b581671439 0xe92677c4670aad) (w 0x33ce1508cf1865e 0xe0c67ac3290741 0x2f7614e8bdc99ef 0xe8267cc2c306b5)) (q (w 0xe0c66d4cfb8706 0x97c3594cfd870e 0x25f461c4cff84b6 0x194c31e4c39943a) (w 0x30345c74d018576 0xdcc1b88cda981b 0xd7406c83589a07 0x341e0a187e69a0b))) (q (q (w 0x3426454845b0fed 0x342e194832f19b5 0x343609c85490359 0xdac3f38ae11635) (w 0x343e517851695c3 0x742688c2dd0591 0x9b2689c0d5005a 0x1ca41374d15944a)) (q (w 0x2c8c11889628e53 0x32d665a84d492c7 0xb1268bc0d503a1 0x3466321863b05ba) (w 0x134468dc3e507b1 0x121c3214d1d89ae 0x18ec16e86429a3f 0xb143214d21890e)))))))) (q (q (q (q (q (q (q (w 0x752691c4871a42 0x2e3420a42918522 0x2e360b78aff12fa 0xd2a692c1fb0621) (w 0x25641a44d2795ae 0x34a610d83a092b3 0x43c0db4d2b854e 0x34be1e683b89a5b)) (q (w 0x1b62698c28f0ff1 0x289413547158e2a 0xfc41f384d49a67 0x34de040826e9a6b) (w 0x135c26880311a35 0x146421885d09a37 0x31541ad4d39880e 0xd1c0f28c9498ab))) (q (q (w 0x325651286e504d6 0xc4418681131a2d 0x34f625284929a77 0xed429987611a1d) (w 0xaac1b283468a67 0x14ec0bd4761871e 0x15626a0c5591a7f 0x327c2ab4d4382f6)) (q (w 0x351e06c81b69a8b 0x1aca6a4c10d061e 0x8541d24d4b8be6 0x353e29f8b969a9b) (w 0x15544ffc9ff0aad 0x15542f785569aa3 0xf6e1f283da9aa7 0xb126aac1570371)))) (q (q (q (w 0x109416c85d1069e 0x355e2f586ad0d5e 0x1abc286834f0ba1 0x1aac579450d8d5a) (w 0x1ac41a8851895e7 0x14342e285c715e6 0xfc452886870ee2 0x3746ab83b909c2)) (q (w 0x338c327863d0c76 0x17161bb86ae8a1b 0x2a6c2f6837f0d5d 0x1a244ee877105ae) (w 0x18f431d80dd0a1a 0x116c3dd450d8c9e 0x20404787ee8b8f 0x20ec03e87fc95e7))) (q (q (w 0x116c3124af395e6 0xe641ca88349aaf 0x356e0478ab49ab3 0x357607a866f0981) (w 0x357e203852d0a31 0x22cc41d81371035 0x2c3e07a8b0e9ac3 0x2cea6b1c6cd0c3d)) (q (w 0x1a142fe86050896 0xf0c2214d6589f2 0x1d7a6b3c8e3122e 0x2c0c3884d6994fe) (w 0x35ae14c880a9607 0x35b600680090f0d 0x35be14b82950011 0x35c614b82951ad9))))) (q (q (q (q (w 0x35ce14b82951535 0xe4c42a8a2b1a15 0x14226bac321072e 0x73c3c585250406) (w 0x1b040068a9b0012 0xe8c4c383750d8e 0x275a101c32f0652 0x1e226bbc00d0012)) (q (w 0x180c35187b10baa 0x243c585250c12 0x1f5436086bb001a 0x25ac1b08203138a) (w 0x35dc1ba8987072a 0xc8466d838f001e 0x80e1d18329065e 0x273c6bcc16f06bd))) (q (q (w 0x2a6c0048759039e 0x3c6bb8203001a 0xc8466d8397071e 0x275a101c32f0652) (w 0x2644d98d7b871e 0x9940db81b90202 0x40404e81ba9afb 0x35ee6bd8a1c9aff)) (q (w 0x360645b838f1141 0x35f46bf816d1af5 0x270e4e188349afb 0x35d44e18a711af9) (w 0xe545eb4d7d8642 0x21541c8887e97af 0x8126c1c32117ae 0x10fa102c2830c1a)))) (q (q (q (w 0x1b1c360850910e6 0x22a41fd89d29b0b 0x26bc3048603114e 0x1aec42a8817115e) (w 0xe241c386c70d82 0x95c6bf820504ca 0xdcc6c18321065e 0x116c6c249d38746)) (q (w 0x180c45e88bf07f6 0x6dc29281350c12 0x216440c88b30ff2 0x274c6bd838f01f6) (w 0x1cc0508099012a 0x270c6c08d7f040a 0x95c6c18d751afa 0xcbc1908373070e))) (q (q (w 0x343d848598746 0x29aa4e9c8451afe 0x744556835f07f6 0x240068759039e) (w 0x35dc304860f13a6 0xe5c1c7896b001e 0x216466d8203072a 0x80e19783290642)) (q (w 0x340c1b9839512d5 0xe5c1c9889890b3 0x35d60078d7693a7 0xe44685829510fd) (w 0x34126bdc321071e 0x3ec0b381b504ea 0x2640e883569afb 0x35f46bf81b904ea)))))) (q (q (q (q (q (w 0x73c0e8835886af 0x35f41ab8d7f02d6 0x34007875886af 0x336c1cb83571ade) (w 0xcbc1948321052a 0x80c6bd898f0736 0x2d166ac8b4486af 0x39c01284f70259)) (q (w 0x4045d481bb003a 0x56455483590592 0x34145a2835d02d6 0x262a6acc96b04aa) (w 0x163444f86250786 0x156c31c88a509ae 0xfec45385d10c0a 0x262e36286bb07ea))) (q (q (w 0x147429286b3115d 0x6ec018898a9afb 0x116c1ca80811b0a 0xb246be8ae3113a) (w 0x228440b810106b2 0x4d40b7815919da 0x22a43fb8d0506ba 0x95412f8b31053a)) (q (w 0x35641ca8d0b115a 0x35ec4c78357168a 0xc8410182850736 0x80e19783330652) (w 0x270a1abc16b06b9 0x343ac498b93a6 0x1d6c21f498f8012 0x274e22d83fb1646)))) (q (q (q (w 0x2c6a4c7c00f131d 0x1b0435d83fb178e 0x1aec4e94bc78d8e 0x1f844c149d38d8e) (w 0x12242674d598c7a 0x35ee16f83588913 0x12426c1c37f1349 0x2c1c32f4d87894a)) (q (w 0x10c430185f6960f 0x264435886af048a 0x318e63186ac9323 0x35ea189c0d90625) (w 0x85c1414d7b85ae 0x2c1c32e42178436 0x2c1e3cc863c8cbb 0x35de6bb838f19b5))) (q (q (w 0xa426c4c60d1a39 0x1e4c0f142918eaa 0x10f26c5c6db0eab 0xfec21f4d8d87f6) (w 0x36460aa8d2c9b1f 0x14fc2ab842f0339 0x85c02f82469b27 0x122c68e42478372)) (q (w 0x85e10b82049a3b 0x42696c1671a59 0x365604e80950132 0x365e28d8aff0829) (w 0x366619583310011 0x18426cdc16f06b9 0xe544504d9d8b12 0xe5450e48899112))))) (q (q (q (q (w 0x16c1ae4aa99552 0x158a6cfc16b0372 0x150a6d0c5fd0bfe 0x36962aa8da396e2) (w 0x224645483951121 0x369e44f8395110d 0x344e0dc8d1306b5 0x28a26d4c64f0d5d)) (q (w 0x1b141e1845b0102 0xf0c44e4a298d8e 0x2aa402d8c5c9b57 0x2fd42068b8c9b5b) (w 0x2c06b82c3194a 0x2e360db81b9005a 0x34e42e885fd0bf5 0x2c5a2fdc05d00b6))) (q (q (w 0x14b41dc8b970086 0x17428c82f1094a 0x25ac4498b8d1552 0x6e4016837306e2) (w 0x344a58bcb45036e 0x1745904b8d9b3e 0xb46968aa91b5a 0x344e5a281b70372)) (q (w 0x18e436e85fb1b39 0xd7c28c82f11116 0x16c02e809b1b5a 0x8741b9802d0016) (w 0x87c15181b91976 0xe546818203074a 0x2e341bb8d13162e 0x2fd22fdcb45036e)))) (q (q (q (w 0x345c05180d71622 0xe9415085fb143a 0x2e3458b83951a06 0x2d140db81b9005a) (w 0xdc442c45fb8406 0x2c461e28c1690b3 0x6dc5a280fb1551 0x6dc5a24b17968a)) (q (w 0x2d1260bcb450202 0x222c2aa4cbb934e 0x32ec51484d91a27 0x274c4538605114a) (w 0x3a443f87f7113a 0x26c0398891043a 0x216415182a10372 0xa141b88377149e))) (q (q (w 0x17ec4448203074a 0x28a65a28c17162e 0x36941af8c710591 0x16c51483951752) (w 0x2c2fd8b450372 0xddc1ba8c17162e 0x6dc10183a106e2 0x181468d45fb968a)) (q (w 0x214c23a8b4f1b4e 0x22741fb83fd1146 0x1b9e37388ac9453 0x188c3508645112e) (w 0x1dfc4e287b90faa 0x1b0435d8a290a0e 0x228c429889b0d8e 0xe9414289d3114e))))))) (q (q (q (q (q (q (w 0x22443fb845b1b0a 0x2d140dd8073113a 0xefe1df8cde9453 0x189432285950dcd) (w 0x29e451887b30d42 0x28a41df84410eba 0x14944e9845b114e 0x1aec40b87f7113a)) (q (w 0xe9414286c70d82 0x2d140dd80731122 0x2ea4073812a877f 0x2d1457183bf072a) (w 0xe9452780131112 0x1b9e04087f6877f 0xa8c1508101077d 0x4d410183a5043a))) (q (q (w 0x5ac0b38aa902b2 0xddc1b08b4502de 0x216410385fb06e2 0x4c4257812a877f) (w 0xe82020c1010082 0xe821dfc203077e 0xfdc5a744af86e2 0x9dc6bd45fb87fa)) (q (w 0x224621885f690b3 0x28a635886af047e 0xe92527c2e31af6 0x28de10183a1146e) (w 0x80c1d284af1add 0x80c1d24aa9877e 0xa54257898e962f 0xefc1018b17052e)))) (q (q (q (w 0x305c1cb8a36982f 0x28de1df8265066e 0x6e260bc21d0255 0x2f1c5564c7182d6) (w 0x1494304860f0f62 0xd841bb83710e02 0xe8414d878904ca 0xe940dc8a6b026a)) (q (w 0x6d25e3c3bf18e2 0x1e2a65dc16701f6 0x80c65d8c71178e 0x9d40e8835e978f) (w 0x26c213ac3a50132 0x18243d889d314ca 0xe94142829b0f12 0x3654556827514d6))) (q (q (w 0x264039820304ca 0x2f1c52e83bf0142 0x80c1928aa9146e 0xdc46bd83a084eb) (w 0x26c63228be6877f 0x28de0058aed1b2d 0x29961d983b50a85 0xcc41d24aa98da2)) (q (w 0x33e406d863e95db 0x1abc44886b0978f 0x2f9e2288c229123 0xe82638c3770745) (w 0x361a527c371149e 0x11bc1dc4cbb8a1e 0x19944a34cf988d6 0x1a241f882189a37))))) (q (q (q (q (w 0x2cdc41f42198d0e 0x34b64f4884d0d1e 0x159269cc58d0c41 0x27a43594d858c6a) (w 0x2d6e34b8b5a9b0f 0x16ae31885ff0b55 0x367632d837b0d5d 0x36b66bd8b591591)) (q (w 0x154a6d7c5a113d1 0xfec41f4db196ce 0x36d61fd85089b67 0x125461e800707b1) (w 0x1b342ea895a892b 0x36de1f885ac92b7 0x9ba6dcc2310b79 0x1a443644dbb9376))) (q (q (w 0x1f063e0864c9b7b 0x21326dfc59d0771 0x32826e0c8370d22 0x4ba650c3910286) (w 0xfb42d64dc38406 0x3716191868a8b5b 0x33026e3c2971769 0x11ca189c10d0626)) (q (w 0x24926e4c3b5076e 0x102428a4dcb87f6 0xe241cf4dcd8a5a 0x3541654dcf852a) (w 0x1126e8c311061a 0xa5c14c8dd387de 0x15642aa83a51116 0x15626eac2031afe)))) (q (q (q (w 0x288c1dc8dd787de 0x375443f8ba916e2 0x2ea61c7839109b2 0x41c6ebcdd70089) (w 0x263c1728dc30266 0xe9414b82950532 0x270c26c82030742 0xcdc5d48aa30726)) (q (w 0xa8c14f898e820f 0x3400787b09387 0x2ea6198832b1b32 0x370e26683e70d15) (w 0x1f126ecc3330649 0x336a68dc7e31a36 0x336a6edc2a3053e 0x264a6eec29d0542))) (q (q (w 0x137c0bd4ddf8a62 0x138c2ac4de18aae 0x2d9c67c82a69bc7 0x379e07181329bcb) (w 0x2c9a6f4c08f1139 0x40450e4deb89ca 0x97c3174ded81f6 0x30762648c1c8c5f)) (q (w 0x37b2685c3211a15 0x195449b4ded8206 0x30be2a48c2e926f 0x2a6a591c6cd1645) (w 0x1a443b04a9b801e 0x2c6e3668b1a8ec3 0x1eb26aec54d1ab9 0x3c6bb47ad8202)))))) (q (q (q (q (q (w 0x2e662a38b989aef 0x2f3a42dc54710b5 0x1a3c43b4bcf8a92 0x1df62a7877c90ef) (w 0x25c2605c5471815 0x19a42c949718a92 0x32662a68c988b27 0x370a6dcc6951b71)) (q (w 0x1b0435f4dc389d6 0x2f263488bc88d7f 0x293a570c6cd15c1 0x77c0204a4f83c2) (w 0x28de0b48a368083 0x2e6a68dc6cf1a35 0x152c00c4b9b8a8e 0x2dfe3498b7e8033))) (q (q (w 0x21ba0dec54f0379 0x15b444b486f8ad6 0x6a62a581a8912f 0x2a62650c6971941) (w 0xe4464a4a998d9e 0x29400280a6992b 0x29e3478bce814b 0x25c23ebc6cd0fad)) (q (w 0xe5c64c49718726 0x32663078d88979f 0x1d025e3c2c3178d 0x1c02047418a6a) (w 0x2dfe2a38b7e8083 0x6a24adc68d12b5 0x1b344b141a98cd6 0x362612c85f692c7)))) (q (q (q (w 0x229444e866b18e9 0x198a6f7c60d0c1e 0x105a6f8c37706e2 0x2c7220bc0610a22) (w 0xb461445118fc2 0x21fc13e8b16963b 0x1a7a13ec38f0722 0x2c8c2ea828500ee)) (q (w 0x1f8c456864f115e 0x2294453863d0c8a 0x183430487991492 0x1b0435d86031152) (w 0xe3c1c8887f020e 0x34c3ea87c50f66 0xcdc4c581bb0372 0x9f61c788ab04fa))) (q (q (w 0x227c09580e91bdd 0x13a427b804505ca 0x80c6ea8d7f0742 0xa6414a82971aee) (w 0xe4443f81070d8e 0x262c13e8a0d071e 0x1f9213ecb17066e 0xa6c68447e5800a)) (q (w 0x183c44e8b170532 0x9f41c7839110fe 0xe3e1e1857c84fb 0x15725b2c10d16c9) (w 0x40c13e4c298f26 0x25aa6eac1bb1a13 0x2ac26f7c31f063a 0x2472165c2cb000e))))) (q (q (q (q (w 0x33026f9c8e90786 0x7ec10c4df582aa 0x14745fb4df78622 0x2d965b2800e9bf3) (w 0x37ee48e858d1261 0x288a6fecdef0741 0x2c5c64b8dff843a 0xcdc55183a104fa)) (q (w 0x161c31e4c978722 0x96c64b838c9c03 0x325e19b8b170742 0xe8416c8103061d) (w 0x9f419b8aa3192e 0x37fc4b54c978406 0x2c5c67d83a104b6 0xcdc5518c9704fa))) (q (q (w 0x2d3a1c8c2030722 0x7e40e643c18782 0x44c00841f99a76 0xc4a64bc1bb142e) (w 0x325e64b8d9504f2 0x28413c83131559 0x44c5564313813a 0xc4c30781bb142e)) (q (w 0x2c5c13e8c9708b6 0xe4458b82990722 0xc4c04c8dd48627 0xc7418543138722) (w 0x330400780d9192f 0x2540dd4cc1821a 0x116c307883a9a77 0xe4c18982990fde)))) (q (w 0xe42189c391162e 0x8645524dd58c1e 0xc4418781e505ba 0xc4c30982850d76) (w 0xa544c7831d1a4a 0xe441c98b17052e 0x21984fa 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(12,846851936530965895563809734663),(14,133604085973038),(17,130868802688602808906743815),(32,828755250840305799),(41,990879339733221515),(55,2596450522303779392810512764059670),(59,1441853),(61,100949106390483070995275783),(82,927837191354318991),(83,12765709898993713274909),(98,828762948696940713),(102,7969948304130679472264),(124,3514715),(131,5973205051),(186,6973675491067398676618),(188,981886983952629915),(189,14228791503),(212,2089306092920087586909012038434833),(222,279798327893830694733579763729),(230,91819019944070),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,14905419600110310195234),(235,92918531571846),(236,95117554827398),(237,1094506663531421840),(241,23757373539),(249,10847144912192706764806),(250,12282306695),(252,6789226074074862731402),(254,21270183535852147492021422507839438896),(255,819750800968704134),(256,1035927981531660455),(257,1515583),(258,55012618834602977764950150),(267,55919534564749182701256838),(268,5829846729363428991035),(282,10994736881380184383498),(289,837765199746654346),(290,1053937981860438154),(291,579412160262253580686080598158),(296,95663820357678),(314,12550848575),(318,12214329403),(328,153824246902122092289668271055942659096593),(343,1378131176279400466),(344,1378133375302656018),(354,837769598330101906),(355,1089973376620331187),(356,1089971177462849682),(357,599232499111751435999570624679),(365,116560246309013),(375,136905573990583),(376,986403780672577675),(387,574474002033400409435051335854),(393,62127843303483),(402,12550865053),(427,846779545692659851),(455,108203214755541698524864550),(456,11677458491),(472,14794739153262386675778),(479,12550840490),(480,17115838912022541379696567684838801414),(493,1035947225669755014),(513,12175328513094859710474),(519,990912328639307915),(523,1053963822531436699),(527,13355992207350704087117),(538,10671472663),(546,7969961829225159319755),(547,1302623),(548,118761685926095),(549,15638134985),(550,16980336856),(573,1522263958689046546),(574,1522266157712302098),(580,8080646800015084404883),(586,4908912642396202648349303235002568),(599,12550865077),(611,499761),(624,136903762043084),(625,14564384972),(630,1094495120471548102),(646,9335174031210683580598),(648,9298276039463032750258),(660,247616118703174372530829410332),(665,1139531116543705242),(686,23757406307),(687,136355885244595),(689,15705358563),(690,16242229475),(691,16242262243),(713,13208413748962376736809),(716,13282196222757367775272),(723,1121530462063894697),(724,1080992019110232241),(725,74962293209714411527602344),(726,1117024664621293736),(738,139104597409979),(739,279798327746256742143903350801),(753,2271899778577775247328590166507564),(754,16617195862012035563948715911860674566),(755,13429788193594314162220),(756,16443211957),(759,136903761993935),(762,1121529914053157077),(764,1135037413930541228),(765,2028466291749516073564784185065478),(788,1121530463808848081),(791,130307833077937),(805,1675405039931916340),(806,1675407238955171892),(814,9150688575525389566132),(816,1135041812513890484),(832,16174743697),(850,139102986404021),(860,8043744272225300602907),(863,304559849242337851056201089046),(865,466993),(868,15643415502336132104254),(872,1802441),(873,16980336841),(874,14942159955973048975366),(875,139104060407869),(876,14315123789751604543522),(877,15089887040847405711394),(878,977398780709625990),(879,9335169527061367455961),(880,990912328639324365),(881,10588710347877613092878),(882,3547451),(883,6715263404610951700495),(884,14499591230488700059682),(886,3252489),(889,3514641),(890,2596450522303779392825907806093338),(891,3350811),(892,3514653),(896,1135006074023149614),(897,10589007626139714961470),(900,3318049),(901,3350817),(902,14647165183078376472610),(903,14794739135668052885538),(904,15938563407515484930110),(905,3187043),(906,11031603344631304355874),(907,96217939001483),(909,14647165200672710262850),(911,12617883819),(914,11179303436498420613182),(916,2596428235151315378489095767769102),(917,3186995),(919,11326598117525976858630),(920,3383607),(922,1094495120471548054),(923,2393581855891491147623942169346070),(924,86744781268204455561838614),(925,3547447),(927,3350841),(928,9335110971468977643707),(929,118211191816327),(932,108203214751035348977377327),(933,80273610948675),(934,3285347),(935,16617114724944771795730637837180223498),(936,3285323),(937,3318099),(938,27381252195),(939,15052993570294320398402),(940,711649014735487006),(941,3023183),(944,11585118260682304167978),(945,3514703),(949,3187027),(950,1035908187906162790),(952,837771247731761298),(953,2040028),(955,3514711),(957,2596457946921700691196017059119164),(958,86441110967250403264249873),(960,133605831188693),(962,136904768676024),(963,133050705985670),(964,1080944184179867760),(965,702641815480746012),(966,16712098005),(967,1116972981198831736),(970,767558490878627124790486777887),(971,2596450522303779527950940601040922),(972,1859759),(976,3383659),(977,3416427),(978,2974043),(981,1094477526137757862),(982,10671497351),(984,1053922586415644778),(987,972895730502123655),(988,3481969),(989,198094285153421644000561152017),(992,1837536825540509748),(993,139100771786924),(995,3449209),(996,76473561182725833756418252),(998,1139544858761240749),(1000,10551929453568162258970),(1001,103916131197103),(1003,13577366650333038239821),(1004,10671538315),(1007,136355885326525),(1008,133605831123122),(1009,13872496542763753201752),(1010,981886983818403975),(1011,94905289007684416478355482),(1012,38690127629586719383674911),(1013,27808651491856696322809878),(1017,66800715536541482602315915),(1018,599233709292125307270466224332),(1033,122408203798455938494070850),(1034,120960977551443),(1048,27112849507),(1049,837765199746654363),(1063,1121529912576630989),(1064,14020088512500382261301),(1066,103916264439862),(1068,842274847292006575),(1069,100949254004974105169363023),(1071,12507189738243388162054),(1073,1094498968963555482),(1075,87421577486478),(1077,2028466291749552967052931537059858),(1079,2535600816102142132265419658395682),(1081,2842959),(1083,94905288935628472513347613),(1084,837771247530205330),(1086,1135006073687965820),(1090,8966104026902922125513),(1092,981884786002575423),(1093,121510531891336),(1094,2039984),(1095,14832836817),(1096,9335151511563211866284),(1098,9298280542512569057464),(1099,2535600817311215543840439949131810),(1177,1612353544764842019),(1178,8929215044004330766538),(1179,1139544312226996437),(1180,91276186993368266130579473),(1181,3383655),(1182,11474154062865580212238),(1183,2941231),(1184,3383599),(1185,10551947470165694996502),(1186,8486484160886587252763),(1187,15237587132714521968702),(1188,2596450523211359444465491267534904),(1189,1085466478122467475),(1190,36574286196931022469922886),(1191,3383611),(1192,3481959),(1193,16712007896),(1194,1058466873409683663),(1195,119311240405195),(1196,20273120413575898894542489486824357914),(1197,309520677302469803284835729470),(1198,2596450522304480558270586225672240),(1199,3547423),(1200,91277699689437103546294314),(1201,2535581007247054731934273276076046),(1202,15790989454925808517182),(1203,2482463),(1204,10671472775),(1205,810743601982406702),(1206,128657491705979),(1207,136354878636151),(1208,10551947470165694996494),(1209,1139539913106481325),(1210,136353804632183),(1211,136354878374007),(1212,91277847263391892245962766),(1213,747772005199160331514836926478),(1214,1094477525801844870),(1215,30225137972940911122120722),(1216,968374535870169230),(1217,1135043461982617785),(1218,13577348635934796931113),(1219,102816753746044),(1220,118211527385238),(1221,102266796490815),(1222,91579599102934788543299598),(1223,810742502202261534),(1224,9335151508261589835914),(1225,14765744282),(1226,1139547611231568050),(1227,139104597270716),(1228,16711319688),(1229,1704137),(1230,16174743727),(1231,16175005903),(1232,14429708430),(1233,14429708442),(1234,8929070911221921120426),(1235,87421509877814),(1236,2028448957264014187371642338213922),(1237,113811198828698),(1238,963850593868234838),(1239,6715330993791345016878),(1240,133602609111123),(1241,55011991514685236757053486),(1242,3481935),(1243,16174743721),(1244,16175005897),(1245,2744623),(1246,3449143),(1247,127243796225295083005853718),(1248,119861130018911),(1249,1085466478122352670),(1250,3383643),(1251,1135026965348048954),(1252,104878816136379232241926170),(1253,3416379),(1254,2580767),(1255,981864992377716826),(1256,3121499),(1257,2535581007247460636867287574519822),(1258,1134987379708313724),(1259,837749804301860922),(1260,1135009373028253852),(1261,1507501),(1262,136905573990569),(1263,139103053684943),(1264,16980312271),(1265,121510733422799),(1266,15495841549746455691326),(1267,2072783),(1268,16980353224),(1269,138554573168849),(1270,16980345005),(1271,139102851383374),(1272,119861130412127),(1273,139102582915150),(1274,16980336794),(1275,3481903),(1276,15237289854452420100110),(1277,93698576846899878155304982),(1278,117661569892447),(1279,14765727951),(1280,118211594494102),(1281,8117553800061837263057),(1282,1139531116812337362),(1283,3449175),(1284,2810143),(1285,19608019702233996015977962838052519958),(1286,3383639),(1287,1135043459901522039),(1288,86744781268205005653295126),(1289,1139544860908986573),(1290,626472622208433566263493066932),(1291,10671513742),(1292,1117005969500332110),(1293,963870386419589150),(1294,819735405792378934),(1295,8486470664938361307336),(1296,2596450522303779392819309930921998),(1297,12282224776),(1298,3547439),(1299,2810191),(1300,626471413208682846405227020459),(1301,12617900205),(1302,16979976365),(1303,139103053766856),(1304,3416445),(1305,3514655),(1306,7896057741189812011054),(1307,1053962723153666195),(1308,113810125045899),(1309,113812004135051),(1310,100063880265782),(1311,103916399698044),(1312,1040435430053781679),(1313,963869287847886934),(1314,139103052709966),(1315,64684431147823790921138262),(1316,102266796662930),(1317,14315123807345938333762),(1318,1906742119637174596216205915406350),(1319,1139542659670909103),(1320,9003105606939157643476),(1321,1117010367815278650),(1322,119311374401655),(1323,14564114551),(1324,1116992773750186014),(1325,10671571091),(1326,12550660243),(1327,1139547611231617208),(1328,102816686686381),(1329,139100771729562),(1330,1135028616763613340),(1331,716150965162065966),(1332,824241204979908742),(1333,842260551895662682),(1334,788217356300238987),(1335,842269348257251467),(1336,14698143891),(1337,932341340804694166),(1338,2580791),(1339,1139547611231699122),(1340,3383631),(1341,3416411),(1342,1134993976173994014),(1343,15532689992000989610022),(1344,139104395960529),(1345,1139547611231748312),(1346,10671472667),(1347,139104060407995),(1348,9187528005075795230806),(1349,2941271),(1350,2039991),(1351,6715263390866586460175),(1352,16174776493),(1353,16980517037),(1354,954867036932235413),(1355,121508719665298),(1356,124523824063859528122957904),(1357,98968060395688),(1358,129205167038618),(1359,108203325499062034197168166),(1360,10670530575),(1361,102266259619903),(1363,6715398548333900587023),(1364,138553096478876),(1365,121508115734677),(1366,927821796849270862),(1367,232747236229651964539936358414),(1368,1035923583082487942),(1369,8486340030308973068315),(1370,2596450522303779392810512764026894),(1371,102816619602090),(1372,1035943925054292115),(1373,1080965077316993168),(1374,11476918411),(1375,8486484158686758821927),(1376,986406530055766216),(1377,103366643761203),(1378,9298010295746184970396),(1379,124524082331790107717861432),(1380,102816753819802),(1381,12349513907),(1382,2028404384168011861222355525255174),(1383,91277847263391892178780174),(1384,6899911031670782967944),(1385,977373487780929670),(1386,14351864145614343323654),(1387,2580783),(1388,623994624443480996675914637468),(1389,9150422825756194070571),(1390,990912328639144095),(1391,91277699689437103479144462),(1392,309519165923766777377276010522),(1393,113810125013127),(1394,13613976375965979557902),(1395,930969599633477187580793126968),(1396,1139531116342493384),(1397,91277699838055891182370830),(1398,16711549097),(1399,1117027414004408500),(1400,797233351916126238),(1401,927828394320977935),(1402,93998483759847569669636138),(1403,3481963),(1404,2474721399035485505931348510326810),(1405,109412288167125514036142127),(1406,103366375375017),(1407,120410617782426),(1408,139102986403949),(1409,2596450522303779392825907806093354),(1410,127246046980276953306030118),(1411,134156727500975),(1412,121510733480143),(1413,14698610895),(1414,132505916866767),(1415,2393557092254485621197366150553614),(1416,2028466291749516073565333873770506),(1417,13892837511),(1418,139104597278907),(1419,1441855),(1420,113643491664804369251631160),(1421,14020088508102268911676),(1422,118211594018951),(1423,118211393167510),(1424,1094495120404332698),(1425,13577366650333239574576),(1426,3449191),(1427,121510733488328),(1428,118211594215559),(1429,121510599164104),(1430,968389382498336903),(1431,16711885004),(1432,16174768301),(1433,121510196502728),(1434,9298280542512233455817),(1435,14832853192),(1436,136904768684149),(1437,9187577558973267247304),(1438,1121515066820534441),(1439,16242270435),(1440,15680281961188467228714),(1441,1094498968359362743),(1442,100067236364351),(1443,1482928),(1444,131953543463056),(1445,8670992143371883397274),(1446,2028466290842674116885172300431366),(1447,2028466291749516060052333485178886),(1448,16616688732438838669006218255830958086),(1449,1135043461982617789),(1450,842273746773524627),(1451,779209057533853835),(1452,1053937981860438171),(1453,104575551798932480008347677),(1454,1745107),(1455,1761430),(1456,1802455),(1457,1761488),(1458,6789226072426199376019),(1459,16174973137),(1460,2842911),(1461,87421510361227),(1462,1094477526070509718),(1463,14430027926),(1464,1769677),(1465,14765686987),(1466,626470204061646434574234353836),(1467,14765629585),(1468,1094477526070542490),(1469,9335151511563212128460),(1470,102815948423322),(1471,316948317316753594907674402878),(1472,30831261152755906758393862),(1473,136903627784342),(1474,8634067138824709456076),(1475,539798683541831705747122258066),(1476,1121530463137849560),(1477,986391685037965471),(1478,846779544954421399),(1479,13356005721448725102666),(1480,8633918497494601515146),(1481,1053958323832209555),(1482,120960976576587),(1483,1777868),(1484,104576031414278396255133725),(1485,302089711967283698051882541098),(1486,134702725243050),(1487,86441664356061815668711446),(1488,8966158069548157419667),(1489,900821639964467334),(1490,1099011914909311159),(1491,120407194837134),(1492,1121524962492252266),(1493,12349415561),(1494,2393557092557860841790336626057242),(1495,12349415569),(1496,116009685147786),(1497,16980050077),(1498,12282364073),(1499,16174735529),(1500,15348267597156779278398),(1501,569517707998579937309006938246),(1502,14056995511997110665278),(1503,2596457951153826611658494940250174),(1504,124524082349806706056069180),(1505,139104530301141),(1506,103368729025237493704482886),(1507,1099011912359174291),(1508,316950432973840415854866948125),(1509,16443474133),(1510,1769553),(1511,10551929453568162258958),(1512,2596450522303779392825357446234138),(1513,13758603409),(1514,139104597409992),(1515,102266258841655),(1516,1053937981860438159),(1517,2596450522303779392823708514402326),(1518,11611119761),(1519,16980312264),(1520,21270183535852147307495433874868494365),(1521,1802329),(1522,118761685926023),(1523,729169),(1524,1441849),(1525,15637807273),(1526,16174776489),(1527,1540153),(1528,12617908281),(1529,1745104),(1530,8633918497494601556122),(1531,1802321),(1532,8486475169637500305608),(1533,9187577558973267239112),(1534,136903963369680),(1535,14765654105),(1536,72542375296441073282678928),(1537,9335169527061367455956),(1538,8486331036855090659496),(1539,12802616914984861155390),(1540,1540279),(1541,104576695564619044209549341),(1542,896342341883292443312474710090),(1543,14765711568),(1544,13208413754460270772294),(1545,100617260703910),(1546,1103484725191131290),(1547,828759649557856404),(1548,1139547611231781084),(1549,777463220266303735857462722591),(1550,119861331779735),(1551,936828446616682631),(1552,8117544760973053870220),(1553,1704025),(1554,129207314825421),(1555,1080964527561105552),(1556,27381284963),(1557,10671538203),(1558,856691383371008017142481829967),(1559,12765561280205473407007),(1560,118761685926047),(1561,940873120095352198418110701660),(1562,9298276039463033012434),(1563,1040450275608510671),(1564,601707171482019217629267410998),(1565,16979984541),(1566,8929206035155875692742),(1567,104579868472155366803333146),(1568,16174776465),(1569,930969599633477189230127407157),(1570,16175038679),(1571,118211191816351),(1572,1139544311555875029),(1573,1139544311555596466),(1574,851274898848587915),(1575,1040450275608510665),(1576,8966104026352293486731),(1577,1058466873409495179),(1578,76473192009122789901680778),(1579,139100771664026),(1580,76473524199153047258488986),(1581,1089975025887764626),(1582,8929066404872709161106),(1583,846779545692643467),(1584,1058449279075721355),(1585,139104597278893),(1586,1090000317138518221),(1587,16175038676),(1588,7626502960197445134178155145658417),(1589,6715331000391569465398),(1590,1974473),(1591,16174997705),(1592,16980074672),(1593,9335169527061300281544),(1594,846786653983331405525146001430),(1595,70729097265498520244568235),(1596,130306826453197),(1597,9335174031209609765079),(1598,1139544862318100653),(1599,114856106900799831187226684),(1600,1094478076094898330),(1601,1121529911972421813),(1602,1058466323519676623),(1603,16711811273),(1604,73450729886136926427529384),(1605,14497161415),(1606,73148129640483477639520461),(1607,1139544861915447469),(1608,1121530462131069129),(1609,846779544618852499),(1610,8782738975628487836682009014820906),(1611,824258249557852310),(1612,968389380350853254),(1613,16711647415),(1614,2039996),(1615,121510599155912),(1616,2596440611529836535731724501770269),(1617,1094493471136735379),(1618,1094495119531794579),(1619,130870721258093759498108954),(1620,1094493471136465043),(1621,851282596369686674),(1622,1094477525197996179),(1623,104877783118695159373676558),(1624,1121530463137759433),(1625,7379494858986439647366),(1626,73148055835491134084399250),(1627,9335169527061703000269),(1628,136904701575337),(1629,995413179554291858),(1630,1080994218402029740),(1631,8965964399367460831366),(1632,6752283042483721724051),(1633,1704140),(1634,16980336848),(1635,1058448728716075162),(1636,94018647244934),(1637,940873120095352194018654511133),(1638,139104932831449),(1639,16980582608),(1640,1058448728715903115),(1641,2974031),(1642,837769594638655542),(1643,14832697501),(1644,102816485294234),(1645,819754099772031030),(1646,139104060350652),(1647,129204830912566),(1648,127005807689782),(1649,133605831155925),(1650,981904030141407378),(1651,1139544860908757171),(1652,120960977551507),(1653,1035947225669755031),(1654,6899902026121131114550),(1655,14765645969),(1656,1441961),(1657,1384593),(1658,1540277),(1659,1482909),(1660,14228791441),(1661,12349513885),(1662,851280396406726710),(1663,139102986313901),(1664,1121529913046163637),(1665,851283146125410358),(1666,103366643761299),(1667,94905289007702009469853725),(1668,87421308362811),(1669,12416548918),(1670,86441553689108172293513230),(1671,1139531116342476954),(1672,1103514961828012178),(1673,14497022088),(1674,15975159617400802197518),(1675,98416425255046),(1676,8966135548799832473746),(1677,302093943871829718097587798078),(1678,73450730012249808406995078),(1679,1094498968963571890),(1680,1094498968963571893),(1681,73450582456316567458594962),(1683,91580632120618311320158234),(1684,12617916585),(1685,8855283929428987838608),(1686,995405479415865374),(1687,1040449725651321031),(1688,6862837375892594237487),(1689,15975159617400802197542),(1690,128107534688406),(1691,91276814245717717129936913),(1692,111225898316026438285582384),(1693,96217938968721),(1694,1089992620221554834),(1695,121510062317725),(1696,121510532079773),(1697,14497251535),(1698,119310971920584),(1699,98416962224275),(1700,101167351980179),(1701,1139531665762648237),(1702,12349415591),(1703,14832836765),(1704,1802447),(1705,16711909583),(1706,87421711663243),(1707,111225898279992691517685777),(1708,9298276039463032791218),(1709,21270122678712561413228135854618435606),(1710,12617969311018801094687),(1711,129207314784410),(1712,7600896314770914394139),(1713,13577366650333306880080),(1714,16712106219),(1715,6774919088359350094984720541106190),(1716,12359850011322946732070),(1717,133052786663440),(1718,1089970077414260882),(1719,98967926202503),(1720,1089970077749862546),(1721,810746351097077906),(1722,837768498281513018),(1723,6863008549519725232191),(1724,986391134678106271),(1725,102816753819818),(1726,71333560152741101678542877),(1727,11745353863),(1728,981886985562701887),(1729,76473487157030168680571050),(1730,134705611301043),(1731,139104060244156),(1732,1080994218401956011),(1733,30831298194872739230449698),(1734,100949253964441708053258310),(1735,100949253964441708053258254),(1736,118208171581587),(1737,112712559599764),(1738,788217355763310608),(1739,8634062630277010899082),(1740,136901614207111),(1741,986391685037899935),(1742,1139547610761617589),(1743,103366643671179),(1744,1974499),(1745,9298154428528527573148),(1746,1135026967362044060),(1747,963870387493060671),(1748,1139547611231781052),(1749,7600878270131204579382),(1750,8633918501343362138284),(1751,1139547611097538781),(1752,132505916866772),(1753,8043492043707663343646),(1754,856691383371008017142481805338),(1755,1117024664621359272),(1756,13355929156955920621615),(1757,12359597778953730048014),(1758,128150859808648393080160315),(1759,1121524415823773900),(1760,1135009371282956318),(1761,1121514518809747640),(1762,136904768684215),(1763,12282355881),(1764,1080981022584717456),(1765,9298212923638247186507),(1766,986403780873633931),(1767,139100570378413),(1768,8929061902373466046630),(1769,941344690761965702),(1770,13892051003),(1771,972869888153559174),(1772,16711639197),(1773,1085467577835462710),(1774,819754100107386934),(1775,14698127514),(1776,120960843440335),(1777,14430109900),(1778,7822360836893427728552),(1779,972878686729773192),(1780,7600878243190485016591),(1781,121510733488343),(1782,87421308977206),(1783,833266548055834670),(1784,1117027411990913211),(1785,9298194954321929101383),(1786,100615985537171),(1787,75264635363083714307678358),(1788,761937),(1789,9298276032309361516649),(1790,846777346937946158),(1791,100617193595039),(1792,1099011915244781735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574514,get4 s2574514 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574514 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a961e1860d1085 0x162c2c686871095 0xc7452083a09a4b 0xe4414b8295131e) (w 0x290613e8393162e 0x349442586531091 0xc7452088430b1a 0xe4414b8295131e)) (q (w 0x29061c9827d162e 0x1b145528bc50431 0x20ec1c881070d8e 0x1ecc50683931baa) (w 0x2c5c1428a410c4a 0xc3a083c6bb0626 0xc7415b82198216 0x9f414a898f0627))) (q (q (w 0xe4414b8107107a 0xe4c4248393162e 0x29061c283a0820f 0x2a9648c858d1259) (w 0x2f1648a858d1245 0x35bc006800f0ed9 0x1e3a692c297052a 0x3756004800d001e)) (q (w 0x86c14a831d0646 0x38160b681b89c07 0x2d940fc4e078132 0xa54101810704fa) (w 0x7e658b8391052e 0x32083cd09020d 0x2c5c14b82951596 0x41c187839103f2)))) (q (q (q (w 0x6ea083c20304fa 0xfec2e041f98132 0x2d9608b81ba9597 0x325a684c7170721) (w 0x1e2215ac00f056a 0x6e404e82791982 0xa5c14a827d1a12 0x41c58b83910536)) (q (w 0x6cc15a8788992f 0xa5c14a809d04f2 0x4340dd42798536 0xa6c64b82790f12) (w 0x9f458b8391020e 0x43408981ba821b 0x2c5c1c8827d04f2 0xe440fc8c97020e))) (q (q (w 0xe82086c27d0206 0x4345784113863a 0xe4c58b8391020e 0x270c1cc896a820f) (w 0x7e65ac835a821b 0x9e61b881e1156e 0x2a8c13ec3710225 0x2bf215ac603168a)) (q (w 0xa8c08643918546 0x43615a8603053e 0xc7c6f78399131d 0x2d1455183a51662) (w 0x43608682b50c06 0x170215ac2bf1ab1 0x7dc2b143938f4a 0x197463e47a58a22))))) (q (q (q (q (w 0x14fc27145f18be2 0x2bf62c68d5695e3 0x1eaa5a2c58b0b11 0x35b25accc89042a) (w 0x3c0e94c7d801e 0x2a6a64bc009001a 0x3c0e64cc18566 0x202c22d88e49a13)) (q (w 0x20ac29289049bdf 0x20a429289029c13 0x2adc139839e9c17 0xa5c1cf427386e2) (w 0x1840bb4ab78662 0x19ea706cd0506ba 0x121c31d4e0f8b1a 0x384e2438be49c23))) (q (q (w 0xbc270ac2751315 0x2cfc2e842f18822 0x385e15f8358967f 0xafc3d58033061d) (w 0x9e4530898e8067 0x1aba70cc107106e 0xf945954e1b8cba 0x2c8a595c4d109ae)) (q (w 0x19244d44e1d88b6 0x386c65e865e9c3f 0x9d441b4cbd9122 0xb41884e21820e) (w 0xfac345402f805e 0x385c4244e2387da 0x389e069835e9c4b 0xdcc1b88d4d131d)))) (q (q (q (w 0x20dc1018e21061a 0xafc4244d4d820e 0x41c41b8d4d1c53 0x97c70d4d4d9c42) (w 0xa3c3f74e2b997a 0x20dc6a68e249c5b 0x1d626a6ce21020e 0x20dc019830f01fa)) (q (w 0x21247108203020e 0x388408388371c52 0xc440fb8cc081fb 0x85458b4e25861e) (w 0xe841a7830d1c32 0x353407e8241047a 0x41c41b82031c42 0x141c4d886a081fb))) (q (q (w 0x251c07c87d51363 0x20ea6a6c68f12ca 0x18144224e198786 0x1a1c330868a9c43) (w 0x222a330c3310b3e 0x38a61d28555043a 0x325a717c3310d0d 0x1a1c7178e318656)) (q (w 0xdee1bd835a9c5f 0x2c8260acc151749 0x18fa719c05f00c6 0x243d84e359726) (w 0x73a71bc00f001a 0x144271cc00f0012 0x38ee191831f192e 0x3c00680091559)))))) (q (q (q (q (q (w 0x237c0f7889c9c7b 0x24fe49f826e9c7f 0x220612881071101 0x25c4720c137103d) (w 0x29dc6b64e43835a 0xe240078c971536 0x1a1a6b6c3a1070a 0x8c457c4e458c9e)) (q (w 0xd2a57cc1070d2a 0xe5444c4e478d2a 0x5347204e49820e 0x392e1518aec9c83) (w 0x1faa6b6c3331ada 0xddc1ac47eb87f6 0x393e04088e49c9b 0x1cda728c66d1231))) (q (q (w 0x8c4453473783de 0x5344084e539132 0x152441d4e558286 0x4e440c4e578a8e) (w 0x229c6c7889c9cb3 0x396e00680109b1f 0x3400780090ed9 0x9b44dd843e9cbb)) (q (w 0x34ce69987109377 0x121c57f8b2b0a2d 0xf9c1f884ec9cbf 0xf8c1f584ec87cf) (w 0x29362a78a4c9cc3 0x36f608386cd1b79 0x1bd2731c0f50601 0xaec62546f5820e)))) (q (q (q (w 0x399e11d8e169ccb 0x30c734c2ad0605 0x4240e74e6b820e 0x23c5574e6d81fe) (w 0x39c61cc80fc9cdf 0x112739c66f11e9 0x2452059c3ef0166 0x9bc4bc88a703de)) (q (w 0x39de2ea8db89ceb 0x39e62748d4f1039 0x385a73dc2990745 0x20ca73ec3730472) (w 0x1d062e887410c12 0x16340f789f91531 0x41c13a88b29067 0x39fe15f863e93f3))) (q (q (w 0x1102740c29d0745 0x116c0fe4e838786 0x27242844e858d9a 0x1f441e49c98d2e) (w 0x2e365c681b69d0f 0x1242744c51d17fd 0x1e440f14e8b9572 0x3a3e3248d8a9d1b)) (q (w 0x3a4618c83170db5 0x30ba749c15d1359 0x19dc34f4e9587ea 0x2540dc4e978c42) (w 0x3a6e57b85bc9d33 0x2daa0fec68d03f9 0x173c28d4e9d82ae 0x2b522e7c48d0c82))))) (q (q (q (q (w 0x13e43444e9f8292 0x175474d8dbc9d43 0x329c3884e9b8d22 0x3a8e2338558994f) (w 0x33e44a48e890d41 0x1f5431e87e10c8a 0x14ec67c4e89928e 0x2e5c2ac8ea58aaa)) (q (w 0x5540da4ea797a6 0x1f842484ea981f6 0x16d42844eab8c86 0x2d1c5214ead8d46) (w 0x29ec4d84eaf99e2 0xe1c52149b19462 0x3ace6788a429d63 0xe1c75ac32f1485))) (q (q (w 0x207275bc3a3074a 0x3ae609a81371bbe 0x3ada75dc60311e5 0x183c4fe4eb799ee) (w 0x2d1c5768eb09d7b 0xa545214ebf8746 0x3b0675b8cf7052e 0x32361db852d1919)) (q (w 0x6c2758c3831d61 0x41c1a58ec3939a 0x6fc67b881c9d8b 0xa6414a87ff1486) (w 0x1e642884ec7852e 0x3b264468b470d32 0x3ae60a68eb911d5 0x183c36589fd0de9)))) (q (q (q (w 0x223440e88f7026e 0x20f445a86911d6e 0x76a765c3a306c2 0xca41d082990536) (w 0x3b3614b82951486 0x1a22767c7b91b79 0x23d2768c6530656 0x3b2647a8ec91d9a)) (q (w 0x2b52766c29b11e5 0xb5c5214ed381e2 0xe8c1d08297052a 0x95c00382049dab) (w 0xe3416281dd052a 0x6b40398ed505b2 0xd243a38a330d32 0xdac083883d026e))) (q (q (w 0x22d43488ec1103a 0x3af675e8ec90552 0x3b1c44689751d95 0x3b24154883d1d7a) (w 0xb1406a8d469d7b 0x3af47648ed505b2 0x3b1e12e81949d7b 0x1552764c45b13e5)) (q (w 0x23c42f58ecb972e 0xa45694ed78d2a 0xb7c172812f0256 0x2b4e53d8c3e8053) (w 0x270261fc42d172d 0x13c42aa4ed98a5e 0x13cc67c4edb98ce 0x1ac276ec5550aae))))))) (q (q (q (q (q (q (w 0xe1467a4edf8c9e 0xa5414b8a431dc3 0x3aca771cebd11f2 0x23e4759c3850712) (w 0x383a75ecee31d7a 0x3af41d14ee58d9e 0x1c0c3be4ebd9dc6 0x1a961c286a49dc7)) (q (w 0x23ca773c3891485 0x3bae4778ee98bfe 0x1cec1568e6b0de9 0x164a735c1070e22) (w 0x1b5436c87910aba 0x78c6dc4eed95aa 0xbf22edc5db1ddf 0x2b3257ac10715ea))) (q (q (w 0x3c47764ef18632 0x41c155833f0362 0x3c418b8ef09ddb 0x39ac776830305fa) (w 0x1cec4b28a3303de 0x41c4f28b250e22 0xbf2776c229045e 0xe8a778c31903ce)) (q (w 0x41c1358ef3850a 0x2f4277ac3610462 0x3bde0838145055a 0xc0a77ac1e71de9) (w 0x15ea77cc2710346 0x1e4c36c855d0422 0x20c044800315aa 0x3bee0f7826b04e2)))) (q (q (q (w 0x3bf613882f50361 0xd320a2c1451d3d 0x79c36c81451d86 0x41c0f682fb05ee) (w 0xcec17c81b09d3f 0x51436c42f9820e 0x3be41b481ed03ce 0x28945e883470ec2)) (q (w 0x1a4438886e50e76 0x181c4fe4761820e 0x1a444e58bb91d87 0x25d447c88f70d96) (w 0x23ba77cc8b5020e 0x1d144fb8aeb0c16 0x2bae34881070696 0x147458d860111e5))) (q (q (w 0x1f43ff84670aae 0x27f477c88f115d6 0x253c4e587d51772 0x221c44f81070696) (w 0x20f475c8ebd0d22 0x23dc3658975116a 0x35641d04aeb91f2 0x16bc77d88ef0ac2)) (q (w 0x221c43088ed1192 0x2bac1b2836906c2 0x1c44512889f1dee 0x2f4415489e5164a) (w 0x23e434888f70d96 0x3ae40838ebd12ea 0x2d4277bc8b5107a 0x3bf404180891dea))))) (q (q (q (q (w 0x28cc5128ef711e2 0x23244b2871117a2 0x227c083886111da 0x3ae475e8691110e) (w 0x23dc3658975107a 0x22d447c8aeb06d2 0x1f44b188f09deb 0x23cc3ff8c85051e)) (q (w 0x1144232846702f6 0x270429885570aaa 0xdac40e8ef513fa 0x221c45a810715d6) (w 0x2bae41e88f91d7a 0x9bc642c28b0ffd 0xbd42b08e8916a2 0x6c447780f105da))) (q (q (w 0x218447688c91dda 0x8c44788229045e 0x1c4451289651466 0x1a4437a82a9020e) (w 0x181c46c4e898d96 0x227c7448eed811e 0x3a2611888f11d72 0xc0a769c0eb1da5)) (q (w 0x1b6476981b104d2 0x3a241b283391de2 0x25943888a330e76 0x41c43088ed1192) (w 0x1b2c75c8691113e 0x23c47618229045e 0x23dc4ba8aeb0462 0x3af441e88f9110e)))) (q (q (q (w 0x7bc7754269916a 0x180446c4aeb84e2 0x23cc5758e89811e 0x272c4fb8bb90d9a) (w 0x3bf2769c83d0e8a 0x25943888a33144a 0x3bd614f8a429dd7 0x254c1ce8653043e)) (q (w 0x23cc27c83331d42 0x3bae44f8eeb0d9a 0x1ffc7518bd3165d 0x3bac047807d11b2) (w 0xd2c1b0836b103a 0x227c0838ed3069a 0x3b4e41e8eb90d22 0x1d1417d89f704e1))) (q (q (w 0xbee083834b1d8a 0x272c51982f90699 0x3a7c13887210e4e 0x41c17d836906ca) (w 0x182c46c42f98d22 0x23bc17c808f05f7 0x23b44648ed30cda 0x20f475c889f10c2)) (q (w 0x3a7e2968b2e85f3 0x2baa769cea31aa6 0x354a775c26d051e 0xdac6934ef78a62) (w 0x3bdc03e881d1dd6 0x27f44e08ed30ffe 0x1a4444f810705f2 0x15ea17cc83d1d72)))))) (q (q (q (q (q (w 0x162c693c7910aba 0x23bc27c89530daa 0x6c430280f105ea 0x25944f28a33164a) (w 0x23c444f88611192 0x7b40f38b509da7 0x23ca775c229045e 0x3be63668ef78bfa)) (q (w 0x227c08382ad1da6 0x23c41178eb90d22 0x3be437a4ed38462 0x23c47698eb90d22) (w 0xd8464e4ed38462 0x9a417c883d1da6 0x3af444388b511f2 0x3be630288ee9da7))) (q (q (w 0x3b4a77dc89f0cda 0x23c477d8eed1d86 0x221c13482f90462 0x22d475e883d11f2) (w 0xbe62968b9684d3 0x23d2769ceb90de9 0x17fc477426984d2 0x3a40f783029ddb)) (q (w 0x3bee30281b711de 0x4c0498c8516a1 0x6ec02c8169135a 0x218447688c9036e) (w 0x3bf608089ac990b 0x290c77fc32b0741 0xa8c14f8eb11e03 0x2d4403a87fe9e07)))) (q (q (q (w 0x290c0f681e7053a 0xcac198826b04da 0x207475f83a1050a 0xd2c1b0836b06d2) (w 0x218447688c917a2 0x1c445128bb91396 0x3ba2782c1070d22 0x2c0a783c8ef1636)) (q (w 0x3afa581c1070462 0xcfc56f4ebf9e06 0x41c3028efb11de 0x2b7e39d8a25026a) (w 0xc5a887930bb5 0x9c40f781ed03ce 0x2b7c47882311606 0x2ee438887a3144a))) (q (q (w 0x41c43088ed1192 0x176e0a781510d22 0x27c404d80fb1359 0x23dc36588eb0bb6) (w 0x6e40db802d00e6 0x7b456a45db826a 0x191c1188a4b04e2 0x1a8c35088f10bb2)) (q (w 0x1c445188a2515be 0x218447688c91772 0x111c3658691020e 0xee409f813b07ba) (w 0x14b4298852b103a 0x1cc2ed89930a3a 0x4ee47b81350372 0x3a413786c30601))))) (q (q (q (q (w 0x17660dc81b700e6 0x26b4103801316a1 0x23b446481551d62 0x14946a645db90c2) (w 0x6ec02c85db103a 0xe9418a830101d2 0x8a411782a90746 0x272c1a58eeb0bb2)) (q (w 0x218409d86f51772 0x289439d88c911da 0x23dc36586910e22 0x221c134897511f2) (w 0x22d4083889f1d7a 0x2b7e2ae857e8bb7 0x3a445a887930036 0x6ec07483010632))) (q (q (w 0x321200dc10700e6 0xc54475830101d2 0x9bc14283a50bb6 0x23c430288ef0036) (w 0x8c411782291dd6 0x289439d8b250696 0x1c444f286f51396 0x218447688c91772)) (q (w 0x23dc3658691020e 0x23e413489750276 0x22d444f8ebd110e 0x4ee0aa8a5a8037) (w 0x164a2edc10712b1 0xab45a880031852 0xe9407489fa8b27 0x9ac03982850376)))) (q (q (q (w 0x111c00d495984e2 0x2b8c4d6401b84d2 0x1640ad815513e2 0xc0407481b70376) (w 0x1c8c4fb89bd0d92 0x285c0ab8efc93e3 0x9bc03981bb0372 0x181447781ef13e2)) (q (w 0x2fbc4ba8887020e 0xd841d18285113e 0x2d4402585c093e3 0x3a438982ff03c6) (w 0x7b40f381bb0db2 0x25e4135807303de 0x1c443d18a250e76 0x27ee11881071772))) (q (q (w 0xa144f888f1088e 0xd945f783a3103a 0x6c1b0836b06d2 0x232447b89750d96) (w 0x1a4444f886111da 0x221c13488b511f2 0x163c693401b9d7a 0x15f24f8cb510daa)) (q (w 0xf1c13784410c3a 0x4d437a89f1011a 0x25642ec822f0452 0x27dc4da89510e76) (w 0x1b346de87111cd6 0x17f422388d911e6 0x23b446485af0c0e 0x7bc348810710c2)))))))) (q (q (q (q (q (q (q (w 0x176659789b8878f 0x264c431852d0772 0x23cc09a8ebf0d72 0x27dc4e58dbd1c8e) (w 0x391a4f8c1070e42 0x1ccc0dc89cb026a 0x41c138895900e6 0x111c4f847338462)) (q (w 0x23c42b182310e66 0xf1e2b881ef078e 0x27c64fb8dbd1dd1 0x2bdc2df804f16a1) (w 0x36f42ea82891606 0x1cc1368aeb0d9a 0x23b446481350372 0x7b4348810710c2))) (q (q (w 0x8c44f8873303ce 0xf1c477860511e2 0x3c143668ee893e3 0x1814478823113e2) (w 0x15621e3c3c711de 0x14fc0bd89f1965e 0x111c1e34aeb8a76 0x7bc69b43c791f2)) (q (w 0x181430388ef11b2 0x36f44fd89f711e2 0x41c43088ed1192 0x354a4fdc6cd0d22) (w 0x111c4fd4c2995d6 0x290c479829d0ffe 0xc5419583311d7e 0xe8c1d0881d050a)))) (q (q (q (w 0xd841b5836906ca 0x22321b2c8f9078e 0x8c4083826b050a 0x19b4477860511e2) (w 0x9a444f801b06ca 0xf1e75e8887116a 0x23cc3ff828f1645 0x2cbc228846908d6)) (q (w 0x3c1c28e85550aae 0x1d144a787b90faa 0x295c2aa49fb910e 0x1c845188f070a3a) (w 0x27ec1a382f7078e 0x8c447c8691020e 0x19b4477860511e2 0x9a444f801b06ca))) (q (q (w 0x27ee75e8887116a 0x155c2ac853f165d 0x4d417b834c990b 0x289437281b9078e) (w 0x2c8c4b187bd00e6 0x3afc4798c8508a2 0xdac1d1881d050a 0x23c411889fb06c2)) (q (w 0xd9433688ef0c0a 0x221c44f81070036 0x22d447c86911d7a 0x2c0200dc8f504d2) (w 0x13c47585bf0a6e 0x6d441e426982a2 0x1cc09a80e90346 0xc54759839e836b))))) (q (q (q (q (w 0x9c414281b50602 0x41c1a5836584d6 0x163477b43c783de 0x7e00f857d13f7) (w 0x1e4c2ae89fb0af5 0x164c00f83011d22 0x23c41e3822f0452 0x41c43088ed1192)) (q (w 0xd9472343c783de 0x2b321b2c1070462 0x8bc1148317003e 0xd1c77882fd0606) (w 0x41c43088ed1192 0xd9447883c703de 0x272c512873b164a 0x2ee438889e51cd6))) (q (q (w 0x3b9a00fc10703de 0x175c6dc4365870a 0x1e442ff81e311e6 0x4fc2c9c6d516a2) (w 0x218447688c9103a 0x164a2ebc2ad11de 0x23c42eb838b04d2 0xab477586050696)) (q (w 0x41c43088ed1192 0x164e0f381ed11de 0x175e04480830da9 0x2e02693c0dd0589) (w 0x25e42df8db90096 0x2e06083824f04a6 0x179c4bc864518d1 0x174c20e804b0d5e)))) (q (q (q (w 0x1ebc0f18db90b82 0x2d4436c86db0e26 0xbac30288f11702 0x232415582ad0672) (w 0x1a64083886111da 0x79c0f688ef06c2 0x19ec30b85e698d3 0x1abc00186450f5e)) (q (w 0x17042e9841d009e 0x2072027c6991b72 0x13a09fc13f04d2 0x25e45c080030eaa) (w 0x232417f81b50186 0xd8409f810710c2 0x30e1b083a0809f 0x23c4027813f862a))) (q (q (w 0x1e8c4778bd10c0a 0x1c4439d8a251772 0x13e08389e50f8e 0x13c118860511e1) (w 0x2ee43d188ef18d2 0x27943e38711144a 0x27a2027c1ed020e 0x15642ab80bd07e6)) (q (w 0x11c42ab426980e6 0x3a40db883c87e7 0x179e18081351d72 0x1c8c4e589bd0696) (w 0xc0230bc1070e42 0x272c39d834b036a 0x6d60838bb90e22 0x2364046808716a1)))))) (q (q (q (q (q (w 0xa343ff826908ce 0x17f44798289051e 0x185c138826b050a 0x41c43088ed1192) (w 0x1d560f78ef884d3 0x1ebe44f801f1df1 0x1cc44a7893b078d 0x2f9c58c43c79282)) (q (w 0xf1c3d987c50c4a 0x23c42fe88f313f6 0x1b6c24f87c09277 0x1f141468b190cf6) (w 0x3be44fd83c71276 0x8a43d785fd11e6 0x23b4478875504d2 0x227c155869910c2))) (q (q (w 0xd2c53a830084d3 0x6d441e81a5034e 0x41c30b82710e66 0x1e8c2c941a58462) (w 0x7bc0838bb91396 0x111c4f389fc834f 0x9a40d281a7036b 0x179c72341a5913e)) (q (w 0x1c8439189cb137a 0x3a2441e41a7820e 0x41c0d382710e66 0x23c76241a78462) (w 0x7bc77642699d72 0x23cc2fe88f1034e 0x69644f81a50d9e 0x256441e808f13e5)))) (q (q (q (w 0x227c512873b04e2 0x19f40bd8bfe834f 0x3b644cb86450caa 0x23ca24fc9fd1382) (w 0x111c24f4593853e 0x23d40d387cf0e22 0x7bc0da804e834f 0xd8408381a7009f)) (q (w 0x69e44f81a50672 0x33d41d1832f1de9 0x1b3c47983398742 0x6941b081a70bcf) (w 0x9a20d2c97511ee 0x69e46c883d13fa 0x9ac4fb84470d91 0x41c0d383a5050a))) (q (q (w 0x6c20d3c9e7062a 0x1ecc6ab42698e06 0xa844fd83c70ffe 0x18141b2828511de) (w 0x17f44798bef074a 0xc540d3823111e2 0x279c46c82ed05d6 0xce44db8364834f)) (q (w 0x69c175c6cf11e6 0x22d40d2813f062a 0x6c75e8887113e 0x3ba20d2c97511ee) (w 0x23bc0da8bb90d9e 0xd1c57a89cb03de 0x176a0d3c89f020e 0x20f475c8ef903de))))) (q (q (q (q (w 0x23bc223801e836b 0x23cc36781b50c0a 0x69c11888f10bfa 0x27f4769401f913e) (w 0x2c0c47841a7907a 0x20cc4778605088e 0x1ffc26c8ec90102 0xa8c1508e2911e6)) (q (w 0x2fbc1d28365050a 0x236418a8107034e 0x7c18a82eb13ce 0x127c388401f913e) (w 0x69e398873b0f8a 0x227c083804f05f9 0x111c388404f803e 0x41c027873b034e))) (q (q (w 0xd842f3801f06c2 0x7c1b08bef003e 0x6c75e8887116a 0x7e0d2897511ee) (w 0x155c2aa8c3f0dbd 0x7c47a404f8a5e 0x6961998ea0803f 0x29445978cb10ac5)) (q (w 0x17b42f989e90a72 0x290c6d48edf132e 0x193c195833106ca 0x18ec24682c4834f) (w 0x167c2b18a7714a2 0x3b7c2f5838506ca 0x13d4278853d17aa 0x69c52f8e45165e)))) (q (q (q (w 0x23d400f801b0c9e 0x69e4b3826c803f 0x28141c486330e81 0x2f543598b9712ae) (w 0x155436885571786 0x1a544788ed71326 0x1a5c475852f11ea 0x22d400d801f036b)) (q (w 0x7e11883468037 0xbae17182df0d5d 0x297c72283f10b51 0xce615b8c4a85db) (w 0xc321e3c0730375 0x25c224fc2d905be 0xfec57d44f5811e 0x15cc31045a98d2e))) (q (q (w 0x11ac59785548bb7 0x11bc4f4446b8aae 0x391a2f3cccf08d6 0x17ce118897915ae) (w 0xb640ef80290615 0x166c14d8c048053 0xd94740430b8646 0x6c18e831f1486)) (q (w 0xe9415083648c2f 0x23fa30bc6170742 0x24b233dc68d0d1e 0x1cbc15846af8cce) (w 0x1cbe11e8c5e8e07 0x1cc60d7896704e1 0x1dba399c68f1361 0x32423e81530dee))))))) (q (q (q (q (q (q (w 0xe9c1d584c482a7 0x72406387028def 0x3d450887d0818f 0x1d5634789028e07) (w 0x1d223d7c68d1241 0x18dc6b247c18786 0x1d563aa892e9067 0x2292430c68d115d)) (q (w 0x20d2476c66f0cd6 0x23c0d7493b9bd2 0x25660068e38929f 0x5da4b3c64f14a1) (w 0x24824d8c00f001a 0x7bc51049b78d26 0x7e41ac49f38cda 0x7360e6830c83f3))) (q (q (w 0x27ee41381391201 0x28464ac89b106bd 0xeac4658b7f119d 0x53434b806e9443) (w 0x24fe49f857c94eb 0x2b5e0f78dbb1d05 0x210a57ac2a90de9 0x50c40d4afb9c42)) (q (w 0x1a444834b1991b6 0x2ffe0fb8dd09703 0x15ae2b7856b0cf1 0x20aa33cc6ed0de1) (w 0x1a2a376c8170cd2 0x3d4450459b8b36 0x8ec4d246f191d6 0x26de4db8902987f)))) (q (q (q (w 0x5da62fc1611d25 0x28420bbc005000e 0x3c72d4a119536 0x1c0bf4c698012) (w 0x1a4445f4cb1800a 0x53444c4d379256 0x36ee2d1868a9aa7 0x2e020e6c1d10399)) (q (w 0x2b6c4914b818d2e 0x37a6437862495b7 0x23d249ec93d0605 0xcd46dd46af8d5e) (w 0xe3e0f7838e866b 0x36ee495868d123d 0x19ec48386931249 0x12ac259812c8cf7))) (q (q (w 0x247c34989008957 0x1f0633787c09c73 0x240272dc2bb06b5 0x238a735c92b0d1e) (w 0x227a744c8e10baa 0x3a4e47688ef0cda 0x34004800f0f15 0x212c33288429d67)) (q (w 0x2400787889d73 0x232c4d44ebd801a 0x1dc24d4c8fb10ca 0x3afe31d863d01ba) (w 0x3b160a781510da9 0x19ac26083c10985 0x306e1188c1a8783 0xe4e1188393185d))))) (q (q (q (q (w 0x2562617c9d10d39 0x39444554ed384aa 0x35d434a8e369ca3 0x230434a89209daf) (w 0x3b9e1508d749db3 0x3bd61fd81390379 0x3bde54d800f1d55 0x3be6459869511c1)) (q (w 0x3bee1c48385192d 0x3bf648286691141 0x3b5a781c59f1df5 0x248a782c389070a) (w 0x20da783c8c30d2a 0x2242784c8450d2a 0x2412785c1e1070a 0x211a786c9230d26))) (q (q (w 0x18cc2694e2d9c5a 0x3c3e54d8eaa89a7 0x2412788c2e70c79 0x248c498882b1a0e) (w 0x4dc3f34d079186 0x3c5634888bc9e27 0x3c5e34a868d1189 0x3c66459897911c1)) (q (w 0x3c6e44c8695114d 0x3c7645f8231123d 0x3c7e45786691261 0x2132790c37119e9) (w 0xa9a791c8450d1a 0x20da792c1df03c2 0x22fa793c8b3011e 0xa3c3fe4d319a62)))) (q (q (q (w 0x39244404f2991c6 0x2e044e34f2b84ea 0x20dc34b883e938f 0x3cb61fa81bc9703) (w 0x3cbe6ba869110f9 0x3cc64608691125d 0x3cce44c86691185 0x200279ac3750745)) (q (w 0x1a3c47e4f378d1e 0x3cde79b880e9e73 0x1fb279dc66711cd 0x75a79ec7f9026e) (w 0xdcc7404f3f8822 0x240c34b88c09e83 0x22a433489289e87 0x228434b88989e8b))) (q (q (w 0x3c64b8f0e9e8f 0x3400489ce9e1f 0xf0c48b4f49801e 0x36d63498db49e97) (w 0x33047a6c9591c99 0x3d461c48e809e9f 0x3d4e14e82a51d79 0x23627aac6671485)) (q (w 0x2044004f3b9e76 0xa3c1374f5791b6 0x3d6648088011eae 0x3d6e47986671251) (w 0x3d764748e890d45 0x3c527afc29d0739 0x2a6c53b4f159e2e 0x356c6b0806e9ec3)))))) (q (q (q (q (q (w 0x1a5445f4f639ce2 0x368415a4f65923e 0x399a644c5ff1912 0x1ebc4974e6786e6) (w 0x3c5c78a89248f5f 0x22ec34a89149e2b 0x3d9e6718c349e2f 0x38ea763c3871d8d)) (q (w 0x3d7a7b4c31d1536 0x5344834f5f870e 0x19944614f6b918a 0x1e946094f6d9176) (w 0xc7471d47a583be 0xad42c385629c77 0xafc1878b6d0646 0x44408c81d296db))) (q (q (w 0x31361c38c4c9edf 0x3dc646282311249 0x9e25ffc1df17fd 0xf4426a42798566) (w 0x340048d089ee7 0x2b1e4a38ac69a13 0x23c793814d11b5 0x3dd673881af0356)) (q (w 0x18ea3e6c7cd1121 0x3dde3278a5f183a 0x236a647c389191d 0x2b1a7bcc8b30d2e) (w 0x19746474f7b8b1a 0x73a32ec3890bda 0x256455c831f0066 0x399c2e683391686)))) (q (q (q (w 0xafc1ad805f0c22 0x385a55cc3771c2e 0xa9a38fc3770e3e 0x37a43114e6784be) (w 0x4bc25482da9bd3 0xb6e085821909a2 0x251c13785770881 0x1ef43d98a2514f2)) (q (w 0x3012254c28f1aae 0x16344ae457785b2 0xb2c6e84f7d8cca 0x2c0c40342cb980a) (w 0xadc54d4f7f8ff2 0x3e0e1328f81980a 0xc4c18881f71535 0x207a7c2c10b0432))) (q (q (w 0x2efa7c3cb9f1286 0x161c2884f898baa 0x181415f87ab04f2 0x314c69e82f08b0f) (w 0x9b2629c7550f5e 0x77456c498d931a 0x34f6002817c95b3 0x23c27c5cc950e21)) (q (w 0x2c6c4804f8d8cce 0x28e60ab8a389f1f 0x732121cabd0485 0x6dc0dd8157005e) (w 0x381255ecdf5022e 0x5b472f4df58122 0xc7c0ec8f689c0b 0x16340838ac683b3))))) (q (q (q (q (w 0x1db43c789d70f12 0x2a461c38a909ed3 0x3e46406808111cd 0x105a727ce4f1015) (w 0x940594417884a 0x3d4e1508f528167 0xd2a1a4c1070691 0x41c1a6434b820e)) (q (w 0xd1e0838346869b 0x25e243bc10710ed 0x41c7234979820e 0x152e2a58e829c8f) (w 0x3c126c6c5471b19 0x78432e4e8386ee 0x2e6e3498b9a8cbb 0x1982731c66f1cc5))) (q (q (w 0x153c737466183be 0x38a61978e289cdf 0xc2a60ac2b31829 0x19a4778430b8b46) (w 0x34e63678d388b47 0x1e522f9c1070be5 0x1a5400f47958cde 0x314e0058c52803f)) (q (w 0x1f22665c6911995 0x7842f847c98a72 0x258e08389628be3 0x3a3a2f1c56d0bc5) (w 0x41c7214e8f8396 0x272608389c89c87 0x38d2587c54d161d 0x1a545814e358586)))) (q (q (q (w 0xa616f80289607 0x1c0a775c1c91dd5 0x15345d64703872e 0x27ce1ca89f2975b) (w 0xe4a60dc6931835 0x6fc77a43938d2e 0x2f460838bd09de3 0x1cda73ac1071ce9)) (q (w 0x7245a84737872a 0x356e2a78d5a96a3 0x24f2653c107194d 0x774123493d872a) (w 0x3b8e2a78ee2848f 0xf02756c68d1d59 0x1b2c6f443c18a8a 0x1b1e3638f2a8a8b))) (q (q (w 0x168a6f4c3971cc5 0xe5c3ca45a3872a 0x151e2a38db48f2b 0x3cc200fc107003d) (w 0x19543e44c5398a6 0x2cd61f58b348f93 0x2c3a6dac56f1d1d 0x19bc3814b0f8cde)) (q (w 0x2eb63378bac8e07 0x306a1c7c66b071d 0xc741394c1b820e 0x1cde336873684e7) (w 0x356a0fec6cd03f9 0x17ac3a04d5b8732 0x398e3468e848e83 0x32d256bc39515ad))))))))) (q (q (q (q (q (q (q (q (w 0x256265acb1d0062 0x2a6c7a64e8584b2 0x20433387fe9d1f 0x162277acf3b1f22) (w 0xe7c448821f0c6a 0x3e344914f0583ba 0xeec7828361003e 0x294c79d8ef50882)) (q (w 0x199c406401f8552 0x3d546ea4f058ffe 0x3d3614789789e57 0x248a7aac8f111e6) (w 0x3d5433389291e9a 0x3bd65298ef51e0a 0x2ed27c6c2550489 0xc745204bb58542))) (q (q (w 0x30ee1428c3a9483 0x2c0c37a81431049 0x35240178a689f27 0x45c0db81bb00b2) (w 0x29a63ad854a805f 0x22ca6a4ce191085 0x201a70cc8bb0786 0x38727cac80f0d1a)) (q (w 0x182c47988d9051e 0x387630288f10bfe 0x912534ca691aad 0x1a5c400471f8e3e) (w 0x8c47c54f978ff2 0x211478488371c5a 0xa3c4034f8b9ce2 0x25e27ccc2311e3a)))) (q (q (q (w 0x249c4908dbd13ee 0x2aea7cdc8c1125e 0x9946134f9d97fe 0x6ec05883a49f3f) (w 0x2c608183211446 0x20627d0c1431059 0x3e7a7d1c8b70a4a 0x2c40224f9f8162)) (q (w 0x31b451181bb004a 0x28a058cbb70206 0x2c47cf4fa580b2 0x34140b081d09f3f) (w 0x34327d3cb7d06b2 0x20b47d4c07d037e 0x39c4426880f120e 0x240c7d488289f57))) (q (q (w 0x28cc73888491016 0xdd43aa86af12ca 0x3ea67cf8e711812 0x3ea47d6cbb518f9) (w 0x3ea6604837106e6 0x355c7d7c60711c9 0xa147ce880b154a 0x3ec64938321074a)) (q (w 0x1d441d884570805 0x17742a282af0e5a 0x332c28484770196 0x20a428e82cd014e) (w 0x2ed47538edd18fa 0x8c411789211f62 0x240c0a68ca70dea 0x2124460892f124e))))) (q (q (q (q (w 0x21d448788f5125a 0xd84142825b11a6 0xba413283a1074a 0x1f543d983211f52) (w 0x39c45dc8a7b128e 0x100e3aa86af1f3e 0x17761b983711ba9 0xdcc396c37118f9)) (q (w 0x3ea64ab89348ea3 0x13dc2798b270aae 0xdcc1b88c7d1c52 0x2c9e20183210742) (w 0x330a7d9c3831ba9 0x3b74295852d19f2 0x3ec403e8f9a9f6b 0x251c3d982651016))) (q (q (w 0x39c45938f310d5e 0x212419083a5050a 0x100e2018fb51f3e 0x319a593c1bf173d) (w 0x3ec62aa8f9b89e6 0x23044058b271051 0x1a041c6802901d2 0x1cb479889651466)) (q (w 0x21245db83a504b6 0x100c19083a10d5e 0x31f2014cf9f1ce2 0x96c014868199ee) (w 0x2edc19083a1074a 0x1a1a014ca8d0806 0xc8c16c82e70616 0x6ec7d281b68617)))) (q (q (q (w 0x1abe228854a8807 0x13cc4f48a150aad 0xa45208e2909ee 0x29041d0838918fa) (w 0x3304726472d8052 0x386c71585ed1d0a 0x155457786b0942b 0x1cb6190872c95df)) (q (w 0xe246e882151a11 0xc8c64d83a506ee 0xa60148a410e5a 0xafc70b82551c75) (w 0x2c9e22881fc8e5b 0x362a660c5d51a71 0x39dc4c288510ad2 0x116c2a548518baa))) (q (q (w 0x258e22d89629a13 0x247a5acc58716b1 0x54a69cc8bf1606 0x130458d849b09fa) (w 0x37320a9c8b5117a 0x130447f8b9708ea 0x2c0c7aa814d0f62 0x3dc4026813502a6)) (q (w 0x27dc519826d0362 0x259403e87d5140e 0x3e2c4a389e50d92 0x309c0fa84d91ce2) (w 0x3a47bf8d391c52 0xc440c082a90582 0x2ed410a838d1826 0x96c142836103be)))))) (q (q (q (q (q (w 0x30241cd8b591e2a 0x30120a9c2650052 0xadc173849f1c02 0x2d6424dc25b1aea) (w 0x9940148c090736 0xb9c700849e89fb 0x8c471b82b7856e 0x362e3888f83192a)) (q (w 0xa141b084fd020e 0xe6c5ac81531e2a 0xa4604825b04ca 0x38743338ada82a7) (w 0x25044e587b3068e 0xaa43058ef50e42 0x2ed410a8f051826 0x13f6529896f04ca))) (q (q (w 0x283c27e82b71e55 0xd8478a815312de 0x30241cd8b5904b6 0x29a20a9c2650052) (w 0x163415bc08108b6 0x22fc3fc88bb1166 0x232227ec8b51186 0x1b403246678dee)) (q (w 0x2e5c05281d10816 0x89c7148c2703ea 0x1bd43888135192a 0x25bc30382650d22) (w 0xb041548bb50c0a 0x23a2036c1070052 0x203c6fd891d056e 0xe341b0806d11f2)))) (q (q (q (w 0x854609825b03be 0x18143038bb509fa 0x30241cd8b5902a6 0x1b614282650052) (w 0x26d42618be70a95 0xf0c4f286c9140e 0x245c47186910102 0x1b449588f31012)) (q (w 0xc4407484fd020e 0x2d641428bb5042a 0x181c1328c090736 0xa40a9860512de) (w 0x96c0a986051f02 0x302401482650736 0xafc1b98e3a80db 0xade19083a482a7))) (q (q (w 0x126c1d2406d80da 0x1b45db8c891812 0x102e19082650052 0x3c541b08d8b0051) (w 0xe9412d8285020e 0x126c2ff896e8937 0x2edc64485fd1812 0x102c132802900da)) (q (w 0x279c308406d8642 0x2ba445b440b84ca 0x16247788b730c72 0x1b747388f8b0a7a) (w 0x309c2798b9709ee 0x20644598e2903ea 0x2ed413288bd0ff2 0x182c69c821f0716))))) (q (q (q (q (w 0xaa41b083770816 0xe841d282151826 0x126e014806d063e 0x2c0c4b68f9311fd) (w 0x2f5431b8a048dbb 0x1554368862f1b92 0x126c36e852f0aae 0xe2c5da840b0c16)) (q (w 0xe9410a8c130552 0xe841b083770052 0x7a205c06d063e 0x1c8439389cb0ec6) (w 0x182c79d8ef508b6 0x102c4b78f5b1e0a 0xe941bb82151826 0x1b418f8bb50742))) (q (q (w 0x9547a7401f8052 0x29041bb8e170746 0xb4423c897e8817 0x1f7c4c98f488937) (w 0x329c31e81350286 0x3acc58182310552 0x3bec6ba8f2b1c6e 0xd841c4838b1d06)) (q (w 0x290400f840b1812 0x23f200fc02900da 0x31d436ec8230286 0x1bd450386b91632) (w 0x6a235cc10713ca 0x27bc47e81bf026e 0x3e5c34b8b81103e 0x1d020d4c6b9036a)))) (q (q (q (w 0x155c57484730c72 0x6a42978f3f0a32 0x7d461384d909ee 0xaa416080e91c52) (w 0x85427e8c130622 0xe941b0838b050a 0x77418f8bb50742 0x18143038ab912de)) (q (w 0x9940368029003e 0x1f7c5b985d08353 0x2a6c3f0863d0d4e 0x30241c48efb12b2) (w 0x2904014801f0352 0x14bc633401f80da 0x2a6c00787e11d56 0x7c5498bb71b42))) (q (q (w 0x7e014806d1482 0x2b1a014ccc11a49 0xdcc4b5406d954a 0x20a20d4c88106e2) (w 0x6d648186a30a4a 0x31f20fac01f1125 0x7d412d8371052e 0x30220fac3210742)) (q (w 0x7d415b44fd86ea 0x18e627b8c9e83eb 0x1ae62ac8dd30265 0xc8437bc7d30741) (w 0x1f861c18c7c8fa7 0x7c0fa87d31101 0x1b6036892683eb 0x37f20fac1f5056d))))))) (q (q (q (q (q (q (w 0x6a65db86030352 0x1cb61d0872d0745 0x1cb40a98b590749 0x144413987aa82a7) (w 0xafc0a98799056a 0xe0c0148e3682a7 0xe841428297052a 0xa547d94029874a)) (q (w 0x9ce1d283a1052e 0xe9215ac3871455 0x54c44083210dee 0x20120a9c1f5003e) (w 0x3af20fac917051e 0xa146928e371982 0xb6a37bc295052e 0xc8419282db89d2))) (q (q (w 0xdc5b7472d82a6 0x42c18882151562 0xb2a01bc3a50642 0x15da165cdd1042a) (w 0xe941d082cb03be 0x3af476786f68597 0xa5c1328d750e02 0x9ec18846f7852a)) (q (w 0x54c1d282cb0216 0x2a8a085c3210e5a 0x1bdc1d2427b805e 0x54c13d82cb8626) (w 0xe3213dc10b0e5a 0x155c12d84e30a7e 0x189422883a10ab2 0x77c7c14311850a)))) (q (q (q (w 0xe841d2825b0622 0x3c544a387b30b1a 0x1bde18986f68623 0x9ec18882cb04a1) (w 0x9ee085872d02a6 0x8c442883691929 0x9441898d248597 0x21a414282cb0623)) (q (w 0x2bdc3ea83a5020e 0x36f438889470f72 0x247445d8915020e 0x1cb478a815304f6) (w 0x30c34f427b8216 0x191470842cb8ce6 0x149434f88fd0ce7 0x32523e9c36b1996))) (q (q (w 0x25ae44088518462 0xe841b083831a4a 0x18843de87d31046 0x175433288bb0596) (w 0x214418842cb850a 0x25aa188c28506d6 0x208c1d0802906c2 0x1f743ed87b90622)) (q (w 0x1b142b182850596 0xe9433289151176 0x54c13d8665123a 0xa6085872d1e2a) (w 0x9ee48b86650ded 0x9ec44080c310a1 0x41c388891f050a 0x3c5448b8665117e))))) (q (q (q (q (w 0x1cb40a98029074a 0x149c34e40298216 0xc8401440c38c8e 0x1a7c3398e088053) (w 0x9ee415836b1996 0x9cc1b0828512d5 0x41c38883a1074a 0x15d469942cb9186)) (q (w 0x18844408adb1cee 0xe1c1d18285052a 0xb2c18e831f1baa 0x1ee457b87d504f6) (w 0x3c540a98dbd128e 0x248c2ea88c3020e 0xe3213dc9311252 0xe841d2825b0626))) (q (q (w 0x39da188c1530597 0x380c31088810ae6 0xc42189c5d5050a 0x176c73b43118642) (w 0x220442887a90f7a 0xe941398361050a 0x24a42ea88c30742 0x2d9442542739262)) (q (w 0xc4a293c07300fa 0x1c844a087a30f66 0x380c440852712f2 0x2f7440683a3050a) (w 0xc7418f8dd5070e 0x248c13d831104e6 0x24c4494891b1186 0x158c78a810b0052)))) (q (q (q (w 0x1562014c72d02a6 0xb6410c410b88e6 0x12045fc4219871a 0x2aa4730855884e7) (w 0x138c5fc427b89ca 0xda188c487184a 0x1824189c1530642 0x1f640be40298052)) (q (w 0xa3c4b14527836e 0x15d618f8bfe8ae7 0x144464b8e7d03b1 0x9e42c381190222) (w 0xafc3068b6d0f4a 0x121c28941118c0a 0xdac09b834883b3 0x42e5b8810a8b0f))) (q (q (w 0x38942c483cd0996 0x96c55d81f7043e 0x96c7d683a1074a 0x182c1d08371074a) (w 0x54c01486050ace 0xe841d2825b0432 0x171a10cc32102a6 0xc841654567826e)) (q (w 0xa40a982190222 0x13f4088c0290c1a 0xa41908f9c8433 0x1f841d042cb8432) (w 0x176c18e8c7c8bb7 0x2f7410c80290aea 0x3e1210cc1110596 0xee2165c3a1070e)))))) (q (q (q (q (q (w 0xc841654575989e 0x44410c81530052 0xb6a014c0290c1a 0xc7467d41118642) (w 0x2304789892082a7 0xc7c56c42199052 0x1e0461a42cb83be 0x1c6400081f285b7)) (q (w 0x60e486e912fe 0x42b4856d1b71 0x9c412782d10412 0x8c44bc8c1b1c8e) (w 0x1bfc4e587a313ee 0xc4a000c14d0df6 0xa430180290bfe 0xe8418f8a148053))) (q (q (w 0xa41bb83a304fa 0x17c303871e83e7 0xafc70b8ab906b6 0x7ce014837703e6) (w 0xe442f88a411e9d 0x7cc1c8840b06ee 0x38aa0f9c02906ee 0x18241bb83a304fa)) (q (w 0x3d3a127c02903e6 0x312c13f82371826 0x182415f8e170ac6 0xddc0f98603049e) (w 0x25ec42241f38052 0x3160628c04849f 0x23f213fc2a91835 0x2bf2168c8bb0d2e)))) (q (q (q (w 0x241448088db051e 0x1ee44b286971f2e 0xc4e72186ff1466 0x7cc4408037003d) (w 0xa5c1d240378642 0x3dec18a81cc8bb7 0x3b5c004800d001e 0x371c6ba81070c12)) (q (w 0x25720e6ca2d1482 0x3d241d28697050a 0x1554228852f0642 0x16340e684d90ab2) (w 0x35d46ea8e5d020e 0x29045168dc71d7a 0xdc0f9802912de 0x35cc1128a9a839b))) (q (q (w 0xf646e783e707d2 0x13b426883050612 0xce42438d1f1c26 0x390441f42259946) (w 0x390437a43099caa 0x263c1b0838b0552 0xbc1d0863d1c22 0x3dec68d83150c8a)) (q (w 0xbe33281071482 0x3d2475981430a8d 0x1554112851d0a82 0x183c71e802f09b2) (w 0x19944b280f918fa 0x3b5c6ba8dd5020e 0x28b46e38e5d1c6e 0x18242b181f31482))))) (q (q (q (q (w 0xbe0148037039a 0xce45168dc71d79 0x18242b1802f124e 0xda017c029006e) (w 0x25e2017c02f0c06 0x427a40378102 0x102a000c08f020e 0xe8c1d08e2b063e)) (q (w 0x2bba0e6ca4106ee 0x1aca0f9c5410716 0xe2c2ab83a30c5e 0x7c08882258a82) (w 0xbc30281cd1102 0x17fc017860d0052 0x5645c6401f805e 0x59c0ac878a805f))) (q (q (w 0x22cc53a88da839b 0x275c34b89ce8673 0xfa629b851687cf 0x102e45f86971201) (w 0x105229bc2dd19cd 0x38622f8ca6d14e6 0x190a317cdf30d22 0x23a2339c0d901b6)) (q (w 0x3c9c04786e98d22 0x151c41d46f79b82 0x33c0964719908a 0x1cb625183b88e3f) (w 0x236a3c5c4630aa5 0x1e9672b883f0a9e 0x153647a854d1091 0x32d23e9c54f11c9)))) (q (q (q (w 0x17ac5ea47d9800e 0x102428c47db8766 0x1d642a78aac8fbb 0x137c60e8c348a9f) (w 0x19445fd475989ce 0x21465b883b88fc3 0x190a4a0c4e909a1 0x2e5a160c2c10916)) (q (w 0x1114289495d991a 0x258e2048512888b 0x21223e9c7d31091 0x24d22a4c9030a92) (w 0x1f7249ac3b7084e 0x5cc28c47dd82da 0x149466544098812 0x25ae46d881b1166))) (q (q (w 0x14b4295899b0771 0x258e4b18b8492f7 0x144a4b5ce8912d5 0x27824bfcb850822) (w 0x1b845c249cf89c6 0x25fc069854e8dc3 0x2f942688c250a2e 0x1014271497f93fa)) (q (w 0x1f4c607895c93df 0x138c2aa495d8aa6 0x1f4c4ae8a0f88c2 0x15522a6c5490a9a) (w 0x3fc2a7495d89ce 0x1842748e1309a2 0x153424385170a26 0x153c4f785528a9f)))))))) (q (q (q (q (q (q (q (w 0x153e2a684870a26 0x153c37089ef0889 0x11162a684870a26 0x155422289ff13f9) (w 0x3094271897e888b 0x11142a6848712aa 0x2702222c4451d86 0x154c222854d89d2)) (q (w 0x11144e087a5141e 0x11144f187d2888b 0x39841dc454f96c6 0x14ac2968b630a9e) (w 0x2c24222454f888a 0x14b45cb854f13fa 0x15262a4854f888a 0x15362ac854f0a99))) (q (q (w 0x120461b85630f01 0x11142a6855102f6 0x153c4e085490f4a 0x11162a787a50c0e) (w 0x12942588c371675 0x153604085728a93 0x2e122a7c16f1719 0x155a2b9c3b70906)) (q (w 0x1f7c1d046e1966e 0x1f4e0878ca88f4b 0x22624bfcd2f09d9 0x270645388170fce) (w 0x11124f7c3e3188d 0x5ac3c44445888e 0x139c2a4444782ce 0x27f61f184cc8a93)))) (q (q (q (w 0x2fe24ffc42d1831 0xb840734a0f894a 0x2cfa098c12d0262 0x2cba170c74104ae) (w 0x19a44534a1598ca 0x205c57088a89457 0x24aa529c8af114e 0x241a534c6cf0d96)) (q (w 0x29b649288e90a8e 0x23fa539cfa1120d 0xb426a4aa39f1e 0x1b3449440318062) (w 0x1b344714ab18d96 0x19a44a3496b92d6 0x25ac44e88e70faa 0x20024b5c4451562))) (q (q (w 0x111453a8ab500fe 0x20ec5bf884495b3 0x2b6419c4ae1907e 0x5342834339888a) (w 0x1fc4074ad9888a 0x2c265b3855895fb 0xc41ec4b3b8a76 0x260608b898109aa)) (q (w 0x2c6a5acc3831dfd 0xdac4e444c7898e 0x2d961fd84450286 0x207c77e85d517c1) (w 0x111455881071202 0x151c19e8b1a96db 0x2bdc07c87d50b7e 0x41c6de8965128e))))) (q (q (q (q (w 0x2dbe22285d50d9a 0x248a325c7bf0c95 0x28ae222801f1456 0x150a263c4c71645) (w 0x29945b885ff141e 0x41c57a8d4c941f 0x2cec5074af5888a 0x55c01880a29703)) (q (w 0xc608281b70376 0x9c25f0cb690a8d 0x11140f7866d0e4a 0x1c06a8bba8e4b) (w 0x2ffe33688a09777 0xbbc3448bbb0ee1 0x2eee25284b10c7e 0x209c41283fb16dd))) (q (q (w 0x260469e83d896df 0x260608b84d514ca 0x2f6c23a833b0a0d 0x256c07484cd0cee) (w 0x1564228898907c6 0x25ac44e8cd7177e 0x238c47088e71eba 0x29ec00f851d1d12)) (q (w 0x271c5588bb91462 0xcee2228107066e 0x19de1b5814315e9 0x33e423981051311) (w 0x2b824b5cb710ab2 0xf8c266847515b2 0x14fc2ac8cf908e6 0x19dc5b7853b12d6)))) (q (q (q (w 0x14745dc8a7b0676 0x2ac419b89c7020e 0x2c8a19dc4451702 0x1dfc1b087b91de6) (w 0x11d422885050ef6 0x14ec29f85750ab2 0x28641fd8bc90dda 0x28ac4bb8f450baa)) (q (w 0x271c28e801f0676 0x11145c08ab1066e 0x36d41fc8b8e8677 0x7f4149858d1352) (w 0x1144400836912b6 0x15641ee846f1546 0x1e8c51886490c8e 0x2db45dc8f8919ae))) (q (q (w 0x41c28e801f1dfa 0x23fc48289011562 0x271c19d88db088a 0x368a19dcb81066e) (w 0x18141fccbf9094a 0x211a376c33b14ca 0x133423a8ad9020a 0x29ec1dc898907c6)) (q (w 0x1dee22281071772 0x14ec3048cf90061 0x122c16240318ab2 0x191c62181d492d7) (w 0x1b545a685df0526 0x163403d861f0c4a 0x20d43f78151029e 0x210c41d8839105e)))))) (q (q (q (q (q (w 0x2b6428385051082 0x11bc1f184cd08ea 0x1dec0188cd707ba 0x29ec3b187b30f8a) (w 0x18145dc8965128e 0x14ec29f855908a2 0x271c083851d0dda 0x2ac400f833b066e)) (q (w 0x27ca018c4451702 0x1cc3048881051e 0x141c42581350372 0x2034266847515b2) (w 0x22b42ac846f07c6 0x29ec66b89291236 0x25dc5dc86ed0062 0x41c28e801f0c0a))) (q (q (w 0x2e045588337138e 0xc02018c4450676 0xfe203dc31903d6 0x1824440414f94ca) (w 0x11444008625051e 0x53c66b855908de 0x241430288fd0b1a 0x2e0448089470f66)) (q (w 0x111419b89c7020e 0xc45c08ab10676 0x241430288fd0cca 0x1a12018c33b0062) (w 0xcee29d853f1b7e 0xfe65fd8c911909 0x335a2efce9d0f61 0x45c4c084d51916)))) (q (q (q (w 0x237c336889c822f 0x1dee06a88788ddb 0x21e62688dc30c86 0x26062ea8c2f0a8d) (w 0x2bd607489890ab1 0x95c1214b4d8362 0x2c6c4e8854696db 0x12c45c4878093a3)) (q (w 0x388c319830696df 0x36925c4c59d079a 0x388a5ddca651776 0x2dbc6d24c058666) (w 0x2e242ac4b6f8062 0x14fc66b833b0aea 0x18345b78b898a76 0x160c31d4b6f8062))) (q (q (w 0x9fc31e4c0f8d0a 0xe4c3c1855b0dca 0x9fe0a683fb0a8e 0x18ec31e832b12d5) (w 0x22021c9c2ef0d12 0x30142ac4c13811e 0xfb46424c0599ae 0x2fec3428a651837)) (q (w 0x2dbc19b8bba983b 0xc60188c050062 0x2dbe48b866d1151 0x2cf61988b3d15d9) (w 0x2e225ddc66d0fed 0x303c2664b898c1a 0x2492602c4a50962 0x309e78f8b7f0c0a))))) (q (q (q (q (w 0xc1e345860d060d 0x17042ad87811b49 0x3dc41fd877f15ee 0x1814539892514da) (w 0x241c47489c70a3a 0x111419b860d1102 0x111400f8c2694db 0x15d449884750d9e)) (q (w 0x29b429d853f1712 0x24ac48381070a3a 0x29b601888e91702 0xfe45c4ca691261) (w 0x1744147863313e6 0x2204308807300ba 0x55c38b8d5500b6 0x4544f588af13aa))) (q (q (w 0x247449589c7022e 0x14ec67c880f1312 0x15641f184cd0916 0x2b6202ec44519ae) (w 0x21340a6807f195e 0x1334074847500ba 0x33e41f18989101e 0x53c29d8cd70ab2)) (q (w 0xcdc4e381070a3a 0xc448388e91702 0xc6274844514da 0x151a02ecc2d1089) (w 0x2b4c58e411794f6 0x111450c8aad1772 0x1ec423a8b1c829f 0xfe622285470a0e)))) (q (q (q (w 0x27ca536c5d50b51 0xcbc2ed4ad38102 0x2e061fd8b8e8bb7 0x2dfa5ffcbff11f9) (w 0x158c3328c3508ea 0x309e4928931123a 0x2092616c66d115d 0x11140838b7f16b6)) (q (w 0x11140838bb914f6 0x27be4f7899a985f 0x211426880e91f0d 0x3954617854708ea) (w 0x25945198bb914f6 0x1114083833712da 0x311e23785589887 0x20fc4008e410ef9))) (q (q (w 0x41c4b28c431466 0x310e222833712da 0x190a625c3cf0e85 0x313e2688d1901aa) (w 0x1762228ad900b9 0x2b6208cc1190f6d 0x9fc42347b78d2e 0x2b6648088e3123e)) (q (w 0x26e463ac9e90061 0x18fc07f82c49913 0x8c45cd4c8d89a2 0x30be6178a2b1737) (w 0x324647386cf11c5 0x325649186cf123d 0x328e48286cf1201 0x18ea654c3b313dd))))))) (q (q (q (q (w 0x18342b18b0712d6 0x141c50c8c0692d7 0x11140838e55185e 0x39040478268980f) (w 0x301c46d883f1dfa 0x111419b896d020e 0x241413f884a84d3 0x9a43678c91192a)) (q (w 0x158c1e684d501d2 0x122c162863d0ab6 0x220456c8c8d08ea 0x1114785833712d6) (w 0x9fe2ba856284d3 0x2b661da83b30c76 0x1e0c37280770691 0x1de28e8e5500ba))) (q (q (w 0x2c1c2ad8b9b1101 0x2e6e22283370c7a 0xd241b087cd00ed 0x1e0c3728b9b0552) (w 0x11d46518e5500ba 0x7c6488c9515b2 0x322463a8ca904d2 0xcdc4b680310a3a)) (q (w 0x1de0188541088a 0x1f4c134c1050a4d 0x9fc6274527866e 0x9b430c843e84ff) (w 0x220411885a9011e 0x29647a283fb0c1a 0x2ee451589771432 0x29ec51289b515ee)))) (q (q (q (w 0x395428387830efe 0x18662228337020e 0x311c62181bf1001 0x236c40f883f1dfa) (w 0x186619b896d0c32 0x28ae42586cf108d 0x423f5caf50fd5 0x38a40068eb3037e)) (q (w 0x10fc6098a2d0e86 0x15642288cf907c6 0x1dfc4da8a2b0fd6 0x3254651805d07f6) (w 0x11d424586191922 0xecc19b896d04fe 0x149c63a8111088a 0x195c32a851d1912))) (q (q (w 0xc42a0803100ee 0x27a429e89ee80bb 0x322c26640778062 0x1a5c72a87968a4f) (w 0xc4a30cc445020e 0xcdc0838801037e 0x111446d808f103e 0x11d430c883f11fa)) (w 0xc4e62389770a4e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2170470394864720200476963125854239),(1,15089733908562725388294),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(12,846851936530965895563809734663),(13,117660227911766),(14,133604085973038),(15,136351723815006),(17,130868802688602808906743815),(20,1135043457821179998),(23,103366643671197),(24,76171292748756839694975035),(25,1094477526137757831),(27,91277847339953085911261201),(32,828755250840305799),(39,139104865894619),(41,990879339733221515),(46,5030639291295021850192386088091707),(54,2765621837830481882688904442939249295274524728),(55,2596450522303779392810512764059670),(59,73450397984372232077697083),(61,767559398716874619215617007638),(82,927837191354318991),(83,12765709898993713274909),(88,16174735519),(89,114910240563337),(97,940873120095352201166554046493),(98,8486331036855090684078),(99,19949416080169151672434694),(102,7969948304130679472264),(124,3514715),(126,10603716638),(131,516155),(133,1080982671650783376),(134,16174530623),(136,14429905052),(137,12617965749),(139,15385066493217537122330),(140,972895730502393991),(152,7969948288735503335560),(157,10671595667),(159,499769),(162,117570471193471488694116358),(167,185595273127204868222878723471680536331562376206204954),(169,12282405021),(186,6973675491067398676618),(187,981871590655615111),(188,981886983952629915),(189,14228791503),(210,2040052),(211,10588710347877613125646),(212,1085468127053725742),(218,7707914878258862014830774034726972),(222,279798327893830694733579763729),(230,6899798441129537486876),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,14905419600110310195234),(235,92918531571846),(236,1094495670428688586),(237,1094506663531421840),(241,23757373539),(249,1139547061408399517),(250,8855473062466562695215),(252,8633923006042299809964),(254,309520677302469797786337919024),(255,819750800968704134),(256,1035927981531660455),(257,1515583),(258,55012618834602977764950150),(267,55919534564749182701256838),(268,777499493317219479498776764447),(274,16980459677),(282,10994736881380184383498),(289,837765199746654367),(290,1053937981860438154),(291,70729023469513376347185294),(295,747786512751789650465547075598),(296,95663820357678),(308,8043748792322502131858),(313,73450730016758360065032392),(314,12550848575),(316,1053945129424298158),(317,1135040711190192284),(318,12550856885),(319,4929204954915668785008088809160886),(328,153824246902122092289668271055942659096593),(343,1378131176279400466),(344,1378133375302656018),(346,11745468573),(347,1499312),(352,1094498968694874259),(354,837769598330101906),(355,1089973376620331187),(356,1089971177462849682),(357,9298244482926673993884),(360,1035947773545898086),(365,9298276039463033086162),(368,42041744294200779458342065081188589723),(373,139104060121269),(374,76473745663680668939780273),(375,136905573990583),(376,1058466323049701515),(380,14832853209),(381,127007955009614),(387,75264192600716640591208646),(388,981871590654828571),(389,9187564020133684224177),(392,73450914547251691101208776),(393,1520415186871674080740130607577385057026978673427634151471),(402,12550865053),(410,136905372663977),(412,2431061650217652661653033646216211310957551638),(413,9187577554024860942493),(419,11585104750433446281258),(420,11585104750433446281242),(421,11585104750433446215706),(422,11585104749883086422042),(427,846779545692659851),(434,1139528366153859158),(445,1139513522210095258),(455,108202698242195238399959087),(456,132503769112745),(457,75264635376617605148893370),(472,14794739153262386675778),(479,12550840490),(480,465523393786755840861655188370248951742470),(483,10671538191),(493,1035947225669755014),(499,8043618165941666365563),(500,1139531116342124698),(505,16175038609),(508,470989680098535128723363267308084989124634),(513,7600842272124739649670),(516,990912328303599755),(517,1080983769819603056),(519,990912328639307915),(523,128657693171867),(527,13355992207350704087117),(538,10671472663),(546,95),(547,8855279415932480438384),(548,118761685926095),(549,15638134985),(550,16980336856),(565,16711909521),(573,1522263958689046546),(574,1522266157712302098),(580,8080646800015084404883),(586,4908912642396202648349303235002568),(589,2028466291749515992488444611100712),(591,103916131229862),(596,1427413769278472365133233376132437746793979918),(597,121510330286216),(599,12550865077),(611,114861530230040104836759632),(617,74055672591451736891768982),(624,136903762043084),(625,14564384972),(630,1094495120471548102),(634,86441553765684210439553055),(638,12550856861),(646,9335174031210683580598),(648,9298276039463032750258),(660,247616118703174372530829410332),(665,1139531116543705242),(667,139102986346675),(674,61147023406922231373257586619848196130),(675,12765628834750780792858),(676,75264487703579776154984648),(677,12322888959833724805134),(678,37783101309046414865981457),(679,120409141239967),(686,23757406307),(687,136355885244595),(689,15705358563),(690,16242229475),(691,2292107900897335353240596280221713),(693,13872528070710259392600),(697,8966171583096624423118),(698,8523368657785053659340),(699,69520208325863988654358696),(707,94905289075238411090255901),(713,963867638647095382),(716,13282196222757367775272),(717,1121528813870317752),(721,11437526291494759424041),(723,1121530462063894697),(724,109411771653779054783848495),(725,74962293209714411527602344),(726,1117024664621293736),(738,139104597409979),(739,279798327746256742143903350801),(743,604188190085763263703031169171),(747,122406174417886809864421391),(748,136905372565705),(749,1433769),(750,1116996623987441784),(751,70728027219216661935603818),(753,277331515939597768003812868140),(754,16617195862012035563948715911860674566),(755,16980582545),(756,16443211957),(759,136903761993935),(760,70729687633364822512582806),(761,32340979549718945017839630),(762,1121529914053157077),(764,1135037413930541228),(765,2028466291749516073564784185065478),(779,1139528365952344150),(788,1121530463808848081),(791,76170813065839330475040839),(796,14832836811),(805,1801505829498290228),(806,1675407238955171892),(814,1139547061408850093),(816,1135044011537260713),(819,12618536781615085412374),(825,133605830647955),(827,4928942484120846370356042750451741),(828,2203913),(829,138554170359931),(832,133052451061917),(850,16980345013),(855,12323366350190788861966),(860,7969822194542872494214),(863,304559849242337851056201089046),(865,466993),(867,12215238719),(868,15643415502336132104254),(872,1802441),(873,16980336841),(874,14942159955973048975366),(875,139104060407869),(876,14315123789751604543522),(877,15089887040847405711394),(878,8486484144393913065499),(879,9335169527061367455961),(880,14698545352),(881,10588710347877613092878),(882,3547451),(883,6715263404610951700495),(884,1135020364050055227),(886,1035941176207663182),(888,8043744286519219970071),(889,3514641),(890,316949526648410569313740013594),(891,76169927532036406706036751),(892,3514653),(896,1135006074023149614),(897,26296202859679909463449626),(900,3318049),(901,3350817),(902,14647165183078376472610),(903,14794739135668052885538),(904,15938563407515484930110),(905,3187043),(906,11031603344631304355874),(907,96217939001483),(908,856725236946700783730016108570),(909,14647165200672710262850),(911,972862741730713736),(914,316949526094864129164793167886),(916,2596428235151315378489095767769102),(917,3186995),(918,119311173255368),(919,846779546028187787),(920,1906700021514556485133593624100878),(921,69290938346567771454956415572857290778),(922,1094495120471548054),(923,31435871654542306642878486),(924,86744781268204455561838614),(925,3547447),(927,3350841),(928,626468692609219500911581560987),(929,118211191816327),(932,108203214751035348977377327),(933,80273610948675),(934,3285347),(935,16617114724944771795730637837180223498),(936,133053592068264),(937,3318099),(938,138554707230843),(939,15052993570294320398402),(940,76171292771274837966119063),(941,3023183),(944,11693407055852025952916019509374313392929077739551),(945,3514703),(949,3187027),(950,1035908187906162790),(952,837771247731761298),(953,2040028),(955,3514711),(957,102266997989527),(958,86441110967250403264249873),(960,133605831188693),(962,136904768676024),(963,133050705985670),(964,1080944184179867760),(965,120960776265929),(966,16712098005),(967,1116972981198831736),(970,11437373169657520209951),(971,2596450522303779527950940601040922),(972,1859759),(976,3383659),(977,3416427),(978,136355885326520),(981,1094477526137757862),(982,10671497351),(983,138554707361915),(984,1053922586415644778),(987,12765561280206010277919),(988,3481969),(989,198094285153421644000561152017),(992,108202661326189092844003375),(993,139100771786924),(995,3449209),(996,9335147007963584700620),(998,9335151511563211866289),(1000,10551929453568162258970),(1001,1094493471136538771),(1003,13577366650333038239821),(1004,8929206034601757237383),(1005,139104597401805),(1006,990912328303370379),(1007,136355885326525),(1008,75264598469620857803808968),(1009,13872496542763753201752),(1010,981886983818403975),(1011,94905289007684416478355482),(1012,38690127629586719383674911),(1017,66800715536541482602315915),(1018,599233709292125307270466224332),(1033,122408203798455938494070850),(1034,120960977551443),(1048,27112849507),(1049,1121529913650340019),(1063,1121529912576630989),(1064,14497251528),(1066,103916264439862),(1068,842274847292006575),(1069,100949254004974105169363023),(1071,12507189738243388162054),(1072,1135007169910759478),(1073,1094498968963555482),(1075,87421577486478),(1077,2028466291749552967052931537059858),(1079,2535600816102142132265419658395682),(1081,2842959),(1083,11585118278274758623261),(1084,616567590146562182669951115450),(1086,1135006073687965820),(1088,102266259095598),(1090,8966104026902922125513),(1092,981884786002575423),(1093,121510531891336),(1094,2039984),(1095,14832836817),(1096,9335151511563211866284),(1098,9298280542512569057464),(1099,2535600817311215543840439949131810),(1142,126456051982423),(1177,1612353544764842019),(1178,8929291605748087439565),(1179,1139544312226996437),(1180,91276186993368266130579473),(1181,7600878300365559554063),(1182,292170473846255545673081602062),(1183,2393581855891491147619543585964046),(1184,14430126230),(1185,10551947470165694996502),(1186,8486484160886587252763),(1187,15237587132714521968702),(1188,2596450523211359444465491267534904),(1189,1085466478122467475),(1190,36574286196931022469922886),(1191,708130115142863273691581767702),(1192,3481959),(1193,16712007896),(1194,1058466873409683663),(1195,119311240405195),(1196,98967590625448),(1197,309520677302469803284835729470),(1198,16711909591),(1199,3547423),(1200,91277699689437103546294314),(1201,8634067138824709456011),(1202,15790989454925808517182),(1203,76473745663672971553325268),(1204,10671472775),(1205,604188190048851765555887505583),(1206,128657491705979),(1207,136354878636151),(1208,10551947470165694996494),(1209,1139539913106481325),(1210,136353804632183),(1211,136354878374007),(1212,11142315338119512449038),(1213,14832853200),(1214,1094477525801844870),(1215,73450766923757856256327884),(1216,21270183535851543029111614094478794778),(1217,1135043461982617785),(1218,13577348635934796931113),(1219,102816753746044),(1220,118211527385238),(1221,102266796490815),(1222,1906700021816972425492386522808334),(1223,810742502202261534),(1224,9335151508261589835914),(1225,14765744282),(1226,1139547611231568050),(1227,139104597270716),(1228,16711319688),(1229,1704137),(1230,16174743727),(1231,16175005903),(1232,14429708430),(1233,14429708442),(1234,8929070911221921120426),(1235,87421509877814),(1236,539769061058762446553242501160),(1237,113811198828698),(1238,963850593868234838),(1239,6715330993791345016878),(1240,65893098771575330949005467),(1241,55011991514685236757053486),(1242,3481935),(1243,133056612221051),(1244,16175005897),(1245,1906744597028558015456429025345550),(1246,3449143),(1247,127243796225295083005853718),(1248,6369256027706776000641441565368346),(1249,1085466478122352670),(1250,3383643),(1251,138553096355963),(1252,232760536037143348928926007322),(1253,3416379),(1254,2580767),(1255,139102651015372),(1256,309519165923766794971609792538),(1257,2535581007247460636867287574519822),(1258,1134987379708313724),(1259,837749804301860922),(1260,1135009373028253852),(1261,1507501),(1262,136905573990569),(1263,139103053684943),(1264,16980312271),(1265,121510733422799),(1266,15495841549746455691326),(1267,2072783),(1268,16980353224),(1269,138554573168849),(1270,16980345005),(1272,16711811276),(1273,316949526095008244352936173582),(1274,16980336794),(1275,3481903),(1276,113261912113215),(1277,8855419025868774957083),(1278,972895731106586825),(1279,9335174031209676808397),(1280,118211594494102),(1281,8117553800061837263057),(1282,1139531116812337362),(1283,3449175),(1284,2810143),(1285,19608019702233996015977962838052519958),(1286,3383639),(1287,623994625734906224017009131676),(1288,65893357062023359596052636),(1289,1139544860908986573),(1290,9187568549024495247574),(1291,10671513742),(1292,1117005969500332110),(1293,963870386419589150),(1294,819735405792378934),(1295,8486470664938361307336),(1296,579421829565624924151323582526),(1297,12282224776),(1298,3547439),(1299,2810191),(1300,626471413208682846405227020459),(1301,1117024659587473438),(1302,16979976365),(1303,139103053766856),(1304,3416445),(1305,3514655),(1306,7896057741189812011054),(1307,1053962723153666195),(1308,113810125070475),(1309,113812004135051),(1310,100063880265782),(1311,103916399698044),(1312,16980041909),(1313,963869287847886934),(1314,139103052709966),(1315,64684431147823790921138262),(1316,102266796662930),(1317,14315123807345938333762),(1318,195616893917576365164294520846),(1319,1139542659670909103),(1320,9003105606939157643476),(1321,41875550224940676663520618621694238746),(1322,119311374401655),(1323,14564114551),(1325,10671571091),(1326,12550660243),(1327,1139547611231617208),(1328,102816686686381),(1329,139100771729562),(1330,1135028616763613340),(1331,716150965162065966),(1332,138554572284025),(1333,842260551895662682),(1334,896306371543924372040243961903),(1335,842269348257251467),(1336,14698143891),(1337,9298140883638609731611),(1338,2596440611529799511630939739643926),(1339,1139547611231699122),(1340,3383631),(1341,3416411),(1342,1134993976173994014),(1343,15532689992000989610022),(1344,139104395960529),(1345,1139547611231748312),(1346,10671472667),(1347,139104060407995),(1348,9187528005075795230806),(1349,2941271),(1350,2039991),(1351,6715263390866586460175),(1352,16174653597),(1353,16980517037),(1354,954867036932235413),(1355,121508719665298),(1356,124523824063859528122957904),(1357,98968060395688),(1358,129205167038618),(1359,108203325499062034197168166),(1360,10670530575),(1361,940906974040123966614305194044),(1362,1117025763930808425),(1363,6715398548333900587023),(1364,138553096478876),(1365,121508115734677),(1366,927821796849270862),(1367,232747236229651964539936358414),(1368,136355549028477),(1369,8486340030308973068315),(1370,2596450522303779392810512764026894),(1371,136901815558313),(1372,626471110977417104378448765102),(1373,1080965077316993168),(1374,968375087236636829),(1375,8486484158686758821927),(1376,986406530055766216),(1377,103366643761203),(1378,9298010295746184970396),(1379,2596450523211359390422295739088952),(1380,102816753819802),(1381,109412288162616967747461162),(1382,2028404384168011861222355525255174),(1383,91277847263391892178780174),(1384,6899911031670782967944),(1385,2596450517770307645829492548952081),(1386,14351864145614343323654),(1387,2089320948200596116642836349575182),(1389,9150639005139001606187),(1390,990912328639144095),(1391,108211921681796534557524006),(1392,38884340952081438824938186333533749278),(1393,113810125013127),(1394,13613976375965979557902),(1395,930969599633477187580793126968),(1396,1139531116342493384),(1397,136904030412957),(1398,16711549097),(1399,9335169527060293451956),(1400,121510599254173),(1401,927828394320977935),(1403,3481963),(1404,32644945066126123295170586),(1405,86868532969502),(1406,9297807599670978142223),(1407,120410617782426),(1408,139102986403949),(1409,316948317316762585062955171887),(1410,127246046980276953306030118),(1411,134156727500975),(1412,16175005908),(1413,14698610895),(1414,132505916866767),(1415,26296202859679909463449614),(1416,2028466291749516073565333873770506),(1417,13892837511),(1418,139104597278907),(1419,1441855),(1420,8043708243427744768027),(1421,14020088508102268911676),(1422,118211594018951),(1423,118211393167510),(1424,1094495120404332698),(1425,13577366650333239574576),(1426,3449191),(1427,517496719707092479053071368240),(1428,118211594215559),(1429,995413729243398294),(1430,968389382498336903),(1431,16711885004),(1432,16174768301),(1433,121510196502728),(1434,1135044011537080521),(1435,14832853192),(1436,136904768684149),(1437,132505983975581),(1438,16711876777),(1439,1090000867967975594),(1440,15680281961188467228714),(1441,1094498968359362743),(1442,1040455772025438313),(1443,1482928),(1444,131953543463056),(1445,8670992143371883397274),(1446,5801304001728527844304071583547406),(1447,2028466291749516060052333485178886),(1448,2028404386284037923462673126735878),(1449,1135043461982617789),(1450,842273746773524627),(1451,779209057533853835),(1452,16711590045),(1453,104575551798932480008347677),(1454,1745107),(1455,1761430),(1456,1802455),(1457,1761488),(1458,309517351981630540618521722909),(1459,16174973137),(1460,2842911),(1461,87421510361227),(1462,851282595832750239),(1463,1080990366620901488),(1464,1769677),(1465,14765686987),(1466,626470204061646434574234353836),(1467,14765629585),(1468,1094477526070542490),(1469,9335151511563212128460),(1470,102815948423322),(1471,316948317316753594907674402878),(1472,109412398870107956041179215),(1473,136903627784342),(1474,8634067138824709456076),(1475,539798683541831705747122258066),(1476,1135043461646393468),(1477,986391685037965471),(1478,103366643671194),(1479,13356005721448725102666),(1480,8633918497494601515146),(1481,1053958323832209555),(1482,120960976576587),(1483,1777868),(1484,104576031414278396255133725),(1486,134702725243050),(1487,86441664356061815668711446),(1488,8966158069548157419667),(1489,900821639964467334),(1490,1099011914909311159),(1491,120407194837134),(1492,1121524962492252266),(1493,12349415561),(1494,26599578080272879938953242),(1495,12349415569),(1496,116009685147786),(1497,16980050077),(1498,12282306705),(1499,16174735529),(1500,15348267597156779278398),(1501,819734305005428752),(1502,14056995511997110665278),(1503,2596457951153826611658494940250174),(1504,124524082349806706056069180),(1505,139104530301141),(1506,9150639029324163661929),(1507,1099011912359174291),(1508,316950432973840415854866948125),(1509,16443474133),(1510,1769553),(1511,10551929453568162258958),(1512,316949526648410568763380154394),(1513,13758603409),(1514,139104597409992),(1515,102266258841655),(1516,1053937981860438159),(1517,2596450522303779392823708514402326),(1518,11611119761),(1519,16980312264),(1520,10588913034053053702170),(1521,1802329),(1522,118761685926023),(1523,729169),(1524,1441849),(1525,15637807273),(1526,16174776489),(1527,1540153),(1528,12617908281),(1529,1745104),(1530,8633918497494601556122),(1531,1802321),(1532,8486475169637500305608),(1533,9187577558973267239112),(1534,136903963369680),(1535,1035947773277429850),(1536,72542375296441073282678928),(1537,9335169527061367455956),(1538,75264598429083513422274773),(1540,1540279),(1541,104576695564619044209549341),(1542,896342341883292443312474710090),(1543,75264635376620353927921863),(1544,13208413754460270772294),(1546,8966135536155247419546),(1547,828759649557856404),(1548,1139547611231781084),(1549,136904835670173),(1550,5111783788013115535808792291377367),(1551,936828446616682631),(1552,8117544760973053870220),(1553,1704025),(1554,129207314825421),(1555,2810231495502891112119826162936090583573848126),(1556,16711803037),(1557,10671538203),(1558,1135007169977966695),(1560,118761685926047),(1561,940873120095352198418110701660),(1562,9298276039463033012434),(1563,1040450275608510671),(1564,601707171482019217629267410998),(1565,16979828785),(1566,8929206035155875692742),(1567,73148682903179255057121453),(1568,16174776465),(1570,16175038679),(1571,14497161361),(1572,1139544311555875029),(1573,118211191840903),(1574,103915124400267),(1575,73450582442805770187129014),(1576,8966104026352293486731),(1577,1135040161366761595),(1578,76473192009122789901680778),(1579,139100771664026),(1580,76473524199153047258488986),(1581,1089975025887764626),(1582,8929066404872709161106),(1583,7896048723000072126550),(1584,1058449279075721355),(1585,139104597278893),(1586,1090000317138518221),(1587,16175038676),(1588,810742502202146832),(1589,6715331000391569465398),(1590,1974473),(1591,16174997705),(1592,16980074672),(1593,9335169527061300281544),(1595,70729097265498520244568235),(1596,130306826453197),(1597,9335174031209609765079),(1598,133052987965608),(1599,114856106900799831187226684),(1600,1094478076094898330),(1601,1121529911972421813),(1602,16711811229),(1603,16711811273),(1607,139104597401773),(1608,1117024662808698958),(1609,846779544618852499),(1610,1117024664687747178),(1611,124806650757288),(1612,968389380350853254),(1613,16711647415),(1614,2039996),(1615,121510599155912),(1616,2596440611529836535731724501770269),(1617,1117024663614005338),(1618,1094495119531794579),(1619,316949526648410569313739948058),(1620,14430052511),(1621,851282596369686674),(1622,1094477525197996179),(1624,981886983952621703),(1625,7379494858986439647366),(1627,9335169527061703000269),(1628,136904701575337),(1629,995413179554291858),(1630,626472622208523650349258932396),(1631,8965964399367460831366),(1632,111225787635561995961163824),(1633,1704140),(1634,16980336848),(1635,1058448728716075162),(1636,94018647244934),(1637,114852675792881974466011165),(1638,139104932831449),(1639,16980582608),(1640,1058448728715903115),(1641,2974031),(1642,837769594638655542),(1643,14832697501),(1644,102816485294234),(1645,819754099772031030),(1646,139104060350652),(1647,129204830912566),(1648,127005807689782),(1649,133605831155925),(1650,981904030141407378),(1652,120960977551507),(1653,1035947225669755031),(1654,6899902026121131114550),(1655,14765645969),(1656,1441961),(1657,1384593),(1658,1540277),(1659,1482909),(1660,14228791441),(1661,12349513885),(1662,851280396406726710),(1663,139102986313901),(1664,1121529913046163637),(1665,851283146125410358),(1666,103366643761299),(1667,6369300612288459218998474782474287),(1668,100949475365900790123339790),(1669,12416548918),(1670,86441553689108172293513230),(1671,1139531116342476954),(1672,1103514961828012178),(1673,14497022088),(1674,15975159617400802197518),(1675,98416425255046),(1676,8966135548799832473746),(1678,73450730012249808406995078),(1679,1094498968963571890),(1680,1094498968963571893),(1681,73450582456316567458594962),(1683,950361788171845811),(1684,12617916585),(1685,8855283929428987838608),(1686,995405479415865374),(1688,8855274904080005603375),(1689,2596450522303779392819309930954790),(1690,128107534688406),(1691,1135039059975954544),(1693,96217938968721),(1695,121510062317725),(1696,121510532079773),(1697,14497251535),(1698,119310971920584),(1699,98416962224275),(1700,8486430102296889712670),(1701,1139531665762648237),(1703,14832836765),(1704,1802447),(1705,6863008500583537827867),(1706,87421711663243),(1707,111225898279992691517685777),(1708,9298276039463032791218),(1709,316949526648343008170691780630),(1710,12617969311018801094687),(1711,129207314784410),(1712,7600896314770914394139),(1713,13577366650333306880080),(1714,16712106219),(1715,6774919088359350094984720541106190),(1716,12359850011322946732070),(1717,133052786663440),(1718,16980582641),(1719,98967926202503),(1720,1089970077749862546),(1721,810746351097077906),(1722,837768498281513018),(1723,6863008549519725232191),(1724,986391134678106271),(1725,102816753819818),(1726,71333560152741101678542877),(1727,11745353863),(1728,981886985562701887),(1729,76473487157030168680571050),(1730,134705611301043),(1731,139104060244156),(1732,1080994218401956011),(1734,12322906976431257542726),(1735,6774904225824438227951665614864398),(1736,118208171581587),(1737,112712559599764),(1738,788217355763310608),(1739,8634062630277010899082),(1740,136901614207111),(1741,986391685037899935),(1742,1139547610761617589),(1743,103366643671179),(1744,1974499),(1746,1135026967362044060),(1747,963870387493060671),(1748,1139547611231781052),(1749,7600878270131204579382),(1750,8633918501343362138284),(1751,1139547611097538781),(1752,132505916866772),(1753,8043492043707663343646),(1754,37783396502000237560561704),(1755,1117024664621359272),(1756,13355929156955920621615),(1757,1135039063197180016),(1758,15643401989337891192891),(1760,1135009371282956318),(1762,136904768684215),(1763,12282355881),(1764,1080981022584717456),(1765,9298212923638247186507),(1767,139100570378413),(1770,1116991675178483832),(1771,972869888153559174),(1772,16711639197),(1773,1085467577835462710),(1774,819754100107386934),(1775,14698127514),(1776,120960843440335),(1777,14430109900),(1778,7822360836893427728552),(1779,972878686729773192),(1780,11437373169657520111647),(1781,121510733488343),(1782,87421308977206),(1783,1089984369185923153),(1784,1117027411990913211),(1785,9298194954321929101383),(1786,120407194738827),(1787,75264635363083714307678358),(1788,761937),(1789,9298276032309361516649),(1791,100617193595039),(1794,8966104026349407748235),(1795,120408268595339),(1797,1089990967061094493),(1798,65893947393870761792094364),(1799,930969599633477189230731780152),(1800,1099011914909573335),(1801,1094495120471548039),(1802,12215107647),(1803,1094478076094898346),(1805,9335169527061367193780),(1807,170161290407195015609613930756355599433762),(1808,127004197077022),(1809,136903225057464),(1811,842270998262898835),(1812,1769641),(1813,626472622208523650349258932401),(1814,8855148803289835233310),(1815,1121530463204958380),(1816,1121521114201555112),(1817,1094495120404078731),(1818,9003105611335123452051),(1819,1053941280395296874),(1820,1080992568060108912),(1822,927840490828922958),(1823,8486430115490425069607),(1824,981870484633411611),(1826,1139547611231748280),(1828,102266795712559),(1829,16712081577),(1830,139100771729578),(1831,1089984369185382415),(1832,133056343490679),(1833,8633913996085943459883),(1834,711654509138894875),(1836,6862891406993494630427),(1837,1094478076094881946),(1838,1035926881885814886),(1839,1094495120403939478),(1840,1094495120404390089),(1841,2535593388461832583465130476830737),(1842,1139544311555645621),(1843,8855504605810728960144),(1844,767558489956276409755230191635),(1845,1135039062123438192),(1846,118208976838794),(1847,23878056036510077672480790),(1848,10603716655),(1849,133055269232695),(1850,747786514375139103323181146126),(1851,109412398870107956040917039),(1852,121510598197276),(1853,12617900177),(1855,1099011913835569335),(1856,12617883793),(1857,1139539361270136955),(1858,130304208887976),(1859,7895918079570966880271),(1860,8855491110951476633678),(1861,69521278372144197561409710),(1862,27112816739),(1863,1139513522142937256),(1864,123617129618052973334986786),(1865,126458199982199),(1866,12766061180315008196639),(1867,517290344804090521748420257033196610723888),(1868,96217939001489),(1869,309520677302469799986300674090),(1871,136904030511321),(1872,16712106168),(1873,14497210513),(1874,118761282838673),(1875,1286289),(1876,87421711704206),(1877,8966135553199758000274),(1878,517286689427102108695301729244003095109658),(1879,117659556741206),(1880,963874235381686358),(1881,810742502202245148),(1882,963872037163860054),(1883,117659556618326),(1884,1117019162029252638),(1885,117659489140822),(1886,1080962878159519856),(1887,9003105606937009922230),(1888,117659489509462),(1890,122407096840672632358789126),(1891,797232252337733780),(1892,9335016333745469399057),(1893,1802444),(1894,963867638781313110),(1896,136905506881717),(1897,98967926169768),(1898,963873686364217430),(1900,133056611958907),(1901,16712081628),(1902,1802385),(1903,1139547611231649980),(1904,2072757),(1905,2596450522303225990488301477511185),(1906,113643491687329515422146616),(1907,6862999540671202861114),(1908,127007955222614),(1909,247607957310063223079140941863),(1910,132505513279574),(1911,109420847456375717147140143),(1912,279806791001833873330267201553),(1913,1540145),(1915,73450582451812417672675496),(1916,1053955574985613390),(1917,139103456174248),(1918,1117012566570098778),(1919,16711647413),(1920,9187442422393251102806),(1921,9335174025712857014461),(1923,1117021362931589240),(1924,1053944577990287390),(1925,1139544862251368629),(1926,1117021365079072888),(1927,8966099522201434030248),(1928,1094498966950027442),(1930,138554170097787),(1931,1053968769125146726),(1932,6125867118507732276264404146053134),(1933,1053944579600900150),(1934,8855491099955487432747),(1935,1135043457754038391),(1936,1532085),(1937,1135035759562022942),(1938,1080963428250927248),(1939,7600896314764337471503),(1940,8855364976073895190575),(1942,502637811019133309300502642705),(1943,9297996781647895527547),(1944,138554706968699),(1945,1116994974384054330),(1946,12550799517),(1947,1135026962529476624),(1948,1035947769452257382),(1950,6862891436128740794384),(1952,12550774929),(1953,133055538217083),(1954,1117024661198004336),(1955,981886985562972214),(1956,981883686357368922),(1957,8855473044873370263623),(1958,91278068826982759924899854),(1960,16979959953),(1961,98967925956720),(1963,8043708236831480209423),(1964,6125881977415719326687508350492710),(1965,1117024663345487984),(1966,63143441561285572801942744025963020348),(1967,101166680875153),(1968,76473745663672969002844328),(1969,2297229951785060651394780531637597847505068054),(1970,1080992565912625264),(1971,9298276039463033053394),(1972,22655951781143503986672998961369276888575822725176),(1973,9298140900131283918875),(1974,1117019163908300858),(1975,1022435325195247754),(1976,9298212957725321977899),(1977,1040450275608486038),(1978,47524322924691855586246767918727815190),(1979,76473745663672971553079447),(1980,981897980947685454),(1981,21270122686147456458421375718314721336),(1982,2596450523211174918477958479331376),(1987,708167594684214036332414230550),(1988,21270183535852147602728915695626321982),(1990,1053939631262097546),(1992,9150512881256066572303),(1994,1135035758622498832),(1995,981886983012835344),(1996,594281947880267333963476230187),(1997,16175038681),(2001,8043618171438351753274),(2003,6936818039964275286150),(2004,73148129640485127041220817),(2005,708177872841365309530366246959),(2007,16242270286),(2008,1974492),(2010,1794193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574514 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149e48d86cf122d 0x15e40f7861b1151 0x2c944da84410afe 0x156c0d886fd0dfe) (w 0x133462780e90776 0x111419b810709a2 0x1e0c4af8b4c8c33 0x149c30c84750f6e)) (q (w 0x32446518a2b1caa 0x25dc6238af30626 0x14744f480770c0a 0xcdc3048881020e) (w 0x1114018805d0bfa 0xb143b88de680bb 0xc42a0805c80ef 0x1742a0811080bb))) (q (q (w 0x39541a4405d8062 0x129426641118d2e 0x10c42ce85830772 0x3bec6478da90ac6) (w 0x27741c9832b192e 0x1743278a5f0d0a 0x27a202ec031066e 0xc402e831389ca)) (q (w 0x158c7bb8df68063 0x3c2c4b5860d0646 0x2e0202ec64f1ada 0x2dfc41243938ab6) (w 0xfe40a745839036 0x6dc0dd8a7b026a 0x9d43ac8bb914de 0x30d4245867b1b4a)))) (q (q (q (w 0x2ef47ae414f888a 0x30321fcc4451432 0x3e245bf87a30c8a 0x287a30cc3fb1772) (w 0x158c3ac461b894a 0x20dc50781b70bfe 0x29ec2a38b99026a 0x14743018bd71772)) (q (w 0x22f445988b70cf6 0x1d6622280311032 0xe4e23a83930c75 0x76a30cc4450c31) (w 0x27641d283a10532 0x22fc30c8bd70406 0xa444c86690eb2 0x22f446288c30d96))) (q (q (w 0xc428e88b71166 0x160a0edc4450cf6 0x2b845dc8a7b014e 0x2fac3184583888a) (w 0x13a46d245ab8b56 0x17fc3dbc61b0eb3 0x161416d47eb94ca 0xb6e25284df099a)) (q (w 0x1d6226fcab11711 0xa40a7475985b6 0x38542c1414f888a 0x22bc1cb8c268b07) (w 0x53c2c188e9109a 0x25dc3088c3508ea 0x1d6401485630c36 0x299428e87eb09be))))) (q (q (q (q (w 0x53e22281db0cf6 0x26a42ca845712b5 0x191c4c28aa306de 0x10643d987d50c92) (w 0x150c2ea89471f12 0xb6c480801d1112 0x299428e85ff0c1a 0x3bf447f881f0cf6)) (q (w 0x241c48286cb0052 0x53c46d87b7088a 0x18143db401d94ca 0x1f8200eca65003a) (w 0x1fac6d284e7180a 0x7600e84e714ca 0x53e40281ef0fed 0x76e15d82371535))) (q (q (w 0xd6a16dc72f197d 0x6b20edc35d03b6 0x2e422c1c44517c2 0x139c59d475992fa) (w 0x80c55e8e488f6f 0x30d423a8b7f021a 0x17fc2b18f6d0f02 0x231444088c30d96)) (q (w 0xc428e88b3117a 0x436222801d0c06 0x18b61d1862d16c5 0x18b2017c375005d) (w 0x74086862d86ea 0x1fae2738b08821b 0x43600e87b70219 0xc4086862d116d)))) (q (q (q (w 0xf34183410d803a 0x15d43198cd70b3a 0x14ec29f84e70676 0x238474485bc860f) (w 0x73c1ac433b91d2 0xb6c2dec97d02ba 0x5842de42db8e5e 0x392433486188b7b)) (q (w 0x22fc46188811132 0x137c45988bd118a 0x8e40064619888a 0x16f43ac835d1592) (w 0xdd41d183a10436 0xf5429f87428473 0x7c30686190472 0xc422284df0a3a))) (q (q (w 0x8e6086867b003a 0x156477e8285164d 0x2bc400f82750746 0x24042dec44506ea) (w 0x8e448388b711fe 0x43400e803109be 0x156211cc01d060e 0x1ee430f845115e2)) (q (w 0x17542c685050efe 0x22fc46188bb07f6 0x147445988bd118a 0x247a30cc44509be) (w 0x1a844368923112e 0x2dfc1ee82070d46 0x288466b8a9b1462 0x9d45dc83f9184e)))))) (q (q (q (q (q (w 0x1f7c2888ba512ee 0x14741b0837906fa 0x30d423a84df0cf6 0xde622285630f02) (w 0x18446ac88591ae5 0x122c1bc83a30742 0x1e0461a84750c32 0x19ec08682390ac6)) (q (w 0x16f21bcc031003a 0x240447f890709be 0x740188379116e 0xc1469a4379821a) (w 0x18f434486850ee2 0x27143ea869d0c8a 0x21e423a848b0a0a 0x111428e84e719ae))) (q (q (w 0x22fc1fd85d50d9a 0x158c45988bd118a 0xdf611e81ce860b 0xe8c3088d6f05b5) (w 0x4341828d0106ea 0xde4018801d0cf6 0x22da086c2390ac6 0xc41bc810d1bb2)) (q (w 0x8e6304810d803a 0x1fe46988ad31175 0x311c4dc86051132 0x745788cd7003e) (w 0x1b2c4e388b3021a 0x220401888c51186 0x3e9a16dc239088a 0x26246f28c4b1cda)))) (q (q (q (w 0x31841d085590436 0x2bc466b83750746 0x14ec11c82db021a 0x39fa16dc01d0a7e) (w 0x2b4a182c4a50962 0x35d415a88811a62 0x388c36686530662 0x32143fc88bf183a)) (q (w 0x22ec44c8c470fd6 0xc445988c5138e 0x139c66b83070a76 0xd621bcc445003a) (w 0x97c12a85d11b0a 0x321460e8de50826 0x1fac59e8c610746 0x4341bc823906ea))) (q (q (w 0x74183853f0a76 0x3712086c2db09ce 0x139c66b810d1836 0x22a200ec2db003a) (w 0x2c5a086c91703de 0x16345bf8d57050a 0x180c45d88bf0d9e 0x8e644c86690c1a)) (q (w 0x22040408bcd087d 0x230a16dc4450ff2 0x1fe416d805d0472 0x1dfc3dc89b5188e) (w 0x25b423a83fb0a0a 0x22dc28e827f117a 0xc4c4f485390a7a 0x2b946ab405d888a))))) (q (q (q (q (w 0x22fc69886cf0b1a 0x1fe404088c30bfa 0x182444080311166 0x323c7184239888a) (w 0x193c2868a5f0b4e 0x181445d81ef0472 0x1824623888117ae 0x744f4831300ba)) (q (w 0x111401888991166 0x8e64f4801c80bb 0x1f341f686330b11 0x38a41d1855903fe) (w 0x18342ff85751896 0xecc27183b5079a 0x2e1c72641ff86ee 0x26c40ed427f86ee))) (q (q (w 0x31bc3088e29145a 0x7fc2b18e651952 0xddc11c83b309c6 0x17120ffc01d00ba) (w 0x17342e18e4d0c6a 0xb6e22287968473 0x399c11d8e0d0ba1 0x32a471483a3054e)) (q (w 0xddc4f48313188e 0x7fc11c85fd0c12 0x742a0801d00ba 0x7fe6d9884480bb) (w 0x332211ccc971ec1 0xc4c6408e170232 0xb045d287df13d2 0x320402f8e168233)))) (q (q (q (w 0x27a418989b88583 0x230c00f86cf117e 0x17400e8031088a 0x16147b784d28063) (w 0x264408c83130ac6 0x17416082bf1c9a 0x46600e803106ee 0x8fc2fe86051571)) (q (w 0xc408c82bf1c9a 0xbba018c05d003a 0x174018864f0626 0x186c24a401d803a) (w 0x24b2018c01d17f2 0x11140d5405d8cd2 0x6ae22281ae8233 0x6b20d7c445097d))) (q (q (w 0x11140d841ad888a 0x8fe22285088363 0x130a15fc4450a0d 0x111426242ef888a) (w 0xde622284c0860f 0x10fa1eec4450a15 0x111422043f9888a 0x10f6222843c887f)) (q (w 0x2ad2220c4450885 0x11145574443888a 0x12fe2228b9e892b 0x251a260c44517b5) (w 0x11144a444c3888a 0x134e2228710898b 0x2ee2282c44513c9 0x11144b24507888a))))))) (q (q (q (q (q (q (w 0x142e22286c88a13 0x1ba286c44517a1 0x11145e4406f888a 0x94622282508aeb) (w 0x32822d3c4451acd 0x11145ad45bd888a 0x1736222895a8b87 0x26ea30cc4451b1d)) (q (w 0x11145df461b888a 0x1a7622288808c5b 0x2722364c4450de9 0x111473146f5888a) (w 0x1cbe2228dbc8e23 0x3ab23a1c4451d35 0x11145814759888a 0x7f622281fc8eff))) (q (q (w 0x1d82399c4450e65 0x11146994761888a 0x1ede22289f28f2f 0x329a3f5c44515ad) (w 0x11144c6481f888a 0x1b6222806c90b3 0x3e2243cc4451ef5 0x11142544881888a)) (q (w 0x1cc622287308953 0x3e1a444c4451ed1 0x11140d44947888a 0x25262228ac68353) (w 0x3dd24adc4451ec5 0x11143334965888a 0x7e222801e8ccf 0x3df2014c4450051)))) (q (q (q (w 0x1114505496b888a 0x26362228a749313 0x1252222c445129d 0x2cdc018494f83de) (w 0x2a445ac8c7c8063 0xa9444649919c96 0x3a40db49a99c9e 0x86418081351092)) (q (w 0x1c8c4e589bd0696 0x7bc11882710e42 0xd841b988ab1182 0xe8c63e83150646) (w 0x2d1c4c88e4b074a 0x248435d86b70d6a 0x24bc2ff89190bfa 0x180c44989a91ada))) (q (q (w 0x13e44a949918c02 0x17ca315c9910c56 0x1ddc17749918286 0x26c60f7893c9353) (w 0x26ee52886531ded 0x18ac3c684f91b61 0x1bd60a186f48f1b 0x77410d85f90c61)) (q (w 0x14bc6d08a509393 0x1a124f2c64f0a72 0x193c4f284e71b5e 0x16862d089528d0b) (w 0x2796411836b1175 0x744dd8a911b49 0x18046d08781166e 0x1e3434283350b42))))) (q (q (q (q (w 0x229a19ac4f90c56 0x250c72c45a187f6 0x3a1c3ff462b8232 0x3af4366887c8d0b) (w 0x26ee198832b0f1b 0x1f624f7c07f0355 0xb9c63e47d9805a 0xccc1d0868913b6)) (q (w 0x13bc1748e511972 0x186a02ec05d1ce6 0x22aa277c3fb0462 0x9ba4f9c05d151a) (w 0x27cc00f4a0b9c9e 0x17602e88ab0d6e 0x6b24f9c08f087d 0x69c0d54a0f826e))) (q (q (w 0x2443c341a780fa 0x3ec3c34a1f8126 0xca463e4a218202 0x223c0994a59865e) (w 0x223c05f4a6f832e 0x55450f4a75825a 0x2abe4af84d29547 0x89c59f4ab18362)) (q (w 0xfe41368ab587ea 0x2394405828f1c9e 0x2af66e2801e9573 0x2b1e08382751181) (w 0x1b3449685e7125d 0x289473a4ad38d9e 0x18042fe84d31c9e 0x9ba56bc05d0bfe)))) (q (q (q (w 0x1b2440f8a251dd6 0x234c4878e4f09a6 0x2b5c4604ad980ba 0x296444983a10ea2) (w 0xa9414f82a30536 0x7c56385ab050a 0x10c43aa892f0d96 0x2e5c59b89e9125a)) (q (w 0x31b42ac855709f2 0x4bc08086b88863 0x1cec13383008b57 0x224c56c84d3103e) (w 0x99e02e80e90c06 0x99c0dd80b30259 0x1b2c460836b0286 0xccc52c892d1662))) (q (q (w 0x22ac56385ab062a 0x6fc42480b11c52 0x20a44818755125e 0x335c29585390966) (w 0x119440584f30aaa 0x31b4218847116ce 0x1274437894884cf 0x149415f84d90d42)) (q (w 0x234c4818da5036a 0x24bc414831510ea 0x130c3ea850901f2 0x249c199892d0d9e) (w 0x6d6101805d04ce 0x2d44449829315b1 0x29c43c380131afe 0xaac1fc8051036a)))))) (q (q (q (q (q (w 0x1424364881f0ec6 0x234c48788e51b92 0xc84455820300ba 0x249c199892d0d9e) (w 0x16409a807304ce 0x114440581bb036e 0x1e1c5cb871e8027 0x2cc0098b1308c2)) (q (w 0x6ec0db80590492 0x3cc4460838706c2 0x4e1c481dd0ea2 0x17436482ab0369) (w 0x24b436783211156 0x2cdc13389270666 0x6d65f9899b0aae 0x3b7467c84b314e9))) (q (q (w 0x3cc40da80b30026 0x1d4413083891182 0x7741b0838704b6 0x4e0db81350376) (w 0x6d62aa8aab0259 0x7f4218cb3f1241 0x2bbc493805d125e 0x6d4279888f12ae)) (q (w 0x7740f084510166 0xa140db83330406 0x99c0dd825504be 0x165c2ca8e1e88cb) (w 0x24bc4a484c5093a 0x1064481875505b6 0x2e5c59b851d13d2 0x15644cd855709b2)))) (q (q (q (w 0x4d400983a308ca 0x21d4469890f036e 0x80c18a824900ba 0x249c199892d0d9e) (w 0x19744db401384ce 0xe8a232cc53009e 0x19761c4865d1c56 0x5ac54e46b983c2)) (q (w 0x7b40f38b511182 0x131c49086091126 0x1f5418086b9125e 0x134c261873b0f66) (w 0x147422884650982 0x49402385550ab2 0x4c07481051442 0xccc455892d0d9e))) (q (q (w 0x243c18a82030642 0x99c493805d11a6 0x3342009c9db0492 0x14fc029446582d6) (w 0x38a41c68b970242 0x2dac38b82a71e4a 0xc6438481d48e3f 0x3bac05483010386)) (q (w 0x243c44982a70452 0xaac02e887511a6 0x1b941a583490c12 0x22ac074819f0e76) (w 0x314c1338103158e 0x77c26981051442 0x1c7c09a815713b2 0xe9402e84651182))))) (q (q (q (q (w 0x3ec62d8ac706c2 0x40c0098a590742 0x314c13389270d9e 0x155a384c1051442) (w 0x130c22887d518fe 0x1c2449081fd0baa 0xa1402e892f18a6 0x29641d08361074a)) (q (w 0x2b1c51081050026 0x99c49386cf0206 0xa8456c88928e13 0x3d0c63e8d710286) (w 0xe1441489031182 0x279c5d9804f06ee 0x249c49686cf0e12 0xd841d2828504ce))) (q (q (w 0x3ec0098a590742 0x1c260818ac71156 0x222c54b80b50b55 0x13e42aa85591c52) (w 0xe841d280fb0e12 0x222a2d5c01314b2 0x15542ac8e290166 0x4ac0128cb28e13)) (q (w 0x4aa38fcc7d05ca 0x1c7c0ef821d152a 0x6dc38484f709e6 0xe941d085ab0376) (w 0x240a009c01314b2 0x255c28a8ad9029a 0x155c24988ab08c2 0x38400f88c11e62)))) (q (q (q (w 0xc940f98193031a 0x24b41cc88290d9e 0x13cc449812b037e 0x202c27484f9172e) (w 0xa847148297043a 0x2124133892703be 0xd841d282850026 0x1fcc3c344938742)) (q (w 0x5e440f80df044e 0x3b7401e852d091e 0x13dc279880b0e3e 0x6fc36684e9172e) (w 0x3cc4097812b026e 0xb944608829125e 0x1d441c1838505b2 0xd8412d849318fa))) (q (q (w 0x249c02e83a50742 0xb96009884904ce 0x364c40581bf1051 0x2e5c52c839b053a) (w 0x29d476e448f824e 0xe1c41481bf1016 0x4a424783a304c2 0x29640098849024e)) (q (w 0x3a54032448f85ca 0x2cc01e878701f2 0x5e409680df0a12 0x2cdc25984a51206) (w 0x6fc405846f19f2 0x23041638f311052 0x98412b8389070e 0x1474424805d06e6)))))))) (q (q (q (q (q (q (q (w 0x1d8c5128ab8807b 0x7f428484d31242 0x14c40bd892f0eaa 0x6fc414853b03e6) (w 0xa5414e88931016 0xf41d1828504be 0x123c2aa855908a2 0xca452c892d0d9e)) (q (w 0x80c190832f0666 0x99c493805d05ca 0x2ac201ec0131092 0x14c40ca8755026a) (w 0x6fc03e882903e6 0xa7412e88931016 0x212402e839b052a 0xca410180e90026))) (q (q (w 0x4942aa811f14b2 0xccc49686cf007a 0x2ac206fc267124e 0x6fc40580b700e6) (w 0x23047988829026e 0xdcc1308389070e 0x24b436780df0746 0x80c1998a590246)) (q (w 0x2124133892700ba 0x37e01e80e90026 0x6c410c808f1f5d 0x24bc09b8a330dca) (w 0x2304798850909a6 0x31f43a88399070a 0x35ac56982a11126 0x17441481bf1016)))) (q (q (q (w 0x4c4248267124e 0xe8412d803d01d2 0x2b62009c0df074a 0x11842178a6f026a) (w 0x7c29f88ab0aae 0x13e45cb81211126 0x38a414b821d0d9a 0x3cc463e892f020e)) (q (w 0xc9467b838b1182 0xd8412d80131d4e 0x37c1d283a1050a 0x4e1338927007a) (w 0x1d5201ec4f7188d 0x37e5cb87af18ca 0x1aca0f9c2310a19 0x11fc1dc85eb05c2))) (q (q (w 0x86651785130a32 0x24e2014ca8d0051 0x9760cf8e71051e 0x389a133c16f0a31) (w 0x21cc1fc42bd857a 0xb963ad83f885c3 0x105e2278607082d 0x6b2209c4250825)) (q (w 0x1252237c76512be 0x1f40f7847f81ea 0x124e6bd89a4891f 0x151a28aca0906f1) (w 0x9341a545ab81f2 0x14bc3fa470984a6 0x1fce67c85568e3f 0x2f7a437c5410aa9))))) (q (q (q (q (w 0x39c0964873988e 0x282628e85469273 0xfe2537c9b917bd 0x2e54220446f88de) (w 0x1bfc50389b5060e 0x2a565e780f50dfa 0x343c1fa81351499 0x11441fc4a4d8a26)) (q (w 0x1bfc28e89b50aa6 0x160e1fd81ad0b06 0x226254ec07d0359 0x2ae673a88bb0f6e) (w 0x22da569c9cd0695 0x2472315c9470c56 0x1ee428549479e72 0x19de292867695af))) (q (q (w 0x2b660ce81270649 0x1cca572c7cd0745 0x1ddc1834aef8a4a 0x2bd627c868a95e3) (w 0x31f2581c37f1a95 0x23c0d84b099e1e 0x6c421d8306962f 0x1a140d64b2787ba)) (q (w 0xa9415b4b3b907a 0x3d0475742b78036 0xa215bc2b7054a 0x6c30b88f90d9a) (w 0x3c8415bc2b711e6 0x185c6798a428c2f 0x142a15bc2b71e82 0x288c00d46179682)))) (q (q (q (w 0x6ec0db802502b2 0xdd456c4b3f8202 0x23cc367801f0036 0x23dc2ab8c67085e) (w 0x13e42798b971cf2 0x2b0c2604ad98302 0x2aac658812d01d2 0x6a555c3a1062a)) (q (w 0x25d43478aab06ba 0x23ac47c84df113e 0x9546048c9d07de 0x335c2988541053e) (w 0x15642aa8a431d62 0x221c7388ad91c52 0x2cfc7608cf71d6e 0xfe42da88f09557))) (q (q (w 0x26d4302826d0c46 0x142c4778a250f72 0x2b0e46c87b709a6 0x1a3c47c853d150d) (w 0x23cc22d86cf1586 0x290c5cb825f053e 0xcbc47b8975036a 0xe8464e8cf5050a)) (q (w 0x236415b87ff0746 0x2cfe00d8275113e 0xdcc521832f0081 0x5bc4758b3f06e2) (w 0x1cc0128a230036 0x35fc0dd81b7110e 0x6fc41e81011626 0xadc3ff8aab103a)))))) (q (q (q (q (q (w 0x290c36785929447 0xe922c9c8f7003e 0x38a2555c31f1bfe 0x20f40df881d15b2) (w 0x2b6615b87ff1556 0x2a34014c4df0051 0x20740df883d0162 0x1ffc56c8eb106ca)) (q (w 0xc742c94365856e 0xe8c1d08c9b063e 0xd5c4d6436586ca 0xd5e00d8a2314ba) (w 0x6fc40e8c5f06b9 0x1ffc7698357107a 0xd9400d8a23056e 0xca41d183a10436))) (q (q (w 0x1a3c56143578742 0x1c444788d5f11d6 0x1cc04d88d908b6 0x5ac47984df0372) (w 0xa8c27c8b9714ae 0x38a44d68285146a 0x6fc41e8a5d19e2 0xddc40e8a4311f2)) (q (w 0xd5c1ba837106e6 0x227c00d8275066e 0x288c15b87ff06ca 0x31b466b8fb0856f) (w 0x39e25980e686af 0xd961da83eb1271 0x36a22c9c37506b9 0x174c2ea88f906fe)))) (q (q (q (w 0x23e46ce8a4286ff 0xdfe2e985d506fe 0x24e64ba8a5512a5 0x89c1fd8d9b11d5) (w 0x1b14040826d07f2 0x288c30682509447 0xdcc5214a558d8a 0x3d047804ac386e2)) (q (w 0x29565618a550ffe 0x1ffc59d845b1445 0x288e7a086c5056e 0x23c21c8a551079) (w 0xd74113826d0b7e 0xdfc35e8a23026a 0x3bfc52186c504a2 0x1e8417d8ac30c1a))) (q (q (w 0x1ecc512895f14f2 0x2a241bf86210f7a 0x1adc49c858b0b3e 0x39cc33689751d26) (w 0x3a4a1bfc01b113e 0xdfe1bf88f10c0a 0x25d41bf828515d9 0x1e863068e928c43)) (q (w 0xa3c3decf410ffd 0x1e84128837f0036 0x3a4c5218ee90d8a 0xcac1cf47a18c42) (w 0xa1431087a11586 0xdfe00d897506fe 0x912310caf70a15 0xd6c1ac805f0c1a))))) (q (q (q (q (w 0x34042b082bb03c2 0x1e8600d83710036 0x175436684c31781 0x23e432289398d1a) (w 0xd8419883770d0e 0x23c41b98a430b3e 0xdfc3068da70c0a 0xbea343c7a10036)) (q (w 0xa8447887ff0e22 0x369c30288f9050a 0xcc43068e45073e 0xbee343837f0b3e) (w 0x182c46c87110f79 0xdfc00d8ef30f7b 0x193c5724a239b4e 0x184c4788a2311f2))) (q (q (w 0x1e8417d8a430d0e 0x290a17dc60d0c0a 0xe8c1d082a11b5a 0x1a1e47887bd1cf6) (w 0xd8458d851d0aad 0x236438887ff0d0e 0x1f540fe84510c16 0x23c434686cf0986)) (q (w 0xa3c3f987fe8d0f 0x23ac2b9860d110e 0x182c1ba881d0a4a 0x1f541b08b1b0a3a) (w 0x23c434686cf0986 0xdfc17d88f70d0e 0x1a1c14283a30036 0x6c1bf82fb11ee)))) (q (q (q (w 0x1a1e00d88f904ea 0x9723d0c2750035 0x27dc28486230b66 0xa3c37f8a330f72) (w 0x141c08b88d88b67 0x23ac4d686931626 0x45e09a8d9b02d6 0x142422d86931489)) (q (w 0x20f459d8a330b66 0x221c28e8135022e 0x27b41ae8d050ffe 0x290c7698f41145a) (w 0xe843e6821b05c6 0xdfc15b83770746 0xbec47b86cf0036 0x184c34387a111e2))) (q (q (w 0x2bb428842fb8c0a 0xaec1b883588d0f 0x1ef656183a08f43 0x1ef2511ca470371) (w 0x23e23dec3a50542 0x2c4c4d64a4586ee 0x6e450b88d902d6 0x1ef43ff86850102)) (q (w 0x291e00d8073110e 0x38a23dec7bd0035 0x23ac55d899305f2 0x2cec09a86131a1a) (w 0x7bc13787271466 0x1ffc1478a471b4e 0x227c15b88870f7a 0xc9440e42f9907a))))))) (q (q (q (q (q (q (w 0x23d217cc01b05f2 0x2cba40ec8f91c8a 0x23c40b7868b1abe 0x2074347868d11d6) (w 0x1ca42c5858d11ee 0xe8240ec1ef0f6e 0x2072522c6cd148a 0x23c240eca45051e)) (q (w 0x279c47c868d0c0e 0x1edc40e845b11b2 0x1ffc14782f9148a 0x227c00d8a470f7a) (w 0x27d217cc8871b4e 0xbec47a47bd82de 0x27a217cc2f911de 0x261a40ecedd007a))) (q (q (w 0x96470d4a459e82 0x3b2439442598926 0x1a14367858d051e 0xccc52288f70ffe) (w 0xbec47781ef0d32 0xbe44438da7113e 0x261a522c19f0036 0x2914199832904b2)) (q (w 0x6c1bb869905f2 0x23c420985d0948b 0x45c0808ae31b0a 0x14744d68e4d0b8a) (w 0x1b3c17d825504be 0x27b452e8d9f171a 0x23dc12c83a30a9e 0xdfc1998329130e)))) (q (q (q (w 0xddc34c82f91b4e 0x45e522883d0036 0x95412f8da90925 0xdfc779879684b3) (w 0x23e436688871b4e 0xca475a4413822e 0x1c8c5828358930f 0x2c4c51149ad84de)) (q (w 0x20434288d91a0a 0xa143ff89ad00e6 0x227c44383a31e82 0x6c18a8da706fe) (w 0x23c2342c2f9130e 0x89c11d84130d1a 0x45c47c801b0d0a 0xe8a08bc2f9130e))) (q (q (w 0x23bc17d84931da6 0xca4197811703de 0x6c17c8887113e 0x45c1b98986822f) (w 0xee208bc2f90036 0x33bc5bb85730da2 0x28d46788ac285f3 0x6c08b8265066e)) (q (w 0x3b4c171863c8827 0xe841d183590436 0xbec2b184131daa 0x182400d811711ea) (w 0x2adc4ac4117822e 0x8dc44882dd197a 0xbee1758e1a85bb 0xfe4209c7630a11))))) (q (q (q (q (w 0x4d40b78b3a8ae7 0x2b0c77f4685856e 0x23dc5988e4b1486 0x2fb452148d98d96) (w 0x45c479801b06ee 0x23cc598801a91df 0x2f1c65d48f7822e 0x195c1bd8b150c7e)) (q (w 0xddc47b88ef0576 0x185a1bdc01b11ea 0x124230bc69307f6 0x23be252850f01b6) (w 0x1c9c4758a330d09 0x7bc3cb826b0d1e 0xd641ad82271dda 0x3b32342ca430576))) (q (q (w 0x2b0c34248f7822e 0x227c151829f054a 0x23e446c88f506fe 0x6c08b88f306f6) (w 0x23dc4438da7050a 0x1cec5f482fc8d0b 0x17f4478868d09a6 0xdec47c88d906fe)) (q (w 0xe54342811711e6 0x6c154889f03de 0x3684725851086ff 0x23d41bf8b311486) (w 0x6c08b88f306f6 0x368478881f886f7 0xdec15d81e10bfa 0x6c47a811711e6)))) (q (q (q (w 0x45c4798eed04ca 0x221c08b8eba8037 0x29f4425401b8036 0x7e659b8554822f) (w 0xdee08382751131 0x9bc1388f991a61 0x22944bb8ae686ff 0x216a342c8ad0d9e)) (q (w 0x1d5a443c6930826 0x3b4a22bc45708a6 0x227e1d183a10436 0x23661e189a90a11) (w 0x6ba478c46d166d 0x105c0dc48f7969e 0x156467588f98aae 0x23e24c3c60b0376))) (q (q (w 0x15640dd89870996 0x261e27c84de91f3 0x15642ab84f713d1 0x11442ac898708a2) (w 0x26a64cd89e8930f 0xdb61b6836f0db1 0xdbe0ae81610f11 0x134a2e0c6210b81)) (q (w 0x53445f4621944a 0x1f7c28b49ad9202 0x1aac2fc4a2386b6 0x1cc3db45f984c6) (w 0x161e4e68586946b 0x27365a38a4f1e49 0xbec249821b1d09 0xddc1d183a1139a)))))) (q (q (q (q (q (w 0xeb42dd88ce939b 0x126423e4a438752 0x3d0a522c2ef060e 0x1e5a523cf310a5e) (w 0x1744908ed90462 0xcd44964a559182 0x29f636686cb124e 0x188a1cbc39701f9)) (q (w 0x13a422642e585ca 0x2ade0698c929513 0x2b0e14f82a318f9 0xe8410d82e318f9) (w 0x2b2444f4ad98746 0x5641c0835d1766 0x216603e88589593 0x1d52572c5410aad))) (q (q (w 0x30044e64ae7903a 0xddc1d183a1199e 0x9942fe8ae70bda 0x27367a18755136e) (w 0x1d544e689a9150d 0x96417d49cd9e86 0xe8c1d08ad9157a 0x2a1c6c3888f07da)) (q (w 0x3d0c1bb86b50b8a 0xe8a12cc9cd0eaa 0xbee29c8cf91a56 0x17b417d8ad91629) (w 0xddc2fe89cd04b2 0x1d544db8f4304ca 0x964304889284b3 0xb5c44f4259936e)))) (q (q (q (w 0x13dc63942fb8742 0x124c1d045c589e6 0x273604784408eab 0x245c40281f50e21) (w 0x333a55ec915123a 0x2c0a2f7c9e10bde 0x3c5428449e18a7a 0x25c6557897095cf)) (q (w 0x2abe45d86911239 0xc344e582a90221 0x2c0e22d843e8223 0x2c1644e817b1909) (w 0x3a4a59dc2990749 0x2ac24b7c96f151a 0x26aa558c19f072e 0x27e2050c0a110ce))) (q (q (w 0xba436382e90c1e 0x26ae546801e90cf 0xdea4fcc6bb0d8e 0x183c4fc486790ce) (w 0xa045aa8aac967f 0x41c45981bb013a 0x2cfc43389f901fa 0xa0453381ba8503)) (q (w 0x40c4fc826501fa 0x26aa081c0fd10ce 0x132c1ed42818d76 0xa061408e1487b7) (w 0x1f32081c103033e 0x161c25f44cb8c9e 0xe9410a8aba8b0f 0x3af43678dd4842b))))) (q (q (q (q (w 0x2ed45208f5110cf 0x279c26f4a6789be 0x2cfe54689ab1922 0xe8232dc65b1e15) (w 0x21f224fc31d093e 0x2d366ea8b418d96 0x2cfa53eca7d125d 0x4dc42c4b558c02)) (q (w 0x2a4c5208e3c90b3 0x2d665aa8b3f176e 0x7c5adc6cb11cd 0xc2c14f8e3c96c7) (w 0xc8c5db8c9b074a 0x2cfc5ac88e916c6 0x2d042ee430b96aa 0x2d3408985dd86e2))) (q (q (w 0x1afe23a86be8227 0x2cfe15e8257156d 0x2ade70b8ab7039d 0x265a213c4270d65) (w 0x14cc1ad82b30cbe 0x2a3464089b70f5e 0x2cbc3c5871e8567 0x1ebc299c3b90a5e)) (q (w 0x129c3fa465f936e 0x1eba253ccb7170a 0x1ad400f478b9ada 0x315429b82c88feb) (w 0x99c5c98c5d00c6 0x360a4cbcadd02de 0x14bc4cb4add83c2 0x26dc76c86030f5e)))) (q (q (q (w 0x2d062718db0932f 0x5bc4cb83770565 0xace3d78ed9136e 0x29324cbc1730f0d) (w 0x1b045178cb70e5a 0x26dc00987af09ee 0x9441598849011e 0xf0c3c586c10c06)) (q (w 0x246430088e511ea 0xed438f42b38bfe 0x18044db87af0766 0x1ab431385528e3f) (w 0xacc38f8a2f094e 0x1e2c30087af136e 0x32dc5608b848567 0x14bc5a044a7945e))) (q (q (w 0xacc25383b3076a 0x1ebc4db86010f16 0x129e1d98c4a8567 0x34446c486a706b1) (w 0xed41d98b7b1806 0x362456e85f68c4f 0x189e29786268bef 0x1a9e17484a70035)) (q (w 0x1a9c25a83b50a65 0x189c3d783b3136e 0x3b643d789b705d2 0x7a299c0070566) (w 0xed41d986b50cbe 0xecc62585331156 0x189e04e81b88a67 0x28bc15985f7150d))))))))) (q (q (q (q (q (q (q (q (w 0x3b643d789b70a66 0x14cc5178a868bef 0x24d476c87af136e 0x26dc2998a2f0bee) (w 0x2a244db45338f5e 0x26aa299c5330f5e 0x265a299c5330d6a 0x3e341d145f782e2)) (q (w 0xddc62b82650cbf 0x3b6429985f70f5e 0x14bc28c46a7936e 0x1ebc62b86a700c6) (w 0x26dc76c85330bee 0x315c16e835a8d4f 0x17dc353825106ee 0x1ebc4db86c10a66))) (q (q (w 0x2a52159c2b31db2 0x75a16ec6bd0786 0xddc33d45338202 0xb061608ab68bef) (w 0x7ec15e8b3f0489 0x2ec45a1856303a6 0xdc464b41fb8566 0x7dc15982c104ae)) (q (w 0x91460a8958848b 0x95c1a987ab03ee 0xacc019830f0582 0x7dc06283a483ef) (w 0x1eac18781fb047a 0x17da062c2b30066 0x7ec0628b7902e6 0xcc3d5830f0582)))) (q (q (q (w 0xc8c00f40338566 0x3a82019c0330d6a 0x3c5415983270c9e 0x201a019c7f50066) (w 0x6c2062c7f90d2a 0x357407a877912be 0x11d4062801b00fe 0x281467c8ef903b2)) (q (w 0xacc360817b12ae 0x4d42aa84d91e36 0x3c544b6852f1326 0x1954241863e83ef) (w 0x7ee4b68f150566 0x3a0c0ebc04103ad 0x1892122cf15062a 0xdfc14781e5168a))) (q (q (w 0x3c5c30682510102 0x1ee40d783bb0786 0x1f143e58a25141a 0x18cc122867d0f9e) (w 0x2f543ee815b0c8a 0x314784801b0d66 0x33a423a842d1eca 0x33e40fb8ef903b2)) (q (w 0x255c50283b918ce 0x1ad478381fb02f6 0xcc15986bd0d82 0x155426c86d108a2) (w 0x3c544b6852f1326 0x7dc4ff8b2e83ef 0x3c54159852f0aaa 0x3c544b68cc512da))))) (q (q (q (q (w 0x227c14d8a4e83ef 0xe8c1ad805f1f1a 0x7ee0fb83771c9a 0xe841ac8329113d) (w 0xa5c3468e36848b 0x38da15ec2650e02 0xb061b98371065e 0xb06160868d147d)) (q (w 0xdcc1b882bd074a 0xb0616081f68647 0x3c8c193c16f17e9 0x38dc1508807037e) (w 0x7dc0fd867b104a 0x6fc193884c8bef 0x20b443e82a1101e 0xb041d285f70d1a))) (q (q (w 0xdc41b983750646 0x9140fb81fb0cf6 0x1a344ea41f783ee 0x5ac0e642c18f62) (w 0xc8e327863a839b 0x1f22193c463190d 0xe6422245f7876e 0x195629687dc888b)) (q (w 0x283a353c39512c1 0x1b2c0614701820e 0x103e20789628187 0x2d9238fc6931595) (w 0x19a403d472d8a4a 0x15261da854880f7 0x17722c3c6910b0d 0x274c08145dd86ee)))) (q (q (q (w 0x1d0620387408f17 0x21e23d5c1031e31 0xe6439847af8cca 0x1f260cf89648e63) (w 0x26323e5c3b50fc1 0x88c4e447cf820e 0x13be08384ee8447 0x26c20d3c399034d)) (q (w 0x19ac46c43998cda 0xd961f783648fbb 0x22022e2c4f90b89 0x1b3c4b547e18d9a) (w 0x21e634989808feb 0x12a2440c0fd15c1 0x1a3c33b44a988b6 0x1b6534806c8cef))) (q (q (w 0x182c01a83db1d45 0x119c04b844f0376 0xd601a83da812f 0x2a7a1edc9bb09bd) (w 0x1b3c3d748d98cca 0x1c961ca87248f5f 0x221a43cc6cd10f1 0x20425448878cd6)) (q (w 0x1b6338806c8953 0x347c26b83d50ac5 0x46400d80e9090e 0xcc15986c10fa2) (w 0x260c445493583ee 0x14ac59b83ef0c7e 0x13642aa85590a1e 0x15524b0c67b0566)))))) (q (q (q (q (q (w 0x12b46f847a58f4a 0xc543d2c7a50742 0x11d431f86450cfa 0x1ad4498896106f2) (w 0x1bf450387c70566 0x5cc0b882c1126a 0x3c5435e80f5026a 0x160457a49618cf6)) (q (w 0x160615986430ac6 0x21f40bd859f1be5 0x1364768868b0aa6 0x120c2878d5d060e) (w 0x1af4530858108ea 0x24d437e8a0701ea 0x3c540b981710582 0x19ec4b082b3026a))) (q (q (w 0xdcc44f83588b03 0x16041958d9912c7 0x3c540b981710582 0xc6a2c0c9610cf6) (w 0xb3c2ae87930e7e 0x7bc6f483030af6 0xf0c470860f04a2 0x162c103859f122a)) (q (w 0x1364768868b1c6e 0x26f43608d5d060e 0x24d437e8a07164a 0x19c435e80f5026a) (w 0x3cb4403458b8566 0x2cbc2968b770a26 0x17fc65c88e11b76 0x320c2b18c970c16)))) (q (q (q (w 0x29842c584750c86 0x5c416081f70d82 0x19ec09a8f1502e6 0xccc15985810d1a) (w 0x162e0f089628b03 0x167e19783290011 0x2f8c6ae458b8b16 0x18fa287c4750a1e)) (q (w 0x16042c5850f0f4a 0xacc49a86fd140e 0x5cc0b882c1026a 0x229a287cf150cf6) (w 0x288c31f458190c2 0x162e33d8f150566 0x28fc44583ef166d 0x1cfe1ad85550ab2))) (q (q (w 0x203a3d2cd5d09b2 0x101447489ef183e 0x146416084230852 0x13dc5cb8b370812) (w 0x123407a86c10e7e 0x1de44af8bcf00e6 0x143c2c584750f4a 0xcc2c082b31e2a)) (q (w 0x1cfa204c67b03ee 0x143c33d8f1509f2 0x102620480330b02 0xdcc1b88cf30019) (w 0x143c78a835b1722 0x10a613280330b02 0x7bc6dd85ff1229 0x1bfc4fb873104ba))))) (q (q (q (q (w 0x10a4403807d0356 0x160407a84090d1a 0x7de0fb86c10066 0x3c540fb822706bd) (w 0x7de01985810a1e 0x158c15e86870565 0xd6c12b837112b2 0xcc2c0850f06be)) (q (w 0x1b040fb82511e2a 0x1b040fb82510c1a 0x347c306856283ef 0x198a204c2b30cf6) (w 0x2e7470984ad09ce 0x5cc0b88f8d0582 0xacc33d84870c7e 0x7dc00d84091e2a))) (q (q (w 0x18c5c844298066 0x19ec1598b2106be 0xe7a031c4091e2a 0x12b42738df11306) (w 0x5c421482c11c26 0x18fc78a806302e6 0x7dc00d867b090e 0x135a019c2b30066)) (q (w 0x189c16040638212 0x3c5433d816f047a 0x7dc5ec81b883ef 0x5bc1af8b8b04ae) (w 0x3c5433d80331e46 0x2e4457f85f083ef 0x2c24680fb194a 0x19ec0b782b303ee)))) (q (q (q (w 0xce78a80331e46 0x7de491868d1261 0x102646786951161 0x2e12019c1fb0065) (w 0xf540e941fb8c16 0x381472f84d702d2 0x33dc44f4429890e 0x76421381fa8a1f)) (q (w 0x15dc4ec41fb890e 0x109c1cd8630884f 0x17fc2fc855907e2 0x109e00f84df0596) (w 0xe8c18e829f1699 0x109c2bbc4df0742 0x23c429882cb8596 0x137c296852b0772))) (q (q (w 0x15da213c01f0a5e 0x14bc00f84df0722 0xa8c2d286308723 0xe442fc837310fa) (w 0xee4478842704f2 0x137c296852b0d96 0x24b21c8c01f0a5e 0x158c13c8663174a)) (q (w 0x137c1c8852b0bfe 0x23c4165801f0a5e 0x14b4298852b0772 0x180c00f852f09be) (w 0x17f400f852f09be 0x9e600f852f09be 0xb2e00f84df1f62 0x20221c8c16f1325))))))) (q (q (q (q (q (q (w 0x2e12213c80d0d9e 0x319c23484a30bfa 0x157c1864469998a 0xc7c6e386ad042a) (w 0x3724433842d140a 0x1b442348a6708e6 0x33144f685551482 0xb2c00f830b086e)) (q (w 0x1b2c483427984f2 0x1b2c40642cb920a 0x2a4c0d4430d901e 0x299a251c30d084e) (w 0x1fc12884a30c06 0x128e35d830b011e 0x6e450b805502f9 0x2d342ee898f0716))) (q (q (w 0x310405d8b4704c2 0x299c5da8471054a 0x2904634455f84f2 0xc2c0d48081061a) (w 0x2edc03984a30abe 0x169630182508b17 0x162c549830d0102 0x128c2af86bb0616)) (q (w 0x28b4433458b80e6 0x20452082511b8e 0x157c2c5842709be 0x1cc18586bb0946) (w 0x31a403f898e8947 0x128e251801e8abf 0x162e46186cb1189 0x20aa170c2e1047d)))) (q (q (q (w 0xb2c0a18a730d96 0x2cc419089d88bbb 0x17c60f08a911526 0x3a40f286e30361) (w 0xc74251849f061e 0x2c408b8b47050a 0x15dc16c86bb0352 0x44c2c585dd169a)) (q (w 0x9e400f85f1176e 0x35d44c88e368227 0xd841bb85fd050a 0x2822187c3a1074a) (w 0x1144390855714f6 0xc3a18ec4ef12f2 0x29047a48eb30642 0x2edc25182790226))) (q (q (w 0x2d32089c5f10352 0xc2c00f831d1876 0x54c7a481a90946 0x17c45db82790226) (w 0x534058898e8353 0x35d42fe8e370352 0x9e408981531e92 0x44c27e85f1176e)) (q (w 0x2c4433801e8163 0x54e1b98c088227 0xc7c1d083770051 0x2c413e81530226) (w 0x240468488fc8053 0x209a089c8eb1002 0x219a0a9c82b0d9e 0xe8c1d0821b13da))))) (q (q (q (q (w 0x137c520838b0a82 0x230a0d4c0b1003e 0x1bea13ec8bf0d9e 0x28ac0df8d0d0222) (w 0x54c21386bb1556 0xe841b082150352 0x128c18f8a6704fa 0x9e465180291b8e)) (q (w 0x276a014c01f0162 0x290401488670642 0x2a34058801f09be 0xa657e884c803f) (w 0xbba058c0811011 0x19ac1e18d09144e 0x1fe445d88b50102 0x19ac2098d088223))) (q (q (w 0x19ac6b4854a8353 0x19ac41e42158786 0x194460742799086 0xafc5b481ac8617) (w 0xc7e34788ae861f 0x5fc0bc80550339 0x236c0a688b282f3 0x2eec402417f9076)) (q (w 0x122c16186428643 0x2df41b9889e893f 0x13f66e589068947 0x2472063c2cf018d) (w 0xfec2b94577985a 0x210c707884a8ae7 0x17c634b89708bbb 0x198a2fcca330359)))) (q (q (q (w 0x7c4c54627895a 0x226433688ba8c63 0x3b7c1318c188d0f 0x16ec66983f884c7) (w 0x211c04788e28dc7 0x29e23a80a68e43 0x251c0f7831f157d 0x20fc347884c8e63)) (q (w 0x5e60bc81988e7f 0x5c416185cf06bd 0x173e1e181ae8333 0x1de629e89cf0039) (w 0x13a42aa867b04b2 0xe8c10d8a9a8f4b 0x3a8a430c9ed0742 0x2aa423380971a8a))) (q (q (w 0x113c1dd857c812f 0x1a9c0f780730c3a 0x15f6228866d0e4a 0x238a30ece0b125d) (w 0x3d442148b59e96 0x285412c48eb914a 0x101c10c49358566 0x181427084eb0aca)) (q (w 0x101e00f88aa8433 0xacc12c82191269 0x291c2aa42199e62 0x14bc35942198432) (w 0x10e02180cc89d7 0x254a2b2ccd5115d 0x7c00d4935965e 0x2774196823892c3)))))) (q (q (q (q (q (w 0x25b42f68b2f14be 0x27a41d982190c9e 0xcb610c8da90a5e 0x33344ee83890471) (w 0x1aac10c864f05d6 0xfc452f42eb865a 0x8644f482eb1c8a 0x1af4360893e8433)) (q (w 0xcb61f6899a85d7 0x22ca1f8c41118a1 0x2cbc34545ed8dd2 0x171a196c3b3065a) (w 0xccc19645c78d82 0x86610c89c7166e 0xcb63fc8691101d 0x345c06981d30c85))) (q (q (w 0x2f9420884d10a2e 0x20b2355c1d9090e 0xee2360c8190d22 0x8643b946e98ca2) (w 0x36c06c89948433 0x35746d588ea927f 0x6bc6a48379035e 0x2400783e691d7)) (q (w 0x5946ef43e7801a 0x1b8601e86e092c7 0x2f4c6f184e31d49 0x45e19a811692cb) (w 0x152627385491a85 0x15262a4860b1d71 0x378a4b5c4631bc5 0x7459b852d1cc2)))) (q (q (q (w 0x7c50d45498a92 0xe4c44045498a92 0x19143d1860b1076 0x152436687e10a0e) (w 0x388430285ff108e 0x20fc696851d01fa 0xe4e4f4884d166e 0xe941d083711385)) (q (w 0xe4c4244971862a 0x26064e183a28727 0x260e273899f0061 0xedc2fe856314a1) (w 0xe4c4c18849166e 0xd844c0498d93e2 0x1a8426187d49303 0x3f432286531302))) (q (q (w 0x223c314427984f2 0x14744c18279131a 0x45c1c9884d1a5a 0x211213cc84913d2) (w 0x3f422888870bfa 0x10642c88b4e8c53 0xee44b889490032 0x15645f9883709b2)) (q (w 0x1c641fd8e550282 0x18a42fe88451102 0x20f453d89b50eee 0x74283850b0a12) (w 0x210441780fd1076 0x2cdc41f8d2d0a3a 0x45c4218cd71022 0x3ae4425884913d2))))) (q (q (q (q (w 0x66300839304f2 0xdb208bc677106d 0xe3c2ae858f0e26 0x20ec00e883d0f82) (w 0x7c41a8841105e 0x211430482510c0e 0x147432287e10d42 0x210c66b8811166e)) (q (w 0x254426187d50726 0x211c3668d2d0a16 0x152407e89e9109a 0x212a13cc8490032) (w 0xdb60f788d91aca 0x45c73f83051d15 0x20fc132836d106a 0x210c66b8811166e))) (q (q (w 0x34b428589510726 0x27a442688470d9a 0x9e400c854901fa 0x89c2be41179092) (w 0x4d42c6835d0b9a 0x183c16d884b04a2 0x2ccc41a801d17f6 0x2e941b08a5108ea)) (q (w 0x158c58d87810c76 0xe4c421851d108a 0x134c51284c30faa 0x3f4696850b12a2) (w 0x20fc33b883704f2 0x1b3466b8811166e 0x15244f4884d108e 0x45a00cc8490032)))) (q (q (q (w 0x74128883d1a92 0x3f400c86070c12 0x664248393166e 0x16342a5875b0c49) (w 0x45e0df8eb281fb 0x10c4f4427998d2 0x15040ef832f172e 0x1cda021c53d0a72)) (q (w 0x19720efc3c301ea 0xc160f0852f003a 0xdb6040828f0fd5 0x205c3fb8ef1114d) (w 0x30f447a43939152 0xfd41fd84308a93 0x7bc14e8a0a8863 0x9422bec107050a))) (q (q (w 0x1e0c512857d052a 0x97c21b8431047e 0x15f60a1810704aa 0x97c6d485ef11c9) (w 0x15f4203462984b6 0x240c12c851d0c52 0x33fc2a088290a5e 0x96c12f8da91232)) (q (w 0x15f600f8adc880f 0x36a412a84071182 0x15f2203c25b04be 0x96c12f8da904aa) (w 0x224c04082e08afb 0xa7414a880b1bde 0x10c42be88c10286 0x17fc193892711ca)))))))) (q (q (q (q (q (q (w 0x240c41489e9080e 0x9642a0851d04aa 0x97c6d48cff0a5e 0x1de435c432784b6) (w 0xc9c67f852f053e 0x15f61fd83f8880f 0x38f2314c5d51ac5 0x395440c46538abe)) (q (w 0x2a4c213465d8272 0x197445b46b99ea2 0x6fc412465d9c82 0x16744f44737900e) (w 0x1d6e32789dc8b3b 0x166a3bcc3ef0265 0x1df43fb459b89f2 0x142407a8a33113a))) (q (q (w 0x8c440f477d80de 0x32544c384ee8fc3 0x33c2417cca304fa 0x354c450483d8546) (w 0x22063ad82389083 0x142c18385030361 0x1d7c4da895f140e 0x34a467845038eca)) (q (w 0x36dc2d6855892e3 0x260600f82748b5b 0x34724c6cb210039 0xd841ae4995800e) (w 0x89c2a38b1b026a 0x141c30b80f91462 0x1fdc4c0866f0a12 0x1fe4292868d003e)))) (q (q (q (w 0x1b341fd85d50aea 0x2c6c1b08b8c932f 0x1a8416a82b09357 0x8424e83010606) (w 0x1da43958ad50e36 0x10644d5845f0ece 0xf7c5f985570a86 0x1cc2be844108a2)) (q (w 0x1fec0db81b901d2 0x13ec34c87f11006 0xcdc00f87f707f6 0x134c39d876316fe) (w 0x151c09a85071462 0x86346850901f2 0xd6c1ae82bb113d 0x50409e80208563))) (q (q (w 0x3e460585470fde 0x14940c0868d0a12 0x744ae880c8043 0x265c01087ff0cd2) (w 0x1fdc27d84370d9a 0xc8209ec981003e 0xcd418641418bfe 0x4f440481410042)) (q (w 0x260400f86991016 0x4f619584ae8043 0x274412886031011 0x1cb41b581430462) (w 0x149401087f9020e 0x8bc04387248043 0xcae0778e688283 0x82e109820b0af5))))) (q (q (q (q (w 0x297c3ad82df0471 0x158433942139dbe 0xd6e75f86888473 0x155a1efc2310d4d) (w 0x1d8c220445f99ae 0x9c42db87c08e37 0x26d45128b250a16 0x16de0f787650ebe)) (q (w 0x14142dc8b250f81 0xf0c2db84410e4a 0x16e638e82348b6f 0x331a38ec4871639) (w 0x98c109475b92fa 0x252425c83008427 0x15ec2ae87931d22 0x134c39d850b12a2))) (q (q (w 0x1d961b88e5a84c7 0x1d9e3648eeb103d 0x1892034c67900d1 0x3304490467995ae) (w 0x1da648c892d125e 0x1fc6404807d108d 0x23623ffc77706f1 0xf40fc495d8786)) (q (w 0x265e7b38be483f3 0x7ac4a484b911b1 0x1cec2c6831900f6 0x1ee367866509a6) (w 0x25e435385d71d19 0x1c940f141eb8462 0x1b640ea87130bae 0x39dc0f58289051a)))) (q (q (q (w 0x3c0c71741d58462 0x1f6c3588c630ac6 0x13c4327853d12ce 0x173442341eb965e) (w 0x43c3c7428d909a 0x5bc691410f822a 0x41472f842902d2 0x25dc02e866f0036)) (q (w 0x18144bb442985d2 0x268400d44b985d2 0x230a278c2e90cde 0x1b8c27785d3150e) (w 0x1fcc406845b051e 0x239c00e825107f6 0x1b142fb860b0c1a 0x25dc337801b0d7a))) (q (q (w 0x248c17484291dfa 0x13c403986690972 0x1e3a4a4c61300ba 0x27c04d810f1742) (w 0x1e3c33981b6813f 0x25242ad8669021e 0x174174866f0036 0xb942d8861a92cf)) (q (w 0x2034128845b051e 0x1adc04880990b63 0x16c24d5c0730d8a 0x26ac4b3860d0126) (w 0x1cc36286b71292 0x13c404f88e707f6 0x19bc00d805d12ee 0x3bf433484b91246)))))) (q (q (q (q (w 0x3d122d8c2e90852 0xba44bb85b10bfe 0x252600e8c448b63 0x1744bb84f1013e) (w 0x10a4334866f0036 0x127c461496785d2 0x1e8c5c78a6d0ab6 0x135c1dd84410eba)) (q (w 0x944087878f0916 0x1b1404a80930122 0x27c47383fb00e6 0x6c02e897709e2) (w 0x3bf425c89230cde 0xba42d88f1f0852 0x24633489671252 0x30423d8c2b07b9))) (q (q (w 0x2742cc878f075e 0x9443a9879f0c52 0x1c4c0878a7b0f66 0x29e4149828f0f22) (w 0xb940f189ab0eba 0x203422d86e30afa 0x259c49485d50122 0x239c1fd85b11e3e)) (q (w 0x248c2788073013e 0x25dc2148efd0972 0x1af436286b71096 0x19bc00d866d0cd2) (w 0x1562048c05d05d2 0x17f42b1409389ce 0xcdc2738487189e 0x19bc00d85ff12ee)))) (q (q (q (w 0x7204fc05d05d2 0x19bc00d809f0c02 0x6a04fc2e900ba 0xba44bb866f17fa) (w 0x9ca04fc5ff013e 0x43e2738b6708da 0x27a139c9fd17f1 0x17fc4bb8601021e)) (q (w 0x174174866f0036 0x9cc4478a02813f 0xa4e3038562821f 0x15621d7c487189e) (w 0x139c3e583af021e 0x174337801b090e 0xba44bb809f066e 0x43c00e8554821f))) (q (w 0xba402e866f0036 0x25dc337801b09ce 0x1f2c6a1410f85d2 0x174337801b09ce) (w 0x43c1748977013e 0x10a638f833a875f 0x204403446d8462 0x59991c2)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2170470394864720200476963125854239),(1,15089733908562725388294),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,1982497),(12,121509457936414),(13,14362787926),(14,1094496220117393614),(15,183),(16,43525941674080270886871056),(17,130868802688602808906743815),(20,9297870661063897899023),(23,12550660253),(24,8486497688185728516296),(25,15704932475),(26,126458401448087),(27,91277847339953085911261201),(30,1646737),(32,828755250840305799),(33,16980353193),(39,139104865894619),(41,990879339733221515),(46,1982583),(49,118211594469511),(52,9777116656828877479946),(54,41875590804629670293873445179901853752),(55,316949526648266438730622124054),(59,65288857267738944396738696),(61,7261404732051059115981976776400937),(72,136347428249630),(73,16711868624),(75,9298140911678505844881),(79,132499137585207),(80,113811198828691),(82,927837191354318991),(83,12766097227253968789533),(88,8855085735304879267855),(89,114910240563337),(97,114852565098913881226125341),(98,1053944577050763280),(99,19949416102687149809287174),(102,7969948304130679472264),(111,1135040161568702587),(115,995394484165582994),(124,3514715),(126,2596448044912875701541385454092302),(129,639039),(131,516155),(133,1080982671650783376),(134,8855473083357954695207),(135,1035941171979313207),(136,38219645775028732916483287467768012822),(137,6774919088359793276237139554197518),(139,54408008319310170467590161),(140,10551816850933027127318),(152,7969948288735503335560),(157,10671595667),(158,16711639221),(159,499769),(160,316949526094940692558018633739),(162,117570471193471488694116358),(167,8486322008206566809616),(169,1117024659453255708),(186,6973675491067398676618),(187,981871590655615111),(188,544759510679549846363074363538),(189,14228791503),(191,8043708259925788049435),(204,9003105611887026856083),(210,2040052),(211,14508844018487257410486289),(212,2596450520792954272301384355422222),(213,10551816850933027094542),(214,10551816850933027127310),(215,12618104419557713788998),(216,10551816850382935736334),(218,972876485961629832),(222,279798327893830694733579763729),(230,842260551895662620),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,18180337976085584131968326899932478827874250711786262815301650),(235,6789163014883785195658),(236,1094495670428688586),(237,8965964399368870363290),(239,257522661221303457866307723295),(241,23757373539),(245,9335174031209542656214),(249,316949526648469115558536011802),(250,8855473062466562695215),(251,1135043461243691128),(252,14698610833),(253,626471110756060686792290656444),(254,37783285803524144297918512),(255,8634058098081557733406),(256,1035927981531660455),(257,1515583),(258,55012618834602977764950150),(261,13208400238163494641705),(265,1139547611231650008),(266,31435871731116696058249230),(267,55919534564749182701256838),(268,16711630971),(273,76171219020328988810092713),(274,16980459677),(282,10994736881380184383498),(284,1094503917570711699),(287,12765696388745191309338),(289,837765199746654367),(290,12617998514),(291,70729023469513376347185294),(295,747786512751789650465547075598),(296,11677450286),(300,16242131067),(302,11142342353119804121105),(305,784729019215531353578028606309982142264317102673010933794),(307,990912328102273183),(308,8043748792322502131858),(313,8486475169637500330190),(314,12550848575),(316,54408008319310177916690463),(317,1135040711190192284),(318,1117024661466521658),(319,76472601713312430122303634),(320,1294399),(326,5111761479096001717688246861283358),(328,153824246902122092289668271055942659096593),(329,15436898511),(343,1378131176279400466),(344,133603280773274),(345,16242262139),(346,11745468573),(347,14362001441),(350,76170960522693385527853179),(351,12765696388745191374874),(352,9298212935736029659259),(354,837769598330101906),(355,1089973376620331187),(356,1089971177462849682),(357,1135043460169998426),(360,1035947773545898086),(365,316949526648401579158459105306),(366,36558212036352768934825446366916108302),(368,302085178237151676367408152590),(370,316946806196318514975489785870),(373,304564685535858085533243981838),(374,76473745663680668939780273),(375,12618104419557713690646),(376,1058466323049701515),(380,1094503367077224593),(381,12617932971),(386,76473708756671276271648941),(387,12618104419007622332438),(388,981871590654828571),(389,75264598429080764441837767),(390,1135043455203942416),(391,2474681780118820243193819350384654),(392,73450914547251691101208776),(393,139103053750487),(398,264946674384318914057694560270),(399,1135007169910628406),(400,1035927979517992976),(401,1139547611231699154),(402,12550865053),(403,139104932470957),(405,767558490878627126439754121235),(406,1135009370343432208),(410,16712081537),(412,2431061650217652661653033646216211310957551638),(413,7342856270845887706040300701597738),(419,11585104750433446281258),(420,11585104750433446281242),(421,11585104750433446215706),(422,11585104749883086422042),(427,1974429),(429,75264635376617605148655798),(434,7711644345302210756754),(438,279805581928444819058503049233),(439,8855279414832968810608),(444,12618104419557713788950),(445,12214329398),(446,842269349062525062),(447,6125881982250684735367682497757198),(455,108202698242195238399959087),(456,120960977428639),(457,39881586408052058397908970295618093087),(459,10603716663),(460,31131869222130632009891854),(471,126451823632439),(472,14794739153262386675778),(479,12550840490),(480,465523393786755840861655188370248951742470),(483,10671538191),(493,1135039059909247105),(494,12765696388194831515674),(495,91277847448039477437923375),(499,8043618184635646017659),(500,1139531116342124698),(504,8966176086146227085451),(505,16175038609),(508,1504246261309063182),(513,7600842272124739649670),(515,139102650769581),(516,128655343706179),(517,1080983769819603056),(519,1053963273782313099),(521,1508776252101541950),(523,8154397743114857177230),(527,13355992207350704087117),(531,1117024658647949328),(532,60152678570769512087882148296633573418),(536,8929287074652078334027),(538,10671472663),(542,1504246261309063238),(543,1504246261309030414),(544,1504245711217672206),(545,316949526648266438730622091278),(546,10551893420373096783894),(547,8855279415932480438384),(548,118761685926095),(549,15638134985),(550,16980336856),(555,123314603015258981840576578),(559,13960282269),(562,1058448728715944075),(564,9335137989768207081678),(565,16711909521),(566,492770742851743843023930558846022233579567),(567,198094285300995596590237564942),(573,1522263958689046546),(574,1522266157712302098),(575,215418191336774990135071858702),(580,8080646800015084404883),(583,255041944258723001544604901393),(585,8929070911222122463402),(586,14508844000472858901004302),(589,2028466291749515992488444611100712),(591,1094498968694907027),(593,102816418209946),(595,14430052487),(596,2596450520792991237847125812699153),(597,121510330286216),(599,12550865077),(604,136355213402167),(607,10551803340134145040406),(608,316949526648266451926372466710),(609,1860057023036440638),(610,316949526759199150935326048312),(611,114861530230040104836759632),(613,76473745663680669208248497),(617,1945625415956480062),(623,138555110064257),(624,136903762043084),(625,14564384972),(629,139104060399804),(630,1094495120471548102),(631,264946674421302480245042307086),(632,87420704841783),(634,86441553765684210439553055),(638,9298212975317508284491),(641,55664018764103975135455918473640853518),(642,1891582220428034110),(643,1873567821918552126),(644,1927611017446998078),(645,1909596618937516094),(646,38690127764679313699717146),(647,12617867421),(648,9298276039463032750258),(650,10588962571449663111190),(659,1117024664419311718),(660,247616118703174372530829410332),(665,761195758334656650),(667,139102986346675),(674,61147023406922231373257586619848196130),(675,12765628834750780792858),(676,8929206035155674251350),(677,12322888959833724805134),(678,37783101309046414865981457),(679,120409141239967),(686,23757406307),(687,54408008319311277428695055),(689,15705358563),(690,1135009372893569078),(691,2292107900897335353240596280221713),(693,13872528070710259392600),(697,2596450522304259138787209906733070),(698,38690238400125353480118301),(699,1135033562149388407),(702,12322906976431257542670),(704,1135035761172635702),(705,4381265421063145143988665687687182),(707,37781108803955435071840278),(709,1135043458022514746),(713,102815746990234),(716,8634004047191259602959),(717,136905372786872),(718,1139547610560651485),(719,12416548999),(720,8633895931661332865078),(721,11437526291494759424041),(722,16173744174),(723,827016490278240978391219650574),(724,109411771653779054783848495),(725,15827788350986566361114),(726,136355549880488),(729,47688650789401129727955755518149255185),(731,174244844984045496792663707831324488622094),(732,14905446625006609326090),(734,316948316763346759749367881757),(736,316949526648469137000623489066),(737,12765561280206010277917),(738,139104463184089),(739,304567404733508494113661730833),(742,37783285803524145908678718),(743,103367511472571335861485647),(747,122406174417886809864421391),(748,136905372565705),(749,1433769),(750,62478746408972927004791746462426267678),(751,70728027219216661935603818),(753,277331515939597768003812868140),(754,16617195862012035563948715911860674566),(755,16980582545),(756,16443211957),(758,1135020368278282318),(759,16980582607),(760,316948316726322658964605755406),(761,32340979549718945017839630),(762,1121529914053157077),(763,1139544312495554773),(764,15827585656013958889486),(765,2028466291749516073564784185065478),(779,316948317353714637049302597674),(780,827014676003959742973000204302),(781,198094285300995605387404460046),(782,1135040161635336285),(784,1364661064025686078),(787,1135043461982658740),(789,708167595791297905581151739926),(790,316950433490457350055968604222),(791,76170813065839330475040839),(792,12483543103),(796,14832836811),(805,1801505829498290228),(806,1675407238955171892),(809,62266321312731443424788495),(810,120410281861259),(813,1139547611030438069),(814,8043618172539943247899),(815,1053945678576050314),(816,1135044011537260713),(819,1540348728224276502),(825,133605830647955),(827,73446966471086422723354653),(828,316949526648496161897325248560),(829,138554170359931),(832,133052451061917),(834,931005871429744064899861381174),(835,1035930181091385402),(846,12483674158),(850,16980345013),(851,11142297321521979711530),(853,8966176086696251818199),(855,12323366350190788861966),(860,1139547056777469968),(863,522447874294402413589281587222),(864,1135009371148738588),(865,466993),(867,12215238719),(868,38690127764679864059576346),(872,1802441),(873,16980336841),(874,14942159955973048975366),(875,139104060407869),(876,14315123789751604543522),(877,15089887040847405711394),(878,8486484144393913065499),(879,9335169527061367455961),(880,14698545297),(882,3547451),(883,6715263404610951700495),(884,1121531013698781384),(886,1035941176207663182),(888,8043744286519219970071),(889,3514641),(890,27808651491857247890653213),(891,76169927532036406706036751),(892,3514653),(896,10551803340134145040398),(897,26296202859679909463449626),(900,11585104777371481120794),(901,3350817),(902,14647165183078376472610),(903,14794739135668052885538),(904,309520677302469789538792636433),(905,3187043),(906,11031603344631304355874),(907,96217939001483),(908,856725236946700783730016108570),(909,1932087675817869326),(910,1094495120403849351),(911,13355924648408021327914),(912,8855364983772758269967),(914,38690127697123120064577550),(916,2596428235151315378489095767769102),(917,3186995),(918,37782879876059936313393181),(919,1909594969401598011),(920,76170813119880326979903527),(921,8458366497383761163934009743867930),(922,1094495120471548054),(923,8633778867209890963487),(924,86744781268204455561838614),(925,3547447),(927,1135026963469000734),(928,76473229078273864857125019),(929,37783285803524145505853482),(932,108203214751035348977377327),(933,80273610948675),(934,3285347),(935,16617114724944771795730637837180223498),(936,133053592068264),(938,1089974476467519658),(939,15052993570294320398402),(940,63145347830456800377835441619514777626),(941,73450914353572713774268550),(944,1427417853497561692503810820003325882524778527),(945,3514703),(946,133603213615258),(947,174244844984028154448553666816334344019994),(948,911200040391350664291819593776),(949,3187027),(950,1035908187906162790),(952,837771247731761298),(953,2040028),(955,3514711),(956,972892431967518868),(957,102266997989527),(958,280422913200741333182418158228016617218074),(959,38689980141187678482087983),(960,133605831188693),(962,136904768676024),(963,133050705985670),(964,1080944184179867760),(965,309519165923762275976738906126),(966,9298239976027773534337),(967,1116972981198831736),(970,11437373169657520209951),(971,316949526648266447527789019174),(972,1859759),(976,133603213615274),(977,3416427),(978,128657491943547),(981,747786513489713412628992614414),(982,10671497351),(983,36876702119275416187813944),(984,1053922586415644778),(987,38690127697123120131727374),(988,3481969),(989,198094285153421644000561152017),(990,139102919286943),(992,108202661326189092844003375),(993,139100771786924),(995,3449209),(996,708167596529302768272017711126),(997,9187573055373639868629),(998,9335151511563211866289),(999,38689980069129532876251158),(1000,10551929453568162258970),(1001,1094493471136538771),(1003,13577366650333038239821),(1004,1089990971020664967),(1005,139104597401805),(1006,316949526094981240349438492694),(1007,136355885326525),(1008,316949526648469116108895805466),(1009,13872496542763753201752),(1010,981886983818403975),(1011,94905289007684416478355482),(1012,38690127629586719383674911),(1013,255041945181199821217651351566),(1016,8855148803294063091727),(1017,14765686929),(1018,36876702119275415650943024),(1023,15827837888383175770134),(1033,122408203798455938494070850),(1034,120960977551443),(1038,2072721),(1039,38690127764679864059510810),(1047,41210936227059100166416535357625851918),(1048,27112849507),(1049,1121529913650340019),(1054,1974441),(1056,8043618185727237677083),(1063,1121529912576630989),(1064,14497251528),(1066,103916264439862),(1068,1257655486859883259644425086935057),(1069,100949254004974105169363023),(1071,12507189738243388162054),(1072,1139531664621732019),(1073,1094498968963555482),(1075,9150666023438097121409),(1077,2028466291749552967052931537059858),(1079,16980312221),(1081,16980312209),(1083,11585118278274758623261),(1084,309520072839559989372977274906),(1086,1135006073687965820),(1088,9335174031209408135340),(1090,8966104026902922125513),(1091,316944992623171196288982704190),(1092,2765619113909119138998168818526523057687429176),(1093,121510531891336),(1094,2039984),(1095,14832836817),(1096,9335151511563211866284),(1098,9298280542512569057464),(1099,2535600817311215543840439949131810),(1103,12617941163),(1114,8855473096552094556231),(1132,13208413754460270542886),(1141,6937153599133337596546264527986770),(1142,126456051982423),(1143,121510397894811),(1144,132505984000209),(1147,3813588058843119104646487105776688494496792582),(1148,114363102126222),(1177,1612353544764842019),(1178,16712007884),(1179,1139544312226996437),(1180,37783285817038243526852668),(1181,7600878300365559554063),(1182,292170473846255545673081602062),(1183,1139547611231117459),(1184,14430126230),(1185,10551947470165694996502),(1186,8486484160886587252763),(1187,1135033564565299302),(1188,1094507215233671374),(1189,1085466478122467475),(1190,36574286196931022469922886),(1191,255032272593907155633241767950),(1192,3481959),(1193,16712007896),(1194,1058466873409683663),(1195,119311240405195),(1196,98967590625448),(1197,280423578098762286547214420340078176100374),(1198,108203325476538537428508710),(1199,3547423),(1200,1753174),(1201,14698373277),(1202,14429692049),(1204,10671472775),(1205,118211393192137),(1206,128657491705979),(1207,15436791927),(1208,1540265),(1209,1139539913106481325),(1210,136353804632183),(1211,136354878374007),(1212,11142315338119512449038),(1213,14832853200),(1214,1094477525801844870),(1215,73450766923757856256327884),(1216,1531967),(1217,9187564042676223008968),(1218,13577348635934796931113),(1219,16107184209),(1220,2393542236974530736983432948301846),(1221,102266796490815),(1222,8966113033551817031834),(1223,810742502202261534),(1224,264946673683342639256731623438),(1225,14765744282),(1226,8966153565948462940307),(1227,76171477315281166639186055),(1228,16711319688),(1229,1704137),(1230,16174743727),(1231,16175005903),(1232,14429708430),(1233,14429708442),(1234,8929070911221921120426),(1235,87421509877814),(1236,16980353232),(1238,8855419042361449373723),(1239,6715330993791345016878),(1241,55011991514685236757053486),(1242,3481935),(1244,16175005897),(1246,3449143),(1247,127243796225295083005853718),(1248,6369256027706776000641441565368346),(1250,3383643),(1251,138553096355963),(1253,3416379),(1254,12322780866295170981919),(1256,309519165923766794971609792538),(1258,1134987379708313724),(1259,837749804301860922),(1260,1135009373028253852),(1261,1507501),(1263,139103053684943),(1264,139101979762861),(1265,121510733422799),(1266,8486340029207381065789),(1267,2072783),(1268,16980353224),(1269,138554573168849),(1270,16980345005),(1271,86441110967250403264217105),(1272,16711811276),(1273,12322785372643577421855),(1274,16980336794),(1275,3481903),(1276,1425471),(1277,8855419025868774957083),(1280,118211594494102),(1282,1139531116812337362),(1283,3449175),(1288,65893357062023359596052636),(1289,1139544860908986573),(1291,10671513742),(1292,1117005969500332110),(1294,819735405792378934),(1295,1089958530797150351),(1296,133051578507402),(1298,3547439),(1300,626471413208682846405227020459),(1301,1117024659587473438),(1302,16979976365),(1303,139103053766856),(1304,3416445),(1305,3514655),(1306,43223820967201645720371247),(1307,1053962723153666195),(1308,113810125070475),(1309,113812004135051),(1310,100063880265782),(1313,1630431716156735555),(1314,846853145456794517391634776082),(1316,102266796662930),(1317,14315123807345938333762),(1319,1139542659670909103),(1321,41875550224940676663520618621694238746),(1322,599233708037336799118235131942),(1323,14564114551),(1324,16241860780),(1325,10671571091),(1326,12550660243),(1329,139100771729562),(1330,1135028616763613340),(1333,842260551895662682),(1334,896306371543924372040243961903),(1335,16980517080),(1336,14698143891),(1337,9298140883638609731611),(1338,66799645463243525362647176),(1339,1139547611231699122),(1341,3416411),(1342,16913416321),(1343,15532689992000989610022),(1344,139104395960529),(1345,1139547611231748312),(1346,10671472667),(1347,139104060407995),(1349,2941271),(1351,6715263390866586460175),(1352,16174653597),(1353,16980517037),(1355,121508719665298),(1356,124523824063859528122957904),(1357,98968060395688),(1358,86440483710397902728937489),(1360,10670530575),(1361,8928940290338240733327),(1362,1117025763930808425),(1363,6715398548333900587023),(1364,138553096478876),(1366,927821796849270862),(1367,1135033562417815654),(1368,316949526648234912983139139598),(1369,8486340030308973068315),(1370,1090000867966935083),(1372,50183103494236468530076297548616032270),(1373,1080965077316993168),(1374,41875550224955183330751253634250948655),(1375,8486484158686758821927),(1377,133057081671857),(1378,9298010295746184970396),(1379,16241836095),(1380,139100771573917),(1382,2028404384168011861222355525255174),(1383,91277847263391892178780174),(1384,6899911031670782967944),(1385,10588980570453130428442),(1386,14351864145614343323654),(1387,1661898639432138814),(1388,134706416287916),(1389,9150639005139001606187),(1390,9335142475223409205418),(1391,108211921681796534557524006),(1393,113810125013127),(1394,16980246685),(1395,129364360911723047284555838),(1396,1139531116342493384),(1397,136904030412957),(1398,16711549097),(1399,8458366497383761163933457907425306),(1400,15827837887833084313622),(1401,927828394320977935),(1403,3481963),(1404,32644945066126123295170586),(1405,86868532969502),(1407,120410617782426),(1408,139102986403949),(1409,12322933991431280402446),(1410,9187433411894454108214),(1411,134156727500975),(1412,981902378591944872),(1413,14698610895),(1414,132505916866767),(1415,26296202859679909463449614),(1416,2028466291749516073565333873770506),(1417,13892837511),(1418,139104597278907),(1419,86441110967258649601458198),(1420,8043708243427744768027),(1421,14020088508102268911676),(1423,118211393167510),(1424,1094495120404332698),(1425,13577366650333239574576),(1426,3449191),(1427,31608786724013025220750873899685824830026885054486),(1428,118211594215559),(1429,995413729243398294),(1430,968389382498336903),(1431,16711885004),(1432,16174768301),(1434,1135044011537080521),(1435,14832853192),(1436,136904768684149),(1437,12349464721),(1438,16711876777),(1443,1482928),(1444,131953543463056),(1445,8670992143371883397274),(1446,9298276004824792498305),(1448,2028404386284037923462673126735878),(1449,1135043461982617789),(1451,779209057533853835),(1453,1117005965943611470),(1454,1745107),(1455,1761430),(1456,1802455),(1459,16174973137),(1462,851282595832750239),(1463,1080990366620901488),(1464,1769677),(1465,14765686987),(1466,626470204061646434574234353836),(1467,14765629585),(1470,102815948423322),(1471,316948317316753594907674402878),(1472,109412398870107956041179215),(1473,136903627784342),(1479,13356005721448725102666),(1480,8633918497494601515146),(1483,1777868),(1489,900821639964467334),(1491,120407194837134),(1492,1121524962492252266),(1493,12349415561),(1494,26599578080272879938953242),(1495,12349415569),(1505,139104530301141),(1506,9150639029324163661929),(1509,16443474133),(1511,10551929453568162258958),(1515,102266258841655),(1518,11611119761),(1521,1802329),(1522,118761685926023),(1523,729169),(1527,1540153),(1528,12617908281),(1531,1802321),(1535,1035947773277429850),(1541,104576695564619044209549341),(1544,13208413754460270772294),(1547,828759649557856404),(1548,1139547611231781084),(1552,8117544760973053870220),(1553,1704025),(1554,129207314825421),(1556,16711803037),(1560,118761685926047),(1561,940873120095352198418110701660),(1562,9298276039463033012434),(1563,1040450275608510671),(1564,601707171482019217629267410998),(1567,73148682903179255057121453),(1570,16175038679),(1571,14497161361),(1572,1139544311555875029),(1574,103915124400267),(1579,139100771664026),(1580,76473524199153047258488986),(1581,1089975025887764626),(1582,8929066404872709161106),(1587,16175038676),(1588,810742502202146832),(1589,6715331000391569465398),(1590,1974473),(1592,16980074672),(1595,70729097265498520244568235),(1596,130306826453197),(1597,9335174031209609765079),(1598,133052987965608),(1602,16711811229),(1607,139104597401773),(1608,1117024662808698958),(1610,1117024664687747178),(1611,124806650757288),(1612,968389380350853254),(1614,2039996),(1615,121510599155912),(1617,1117024663614005338),(1621,851282596369686674),(1622,1094477525197996179),(1633,1704140),(1634,16980336848),(1637,114852675792881974466011165),(1639,16980582608),(1643,14832697501),(1644,102816485294234),(1645,819754099772031030),(1646,139104060350652),(1647,129204830912566),(1648,127005807689782),(1649,133605831155925),(1650,981904030141407378),(1654,6899902026121131114550),(1655,14765645969),(1656,1441961),(1657,1384593),(1658,1540277),(1659,1482909),(1660,14228791441),(1661,12349513885),(1662,851280396406726710),(1665,851283146125410358),(1666,103366643761299),(1667,6369300612288459218998474782474287),(1668,100949475365900790123339790),(1669,12416548918),(1673,14497022088),(1674,15975159617400802197518),(1676,8966135548799832473746),(1679,1094498968963571890),(1680,1094498968963571893),(1681,73450582456316567458594962),(1683,950361788171845811),(1688,8855274904080005603375),(1691,1135039059975954544),(1693,96217938968721),(1695,121510062317725),(1696,121510532079773),(1699,98416962224275),(1703,14832836765),(1704,1802447),(1706,87421711663243),(1707,111225898279992691517685777),(1708,9298276039463032791218),(1709,316949526648343008170691780630),(1710,12617969311018801094687),(1712,7600896314770914394139),(1717,133052786663440),(1718,16980582641),(1719,98967926202503),(1721,810746351097077906),(1722,837768498281513018),(1723,6863008549519725232191),(1724,986391134678106271),(1726,71333560152741101678542877),(1727,11745353863),(1728,981886985562701887),(1734,12322906976431257542726),(1736,118208171581587),(1737,112712559599764),(1738,788217355763310608),(1739,8634062630277010899082),(1741,986391685037899935),(1743,103366643671179),(1744,1974499),(1746,1135026967362044060),(1748,1139547611231781052),(1752,132505916866772),(1754,37783396502000237560561704),(1756,13355929156955920621615),(1757,1135039063197180016),(1760,1135009371282956318),(1764,1080981022584717456),(1767,139100570378413),(1771,972869888153559174),(1772,16711639197),(1773,1085467577835462710),(1774,819754100107386934),(1775,14698127514),(1776,120960843440335),(1777,14430109900),(1778,7822360836893427728552),(1780,11437373169657520111647),(1781,121510733488343),(1782,87421308977206),(1783,1089984369185923153),(1785,9298194954321929101383),(1786,120407194738827),(1788,761937),(1789,9298276032309361516649),(1795,120408268595339),(1800,1099011914909573335),(1801,1094495120471548039),(1808,127004197077022),(1809,136903225057464),(1812,1769641),(1814,8855148803289835233310),(1817,1094495120404078731),(1818,9003105611335123452051),(1819,1053941280395296874),(1820,1080992568060108912),(1822,927840490828922958),(1823,8486430115490425069607),(1829,16712081577),(1830,139100771729578),(1831,1089984369185382415),(1833,8633913996085943459883),(1834,711654509138894875),(1838,1035926881885814886),(1839,1094495120403939478),(1840,1094495120404390089),(1843,8855504605810728960144),(1845,1135039062123438192),(1846,118208976838794),(1847,23878056036510077672480790),(1851,109412398870107956040917039),(1853,12617900177),(1856,12617883793),(1860,8855491110951476633678),(1863,1139513522142937256),(1865,126458199982199),(1867,517290344804090521748420257033196610723888),(1868,96217939001489),(1871,136904030511321),(1872,16712106168),(1873,14497210513),(1875,1286289),(1876,87421711704206),(1877,8966135553199758000274),(1881,810742502202245148),(1884,1117019162029252638),(1886,1080962878159519856),(1890,122407096840672632358789126),(1891,797232252337733780),(1893,1802444),(1896,136905506881717),(1897,98967926169768),(1901,16712081628),(1902,1802385),(1904,2072757),(1905,2596450522303225990488301477511185),(1906,113643491687329515422146616),(1907,6862999540671202861114),(1909,247607957310063223079140941863),(1911,109420847456375717147140143),(1912,279806791001833873330267201553),(1916,1053955574985613390),(1919,16711647413),(1925,1139544862251368629),(1926,1117021365079072888),(1930,138554170097787),(1933,1053944579600900150),(1934,8855491099955487432747),(1935,1135043457754038391),(1937,1135035759562022942),(1939,7600896314764337471503),(1940,8855364976073895190575),(1943,9297996781647895527547),(1944,138554706968699),(1945,1116994974384054330),(1946,12550799517),(1947,1135026962529476624),(1950,6862891436128740794384),(1952,12550774929),(1954,1117024661198004336),(1955,981886985562972214),(1956,981883686357368922),(1958,91278068826982759924899854),(1960,16979959953),(1961,98967925956720),(1963,8043708236831480209423),(1964,6125881977415719326687508350492710),(1965,1117024663345487984),(1967,101166680875153),(1973,9298140900131283918875),(1976,9298212957725321977899),(1977,1040450275608486038),(1980,981897980947685454),(1992,9150512881256066572303),(1994,1135035758622498832),(1995,981886983012835344),(1997,16175038681),(2001,8043618171438351753274),(2004,73148129640485127041220817),(2005,708177872841365309530366246959),(2007,16242270286),(2008,1974492),(2010,1794193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574514 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8640080210fd9 0x13841dc830b0999 0x1c5c04e89d68617 0x2f5c1bd45b18372) (w 0x1b1615a8d748c53 0x27e208ac1150375 0x2a1411f46e38c12 0x1ecc4e28cfb1f46)) (q (w 0x116c3c58b2300e6 0xa5414c8d750ff2 0x13ec1d28285052e 0xfec4fc82810d1e) (w 0x40c08386e3117a 0x40c4ce88be8207 0x40e101810713f2 0x30fa13ac01f04ea))) (q (q (w 0x7c52c832906e6 0x7c0058c5c8503 0x151656b85448dc7 0x174727862104d9) (w 0xe0c3aa88c08c43 0xa744498c7d0b52 0x1c446f78d6b0542 0x2bdc3dc82850c46)) (q (w 0x89c21b868d0a16 0x2b1c2ea805d0c2e 0x2f8c0364383803e 0xcc4128892d0c1a) (w 0x230463e851d0b52 0xd841ba83871636 0x2d1c1d283a3062a 0x142c57b85d50706)))) (q (q (q (w 0x7c56385071462 0x174497868d124e 0x1654148438394fa 0x136433f864903fa) (w 0x1554496880b08a2 0x81c1988cef0aae 0x31f428e85230a3e 0xd841c38b1b1272)) (q (w 0x2d1c1d283a3062a 0x28c448788d310ea 0x2b1c28287c70a0e 0x24bc3468a7d003e) (w 0x182c3b4429180ba 0xa143118451190a 0x16bc1c188e50522 0x2b1c28587b90baa))) (q (q (w 0x1a344938a7d003e 0x36d2148c05d125e 0x106c20f85bf045a 0x24b42c685950a52) (w 0x230463e84a10662 0xd841ba83871272 0x8445a383a50746 0x7f42e684c7050a)) (q (w 0x240c298855708a2 0x1ee457b8a310522 0x7c563850b0a0e 0x60402e890f11a6) (w 0x249c2ea868d14fa 0x7c5634181925e 0x8b616b83a08423 0x8b4164429186e2))))) (q (q (q (q (w 0x143c2c9422d98b6 0x305c67842c986ea 0x3542518c7d14b2 0x8b406c80d10572) (w 0x13a406f422d803e 0xa041d087511c52 0x134c12c804f0566 0x24b4108805d0d9e)) (q (w 0x1f0c1d040df92be 0x249c56183a48573 0xdcc1b88a5901be 0xcc667a889e81bf) (w 0x37e11680df0489 0x29641d08baf0ea1 0x6fc54e42459e82 0xe0c122880a8707))) (q (q (w 0x37e06f88930422 0xdd467b850f1349 0x37e00f80df1052 0x2a9414781ef0e51) (w 0x18144938def1232 0x22ac10885fd0c0e 0x249a20dc80b003e 0x289448c825d0bfe)) (q (w 0x106c15984d30e4a 0x7c455821100ba 0x24b4365880b00fa 0x224c122835f044e) (w 0x37c09a8a63125e 0x28840db40df845a 0xacc12c846502de 0x288402d86e28837)))) (q (q (q (w 0x2b4220fc1b70372 0x6ec01281590502 0x107c0b587871442 0xa0606f884914ba) (w 0x1196116865f06b1 0xdcc3a88a590081 0x1e1c14084650943 0x297420f815902d6)) (q (w 0x6e206fc0df1092 0x24640b586cd146a 0x392c3308787124e 0xddc3a884a1125e) (w 0xe8452e841b050a 0x7c4558893111a 0x37c1998dd9045a 0x7bc23f88f4845b))) (q (q (w 0x198410f89190f0a 0xe8414283770ea2 0xccc00f88ab111a 0x1f46ec8829037e) (w 0x914405822d1092 0x134a06fc89301be 0x8b6108805d0566 0x1b7a122c9e714f9)) (q (w 0x2be437a85d30a3a 0x1ac2140c3a306c2 0xe2c548854115b2 0xa94727831c8837) (w 0x29bc14088e5050a 0x239419a83fb0462 0x106c4148143048a 0xa0648188c114fa)))))) (q (q (q (q (q (w 0x224c14085fd1241 0x13e4714428181be 0xe141c48c7d063b 0x249c367892d193a) (w 0x3bba140ca7d0502 0x2d4436a87090f22 0x6e409a850d055a 0x1cc03e80751092)) (q (w 0xf7c13681ed03ce 0x243c46988750f2e 0x2894118801f1156 0x2bdc2d7822d0dca) (w 0x106e02e82110a16 0x2d440f6807904e1 0xd843bf87e102a2 0xa1414582870746))) (q (q (w 0x17448788d30836 0x8c400f88ab0422 0x5462d7822d144a 0x31f4238822307e5) (w 0x20a41c58bdd0302 0xe941b087e10286 0x16bc02e83a3168e 0x21220c0c1511016)) (q (w 0x88e09a814d0372 0x1f841f9c36119e9 0x9b463e80730446 0x60414282a1053a) (w 0x8c448181511016 0x16bc1168a251182 0x54602e82590422 0x212403e80130be1)))) (q (q (q (w 0x202c481821100ba 0x24b444b867c8303 0x79c17983bd125e 0x188c26c85c509f2) (w 0x37bc0da826f1606 0x2b8c012828f11ca 0xd5c67b8787124e 0x6dc0dd815502ae)) (q (w 0x174469887501d2 0x202c00f88ab0422 0x1d9c09f84c0804b 0x2894136826f1dd6) (w 0x1d9c180413f89a6 0xe8c1d28361062a 0x1cec09f8285045b 0x1f643c3413f89a6))) (q (q (w 0x6ec47a815502ae 0x4fc0748025036e 0x7c455890f11a6 0x289428487630302) (w 0x1ee428287c709a6 0x17412c82110a16 0x943038e4e804b 0x9646081511242)) (q (w 0x4d40db8a391441 0xfe42e984308837 0x249c1478def0c46 0x16c472880b06ae) (w 0x1cc016841b0146 0x9409a8223036e 0x142428587630f72 0x240c12c821100ba))))) (q (q (q (q (w 0x37c46082810302 0x181c49040259126 0x224c06f828102a2 0x6dc3f2840280b7) (w 0x16c727813f01d2 0x60401288290286 0x84402e890f11a6 0x964460801f1156)) (q (w 0x224c06f82811206 0x79c1668acc804b 0x31f4117822903da 0xa8414e826d04de) (w 0x243c4698875050a 0x16e00f88ab0422 0x1dac56a80f708f5 0x12741fb80670dde))) (q (q (w 0xb6c2de818b0d42 0x29641c4892f0c3a 0xd8440f822f0452 0x30402d83a3074a) (w 0x6ec02c817d00e6 0x234c43a80e9036e 0x1be4054801f1156 0x28c42698a250a12)) (q (w 0x17412c82110a0e 0x240c46088290286 0x1cec11640598026 0xb9c750405b89a6) (w 0xc641d0892d00cf 0x8a45a88301062a 0x1cec40f86c90ece 0x84400f88ab09a6)))) (q (q (q (w 0xfcc469890f00ba 0x16c150829d18fa 0x16409f808d010e 0x84402e890f11a6) (w 0x50c12c801f1156 0x16648188c11052 0x2124009c01309e9 0x28cc48188c100b2)) (q (w 0x84412c805d0a12 0x6dc55181ba80b3 0x4e07480131092 0x234c02d82a10d01) (w 0x2f7400f88ab121e 0x1742848a330026 0x4ec50f40138422 0x4c0a682231092))) (q (q (w 0x240c12c88c100b2 0x54449080251f5e 0x4e14080df1126 0x966368b371f61) (w 0x15546e484e91f51 0x16601285571dba 0x24843108ab507f1 0x15344f5828f136a)) (q (w 0x202c7278def0e5e 0xf44978a7d0ab2 0x14b459b852f172e 0x10dc108805d00b2) (w 0x13a02cc025124e 0x230402c8f310432 0x14b42ec8b36809f 0x13c44940599db6))))))) (q (q (q (q (q (q (w 0x4a027c01301be 0x13c47284670dc2 0x6ec07483028027 0x1e403a884916a2) (w 0x8c4392807300fa 0x24844de828b050e 0x7bc303850514aa 0x17448788d31232)) (q (w 0x7c45588930422 0x13c47280df1182 0x239430580131016 0x279c7984013809e) (w 0x13c47280df0026 0x4e02788e5048a 0x1c5a027c2530b7d 0x1824009405b82ae))) (q (q (w 0x2b6414d87cc81bf 0x29f41bb8a2d0746 0x3b459341518026 0x1834009418188f2) (w 0x88e3b78a448317 0x31f40fe8ee1125d 0xa6c14b8295124e 0x4c108805d050a)) (q (w 0x249a116c4511242 0x180c26c892d0f5e 0x27a463e855515da 0x62c48c8211145a) (w 0x4c1d28315168e 0xacc301806c848b 0x1b4446892c80db 0x62c108805d09b2)))) (q (q (q (w 0x1b600983a5062a 0x2c6c129c603124d 0x1f5403685550a3a 0x9144978a7d0986) (w 0x84402e83a306c2 0x8b449082b30026 0x8b6301801280db 0x39ec263860f1bdd)) (q (w 0x1ecc3ea8b1b06c2 0x27a44978a7d0986 0x4c108805d0a3a 0x8b449389210566) (w 0x266c036c06d0aae 0x173459a8aa4845b 0x180c493822d08a2 0x24840c58013125e))) (q (q (w 0x8b6108805d00da 0x2464481885b0a91 0x2484369818b8316 0x1742848763076a) (w 0x114411682110566 0x118c47283e307d6 0x1b41d98cc300da 0x24b4367825280bb)) (q (w 0x4e53e8013199e 0x5442a381431181 0x240c0c5875d14f6 0x14742a0852f1052) (w 0xfac1f188e50da2 0x29f4009845108c6 0x248403683b500ba 0xd44359401381be))))) (q (q (q (q (w 0x36c4240827280bb 0x3632036cb0d0aa6 0x167454140df8826 0x398459b41518426) (w 0x323c2b1418b803a 0x544327888106b6 0x1d82108ced1003e 0xab40ea42138462)) (q (w 0x84c5128af70556 0x4a0eac4d30a16 0xb5436c42139a3e 0x1fdc03f889c845b) (w 0x1e8432b8a28848b 0xa6c14b82951d1e 0x3a3a129c37718e2 0xe8c14d8297149e))) (q (q (w 0x8dc56e425986ee 0x94e00f825304b2 0x27a45cb83ef0369 0x34140bb811b1986) (w 0x27b444f85410a5e 0x7841bb801f0562 0xd9212cc9e10026 0x59c4be89e90202)) (q (w 0xac444f83591986 0x96456489ed1b3e 0x4c0f0837713c2 0x145a12cc3770572) (w 0x14dc16280d901ba 0xa064b680330a5e 0x79c6f4820f04dd 0x1bfc4fb86fd137a)))) (q (q (q (w 0x14ec5b38c84841f 0xa2e19a891e850f 0xac653783131889 0x14bc300846914dd) (w 0x29bc4f48f9a8567 0x1b2c7b882b998da 0x247c132828b15b6 0x247c15882588517)) (q (w 0x38dc5d484ae858b 0x1b2c4918e4b1662 0x247c14582c5124a 0x15540218aba8517) (w 0x249419984f9103a 0xa2c30986cd192a 0x3e6c537428b84ca 0x8c415c827c858b))) (q (q (w 0x2a0c00942b98516 0x1dcc4f4855107da 0x3a3a15cc2b9199e 0x124c15d821b080e) (w 0x96472683a10746 0x89c00f82b906ee 0x2cc41978b4c8573 0xae41df84f909be)) (q (w 0xa8c5a642bb844e 0xe944ed84f909be 0xae411383bf0576 0xb565ad88e88577) (w 0x2d9c173c7810025 0x17fc2b185590aaa 0xdcc64e43198576 0x4c7688b3d0f1a)))))) (q (q (q (q (q (w 0xae415d831909be 0x1b3419a88be8577 0xae415d8f710b16 0x253a145c28b0462) (w 0x1f4495891d051e 0x22a436788ac8573 0xb5c54d42bb803e 0xc66151829f0742)) (q (w 0xd6e45786cb1159 0x7c3bd8d470ee1 0xfce0bd88f887d7 0xc64209cc9d09bd) (w 0x132c77f82c68837 0x6fc42c441f803e 0x219c76386b902a6 0xb5c10d80d901a2))) (q (q (w 0x9f451583a11492 0xa2c00f86bb083e 0xb5e20d8319050a 0x9641d084070f85) (w 0xb5e20d82d70633 0xb5c1d0831907d5 0x1c0a16bc3a30836 0x223426f4319862a)) (q (w 0x101e6788a9a87d7 0xb5c16c83eb0712 0x34460b8a9a87d7 0x7c1bb8cab01aa) (w 0xfac12d839b05b2 0xc7426f40d185ae 0xfac12d80d10f1a 0xcd4068c2d705b2)))) (q (q (q (w 0x30d43ef8bca87d7 0x3742ff85630c76 0x2d341b98cab058e 0x34416b82d9003e) (w 0x7c1ad40dd87d6 0x37667880dc858f 0x96c15183351699 0x34416b82d901ba)) (q (w 0xa8e297851681bb 0xddc655894b080d 0x3741c480d1003e 0x4a068c2d705b2) (w 0x3441d2888d1ab2 0x246a06ec5710ac6 0x17fc16bc91d0d96 0x1c0206ec0dd066a))) (q (q (w 0x1f409b81bf15a6 0x2494365892285b3 0x4c4a4801a86b7 0x13ec1fd84410786) (w 0x152c00d43eb803e 0x7c2ab8c4508a2 0x107e32180128837 0x6c2e7843188ea)) (q (w 0x14b42ac8de309b2 0xfac165841b11e2 0x1d8c30082d50102 0x1a9c3918727140e) (w 0x7c35b856305ae 0xb1c145828501a2 0xd6c06e82a5061a 0x26a206ec5ff066a))))) (q (q (q (q (w 0x37416280dd1502 0x20fc72a871881bb 0xb1e63b8e4c858b 0x14bc4f3882f1921) (w 0xa1406e886713da 0xc9c6f242cb8436 0xb2c32c86830ab2 0xb1c1d0821b05c6)) (q (w 0x34413283a30f9a 0xb2e06e841301ba 0x225216acb51068d 0x1a242aa8b710dd2) (w 0xccc27c868b0896 0x155216bc0dd09be 0xb8e0d284f90d52 0x328a186c2cb05ae))) (q (q (w 0x17cc09a81430a32 0xa14279855112ae 0x219c0a98cf11c52 0x3741868c9504fa) (w 0xe241c5837706c2 0xc3616582d7070a 0x33c465182851321 0x9f44338153198a)) (q (w 0xc3417180dd192a 0xe241c5837706c2 0xb2e16582d7070a 0x324216bca770025) (w 0x2ddc23084270102 0x27b42aa855716ea 0x37426f82cb0da2 0xafc2b1843085c7)))) (q (q (q (w 0x1d1c64880f90c16 0x50c37a834b07f6 0xb8c28e852f1946 0x34414586b504fa) (w 0x137c1128153192a 0xb1c1d1415381ba 0xfcc515427d86ee 0x3374040807d1922)) (q (w 0xe8c14e8e67084e 0xd84165807303ba 0x994068827d02a6 0x219a145c0dd09be) (w 0xa2c44889710bd2 0x137c13e815306c2 0x54e06e80d104ca 0x325c16b427d863a))) (q (q (w 0x19c1d0428b8cb6 0xa2c033c3db0f1a 0x54c06e80d104fa 0x54c19989da81a3) (w 0x195c78540d181a2 0xe241c2886681bb 0x1fac1428cf082a7 0x10c2aa84e90036)) (q (w 0x109c04082bb003e 0x20744f38c91130e 0x6a13ec52709be 0x399c3f586b3060a) (w 0x99400f8285054e 0x149c13e81530746 0x261c21380810576 0x137c40e89e71922)))))))) (q (q (q (q (q (q (q (w 0x34213ec0d10c0a 0x4ba068c27d0bfa 0x1140038027152e 0x156444580b507de) (w 0x32744468e290aaa 0x9e068833309f2 0x219a068c01d1831 0xa6c14b82951dc2)) (q (w 0x1aec01382510746 0x1824128427d993a 0xaee35d80270517 0x4a15fc07f1a11) (w 0xe6c0a9860d05da 0x9c128829b052e 0x2cba14dc27d0d76 0x15542ab86831426))) (q (q (w 0x4c1548b068597 0x151c3c186e50692 0x1aa42978f490286 0x3acc1b086b50a3a) (w 0x38f415d8e370716 0x1aec01382510c1e 0xaee13e8389070a 0xa6c15d82cb0749)) (q (w 0x180c0a942bb863a 0x9f435d802704a2 0x54e14d82bb19e2 0xddc0a985db1ae9) (w 0x94413e8389070a 0x137a0a9c6bb004e 0x1aec01382510c06 0xa6e446827d82a6)))) (q (q (q (w 0xaee35d80270b49 0xaec0a9829500cd 0x9c128829b052e 0x1682013c27d0d76) (w 0x6a445282e10c0a 0x1b9a033c02708b6 0x54e00f889d1bba 0x4a13ec45b06d9)) (q (w 0x32b4009429b9a46 0x241478685728577 0x1422165c0271246 0xcc41ae42e38bf2) (w 0xc164ca801285db 0x3a8c0fc801d1db9 0x23c171430d89d2 0x1a3447042e3804e))) (q (q (w 0x1a3448a432791d2 0x360408188c4866b 0x9c33c4103820e 0x1df45e78840868f) (w 0xd2601385091466 0x140c28580f5063d 0x9c1e1854b136a 0x7240e2893c863f)) (q (w 0x2f1448f435b838e 0xe6e2b0801286db 0xfe20a3c1470301 0x23c4f9818190d6) (w 0x2afc536891c87b7 0x1e5c57b81ef1c7e 0x8c434a810f0a16 0x12c02743eb804e))))) (q (q (q (q (w 0x3b1436a86db0fc2 0x15a40f187910f26 0x184c2d7846d075a 0x12e01382310d2a) (w 0x13e7a4829d1ead 0x7cc15582ad0095 0xeb40f187911d8a 0x7140f381ed08da)) (q (w 0x16bc285879715ee 0x9c11886930c26 0x9ac17b834c8097 0x29b43d48a250dca) (w 0x35544ea8aad026a 0x25846c881150372 0xfac2b8804b0cde 0x2e9c132801f0d8e))) (q (q (w 0x12e118869300e6 0x22cc14e80810ff1 0xe84163821b1aea 0xa843fc426b84ca) (w 0xe244598d750102 0x19cc68c42ad86ee 0x18d431b81b904b2 0x1cc00f826b1342)) (q (w 0x744b9426b855a 0x3b4c7478d9b134a 0x2bca163c259003e 0x86c74782c71e82) (w 0x3a0477342f78742 0xab445980810ff2 0x1f341358af2869b 0x124c7478b311e82)))) (q (q (q (w 0xbdc1d0889f0436 0x86e00f82ad069a 0xc5427884350981 0xd6415480270742) (w 0x366c33d839500e6 0x2742135c1531da6 0xdd47598525150a 0x3d4c039826b06c2)) (q (w 0xa7443e8e371c7a 0x3aca156c2a1009e 0xab46ba85750096 0x54c142804f07f6) (w 0x3d4c71b85d51c7a 0x9c14e82a110fa 0x1ee421c8b228097 0x1f9c1b5874515f2))) (q (q (w 0x6e409a816f1aea 0x17540258ba71d66 0x3d4c03982851c6e 0xa74150887d1c7a) (w 0x14140f789be8097 0x181418a810f1cba 0x3cbc6ba838d0742 0x6e40dd816f01d2)) (q (w 0x54c1ca8073174e 0x9c02582a1053a 0x17441a882fa821f 0x10e431185d30c86) (w 0x3e423a823f07ea 0x130c28482db0f66 0x3972150c027026a 0x325c150866d0c0a)))))) (q (q (q (q (q (w 0x149400980730372 0x13c017868f1d66 0x263c7a9804b021e 0x21f4040808f18d2) (w 0x54c1ca82851c7a 0x9aa025c3370436 0x2bcc1b983370436 0x38fa025c04b053a)) (q (w 0xbf2087c14f0102 0x1814087821b97de 0xd64154829d003e 0x14144de825506e6) (w 0x238a135c027072a 0x77402540b18162 0x2a140f942a183c2 0x8c43cb81e716a2))) (q (q (w 0xa8406287f9055b 0x23440187fb100e 0x1cc1428081010e 0xe5414e8af30492) (w 0x31601381e102a6 0x1cc4598ef90559 0x2374463839515e6 0x1ff403a807911c2)) (q (w 0xa14062804b004e 0x54c14e824903ba 0x7840a984f103c2 0x12e14e8af300e6) (w 0xcb2062c6050641 0x54a150cf371b36 0x9ae02581e104d6 0x9ac3fc8b510435)))) (q (q (q (w 0x141433c89bd0b1e 0x92414286990542 0xe5414f80b104b6 0x200c046808715e6) (w 0x7840a980c50ff6 0x1814402801f021e 0xa74040804b04aa 0x14bc7cb4087804e)) (q (w 0x36a43598f910fea 0xa14043880f058e 0xa7c058825b03ba 0x2bcc0f08153072a) (w 0x97c0258605100a 0x1562043c29d0102 0x11440dd83a1024a 0x2bcc12d8073010e))) (q (q (w 0xc02043c013053a 0x7c302810f17de 0x13ac2f6408d872a 0x1a3c47440c59ef2) (w 0x366c163804f0437 0x96c12a81dd03c2 0x21c025829d15e6 0x97c39d84d3018a)) (q (w 0x7840a9839504b6 0x232027c027010e 0x96c039804f086a 0x12c57981e102a6) (w 0x1814376404f853a 0x7c0258087009e 0x13e24380128097 0x4a043c63d0025))))) (q (q (q (q (w 0x18fc009408d8c76 0x7763208012818b 0x4a12dc97d0025 0x193c009425f8c66) (w 0xa7e241801284d7 0x4a150c4850025 0x122c00942ad891a 0xbde31b8012858f)) (q (w 0x187a17dc0270c45 0x9c35142fd804e 0xd36013869e8643 0x4a1f5c0270d41) (w 0xb0c00943f38ca2 0x104e01386248587 0x4a20dc0270885 0x218c00944279642))) (q (q (w 0x10e661a80128863 0x4a221c0270981 0x2f0c009444b9832 0x119601387e888c3) (w 0x4a234c5f70025 0x17d4009446d909e 0x11fe624801288f7 0x1312240c0270985)) (q (w 0x9c2694483804e 0x121e0138504890b 0x1422245c0270a0d 0x9c285448d804e) (w 0x12760138b7e8927 0x1ba250c9370025 0x13b4009406f804e 0x12be63d80128947)))) (q (q (q (w 0x4a260cc590025 0x221400944c399c6 0x132e6908012898b 0x16f2269cc390025) (w 0x9c6ab44df804e 0x13b6583801289d7 0x4a278c5110025 0x384400945039c26)) (q (w 0x141e013862c8a0b 0x4a284cd190025 0x9c364450b9c66 0x144673080128a1b) (w 0x4a28fce5f0025 0x9c3ac45239c6a 0x14a6013877e8a4f 0x4a29bceab0025))) (q (q (w 0x3b8a2a4c0270e66 0x9c3cb4551804e 0x15a6013856a8ac3 0x356a2b5c0270f6d) (w 0x9c40f4573804e 0x12a601384a88aeb 0x4a2c5c0271111 0x9ec00943118622)) (q (w 0x163e0138cca84f7 0x4a2cec02712b5 0x9c3e745a18f96 0x16f633980128b4b) (w 0x1c9200ec01d0025 0x76400945bf804e 0x76e0ed801283b3 0xb6a2e2c97f0025))))))) (q (q (q (q (q (q (w 0x1f4c00942db804e 0x4c01386768bb3 0xce601383388bd3 0x1ca22f9c8330025) (w 0x9c55c45f5804e 0xc8e19180128bef 0x16ca17cc2f90025 0x9c3ee45b3804e)) (q (w 0xb9601382e48bf3 0x185a2e0c0270b81 0x9c4434617804e 0x187e0138ab08c3b) (w 0x2bba0fdc1fb0025 0x2b9a310c013004e 0x9c0d44623804e 0x189649f80128353))) (q (q (w 0x4a316c0270ef9 0x263400946338d56 0x3f601380fc8c6b 0x30ca0f9c02703e5) (w 0x9c2ee4637804e 0x17c601385f08bbb 0x4a1f8c3f10025 0x664009449f893e)) (q (w 0x50601381408333 0x1f8231dc7650025 0x9c3b3463d804e 0x8e611c80128c7f) (w 0x16da185c30b0025 0x9c2a245b7804e 0x19063ad80128a8b 0x4fa321c7350025)))) (q (q (q (w 0x265c009413f804e 0x7ae0f580128c9f 0x98a328c71d0025 0x1b40094263804e) (w 0x37e01380de80db 0x4a32bc0271d2d 0x62c009415182a2 0x84610880128317)) (q (w 0x4a013c02703a9 0x34400940dd81ba 0x4e186801281a3 0x123208ac09d0229) (w 0x75613a85250b56 0x2754322852510f1 0xdf40e88e4d010e 0x183c5568603088e))) (q (q (w 0x73453581d30f62 0x268c09a816702d6 0x365a08ac1150c12 0x149c1a541cd809e) (w 0x1a440a1852506d6 0x22cc30b88b684eb 0x229c30b889c861b 0x149e57b84928697)) (q (w 0xd22d5c7390361 0xd60d984170c16 0x62a0d9c3611601 0xf8c26a441793be) (w 0x377230bc105111e 0x342c1d283a1070a 0x12c03346599ea2 0xe2451683a310fe))))) (q (q (q (q (w 0x3d1c4548cdb0286 0x31b40218ee11142 0x14bc4f489e7147a 0x96444c86590fee) (w 0x6c28e869906f6 0x105c29e8de28087 0x150440b40438086 0x49c6c940438086)) (q (w 0xe2c2aa83a1172e 0x18621c4c04300cf 0x13bc453438b8102 0x195445288a10c0a) (w 0x100c0a98ded01fa 0x176c020828510fe 0x22646858cdb074a 0x6c12c88ad13da))) (q (q (w 0x13a427c8ee11152 0x15547d88451172e 0x20d46a88a3d0aae 0x1fdc1c48817037e) (w 0x10e34c80430cb2 0x1634128860d1149 0xdec0fe85cd051e 0x22820a9c043115e)) (q (w 0x22bc2b2868f04ce 0x18140a988a684cf 0x120454c858d114a 0x295c27c88ad04ce) (w 0x136422884231152 0x2dc42ab8c670fee 0xedc021837b0fe6 0x6fc5bb87f684cf)))) (q (q (q (w 0x3b2c40b8267106a 0xe260d2897484cf 0xede44680b51331 0xa7405a8d0b0265) (w 0x192406582ae816b 0xfac0a1850d0b86 0xe941d1836110aa 0x3e41db88ad016a)) (q (w 0xe24240848d0faa 0x129425984b11862 0xdec6618b970772 0x2284347803d0a3a) (w 0x1cac02188af1f6a 0x67c05481c30e0a 0xe9409480be807b 0x191c22b8544816b))) (q (q (w 0xb3467a836107d6 0xa141528ddd1152 0x120445687d5016a 0x10cc5b88a5709f2) (w 0x1a3c44e803d0856 0x70c45080970e16 0x226c42988a31f6a 0x147402188af06f6)) (q (w 0x2a40cf881704ce 0x1140598968807b 0xccc2ac888b07de 0x294a05ac31d09f2) (w 0x22a443f87f519be 0xdec1428ddb052a 0x2fe133851d0086 0x10c239860714a5)))))) (q (q (q (q (q (w 0x32e0b58899026a 0x22740ea85fd114d 0x85c43f80cb133e 0x222c1948d0b017e) (w 0x223c2158e29008a 0x25d4456851d08a2 0x4d408080b51342 0x226402f88af18d6)) (q (w 0x5b453288a102d6 0x6e401e81bb1bda 0x11640b82670086 0x75402fcce11149) (w 0xd426c889d0bf2 0x5b445080450ab2 0x3a46f6813518d6 0x6ec0dc801b12ea))) (q (q (w 0x10c457837b1342 0x205c133803d016a 0xde458882ee806b 0x264201889d01d2) (w 0x228c00280470136 0x6a4454404590a6 0x229c30288a50bfa 0x2702023c51d0a8e)) (q (w 0x26bc5898ced0c0e 0x6dc09a8047113a 0x3e437280451bda 0x1a3c24684850eee) (w 0x13a452b88a10036 0x156420c852d09b2 0x10c457837b1986 0x1cc133803d0fee)))) (q (q (q (w 0xef42f14045806a 0x9d426f843f083a 0x1d8c07c86e50b1e 0x123424288990faa) (w 0x37243098b310902 0x40404d89b3113a 0x125c2558ded01f6 0x226c27d868f1b4a)) (q (w 0x147402188af06f6 0x342c124845100e6 0xd471480b31116 0x25d400d8045111e) (w 0x205c133803d016a 0x54c07e805e808f 0xd9408089b3051e 0x94538889d1152))) (q (q (w 0x11c4508b3713c6 0x2d4456801b12ea 0x222c194845100e6 0x223c01a8e290166) (w 0xf43fb8267008a 0x4140da89a6807b 0x222c194803d096a 0x1144478e290166)) (q (w 0xa2a01ac267006a 0x11e4453876307b6 0x4e416d81d5091a 0x227445083890d1e) (w 0x119c0fc84970962 0x228c228888f19f2 0x10c457837b10a6 0x1fdc009801b0a3a))))) (q (q (q (q (w 0x99c2ac803d837e 0x11601a8835102e 0x22bc40b85e91131 0x11c5d78d02808f) (w 0x22840228a570742 0x1fdc133803d0dc2 0x205c01a8835037e 0x377453a403d8086)) (q (w 0xca409281270252 0x1145cb8433007a 0xd441a81bf0fee 0x3a9c01ac81704ce) (w 0x8746f6812a807b 0x17a022ccf100a6 0x6c45680fd0a9a 0x13e444e8451051e))) (q (q (w 0x35442ab88a909d2 0x20d455383570aaa 0x33f42ed887f008a 0x22bc19283a11132) (w 0xf43fb80350086 0x6740388eca808b 0xd40228d0b070e 0x17541fd82e4808b)) (q (w 0xa3c3fa805f008f 0x22b415a887f0102 0x4cc4cc868f1a16 0x11cc29883ef1142) (w 0x10c457837b1152 0x114401e87f7006a 0x2274022842b111e 0xd469f803506ae)))) (q (q (q (w 0x14fc6614053808a 0xd4022805300e3 0xe840938554808b 0x6dc022818f031a) (w 0x344a029c0351bda 0x6dc08e8121023e 0x11401a805302ae 0x5341fa82e080a7)) (q (w 0x1a3c052889900ca 0x143c45082b506ba 0x6440c7853119b6 0x1554714851d0326) (w 0x1140718043115e 0xd5c454845b048a 0x227401a8053106a 0x17a04cc03d0fee))) (q (q (w 0x159414281a90e22 0x49c00d8325074a 0x26402fc4e914ae 0x11402188af06f6) (w 0x20d41ab88a9048a 0xd401e87f700a6 0x33841004099913a 0x2941478039008e)) (q (w 0x47c19782b510fe 0xf8c1f788a11a16 0x64c66b85310742 0x10c45785550ab2) (w 0xd5c454845b048a 0x1fdc44e8053106a 0x38404c8a1d007a 0x22a402f8035008a))))))))) (q (q (q (q (q (q (q (q (w 0x14c41a824506ae 0x10c457837b113a 0xd4022803d0fee 0x3940bd85568073) (w 0x1c401c8035008a 0xd402280e502f6 0xaa406240358072 0x18dc1f68b388073)) (q (w 0x1ed428e8cd71462 0xf62288b230aaa 0x1552021c15b1bbd 0x14fc4b540459bc2) (w 0x21fa022c04519ae 0x25d2023c0810c12 0x6a466f4053803a 0x1c644e805f8c32))) (q (q (w 0x35fc02d8ea91439 0x266039808110fe 0x1d8c30b801b00e2 0x22743478053091a) (w 0x2d9c23188a11152 0x335c298853b08a2 0x21bc2aa8559115e 0x1c675387f706f6)) (q (w 0x26e45286050c31 0x3d1c24681a90ec6 0x10c4508c2102b2 0x1144217889d0132) (w 0x117c454801b1aa2 0x13dc1ab84e90a7e 0xdec0388b9714ae 0x13e4038cea70fee)))) (q (q (q (w 0xa3c306887e8133 0x1fdc30288a7007a 0x21bc457868f1d4e 0xa1c45480431142) (w 0x1c404c8c850aaa 0x6a402388a6807b 0xf445240478c3a 0x2bac00e801b008e)) (q (w 0xa1c29d8b051152 0x21bc457868f0aaa 0x114402188a10132 0x3a9c3fb8071190a) (w 0x35042aa403d86f6 0xc3c25d87ba808f 0x742f8814d0036 0x1dcc28e85311142))) (q (q (w 0x30a444e824508b6 0xdec41a80351152 0x1fdc10c8899007a 0x17fc4b740719d4e) (w 0xd400d80590692 0x914038821906f6 0x26601e88351d4e 0x1b2059c5310039)) (q (w 0x139c0598db108f6 0x1b661480710132 0x1c66a88d4f008d 0x26603880b316c1) (w 0xd2405fc1351bbd 0x26400d89750aa2 0x1a4475387f7048a 0xf41bd8835006a))))) (q (q (q (q (w 0x1c444e806d1132 0x19e2a0806680db 0x1aca036c06d115e 0x32e1c08ae5085a) (w 0x155c454845100bd 0x13a400d87f706ae 0x20d40388245113a 0x22bc3478493136a)) (q (w 0x258c4508b970196 0x295c01e837b00da 0x1b202fcea70aaa 0x26d404d40cb9bb2) (w 0x116c00d8493063e 0x14c44e82450166 0xd5c45480cb00e2 0x17c2a088af0d1e))) (q (q (w 0x1fdc01e837b106a 0x1b44b188a11d4e 0x25dc2738e92807b 0x17e04f8f3280a7) (w 0x12aa04dc07d0ad5 0x27e259812f1746 0x2ce194832f0019 0x72065c5db131d)) (q (w 0x14540d541218c0e 0x16f406a851e824b 0x10e2093c29b0426 0xee4288852f13e2) (w 0x13c218851715fe 0x17457f41298ac6 0x138c21c852d18f2 0x130c109804f09ce)))) (q (q (q (w 0x2874178812880bb 0x2bfc27085030b8a 0x49c10982c3009e 0x134c02e85028253) (w 0x54e093812b82e6 0xb9c094852f0871 0x145a094c153009e 0x13c09381290256)) (q (w 0xf5418885628253 0x13c26b8b2d079e 0xf62095c1090252 0x12b41dc84050b0a) (w 0x135c32180c507ca 0x4ac50e80d301b2 0x13c0ec851700c2 0x191401c40618252))) (q (q (w 0x4ae6f580608073 0x4ac03084c5166d 0x3ed458187f682a7 0x24ec25f86ff136a) (w 0x5b444c8817106a 0x34c50e82f107e2 0x21fc2b185cb0c6a 0x36843cc85851152)) (q (w 0xeec0748153113a 0x4ac28184a30c86 0xd4027812900c2 0x205c2b387f680c3) (w 0x41c01a803d1f6a 0x229444e88a90786 0x6c30286070bfa 0x1c5a094c0611132)))))) (q (q (q (q (q (w 0x29c42d8412b82d6 0x5a40b689d682a7 0x2c6c518848a82af 0x56e126823482b3) (w 0x26a0c7c9b50925 0x3a469d409b851e 0x676578848c8323 0x5ea0d5c3af0d0d)) (q (w 0x6d66a88559094a 0x2d740bd41c38992 0x155c59b8ce48403 0x70c06b899b0ab2) (w 0x1a3c16d40d78402 0x198c03b80c48387 0x654259811d01c6 0x11408d40778336))) (q (q (w 0x46a022c01f000a 0x47600f800509d2 0xe820cac1231755 0x6560918195189a) (w 0x6540998b570165 0x17142b14195823a 0x7420885930536 0x2940cd8065084a)) (q (w 0xa5403582551ebe 0x1da032c39d003e 0x164c1f4805712a6 0x7c02784270a16) (w 0xe74071800d043e 0x742aa4057823e 0x46c032805700d7 0x39408f811d008a)))) (q (q (q (w 0x15e00f8005032a 0x15c0c9811d0aa9 0x38b41274057832a 0x28941288af30c3e) (w 0x4ca032c631090a 0x31340c680b31756 0x740bc4077870e 0x58403b83a1023e)) (q (w 0x11408e805702c6 0x11600f80050236 0x1584242810f1a29 0xd8409a863c80ef) (w 0xa141b08656814b 0x38e18a83a50742 0x1264064885f08f9 0x22c1e185f9033a))) (q (q (w 0x32620d806f0092 0x32a072c181087d 0x199a065c2b519ee 0x1702087c8c901ea) (w 0xeb41d4869d0462 0x22c408385af0812 0x30dc06b8f72823b 0xe9c0c789cc823f)) (q (w 0x1a3424641338752 0x268421a866682c3 0x11044e680731072 0x1e6c3bb87630752) (w 0xeb444181ef0afe 0x17fc466866d074e 0x58c30088c682c7 0x2c9424341638c06))))) (q (q (q (q (w 0xeb41d3874882f3 0x6362288cc48303 0xe9c21e8451199d 0x12bc2e2418f8752) (w 0x1ab406884a10a6a 0x1d743d185bb0ba6 0xeb41d4826b031e 0xfc00440d1918e)) (q (w 0x4f4219874b0172 0x27c42ab8f4102d6 0x11443fd81b9142e 0x10f441c80730102) (w 0xea41d389cd0882 0x23343368180807f 0x2c945c788cf0c0a 0xea43ae875f0f46))) (q (q (w 0x2e60b188d1075a 0x19b45c7868d0a4d 0x182c30388cd119e 0x23441ca83ad0752) (w 0x70c465413d82c6 0x155c09a816f0a3a 0x24403984510372 0x2734220843d1072)) (q (w 0x2e409e88c7007e 0xe541d583a9074e 0x21cc1898556807f 0x10f404084510ff6) (w 0x124c4da813d8882 0x4f20c7c3a9074e 0x7ea09ec3a9074e 0x233430287a50a5e)))) (q (q (q (w 0x2c941ca818f0302 0x233a09ec13d0ebe 0x233446a860501a2 0x4f435e866d0cd2) (w 0x1364321413d886e 0x191407488d5129a 0x13c28283030646 0x124c01987a50552)) (q (w 0x6043ce89510e76 0x23342b1866d03de 0x4f4463860b0c0e 0xfc46b825906ee) (w 0x23441ca83ad074e 0xf7201fc88302c6 0x24a09ec4411542 0x235c05c843d08a2))) (q (q (w 0xe9c30288cf01a2 0x19a446a84370752 0x220c01f86bd0356 0x4f441c409385d2) (w 0x123409989b501f2 0xe9c46586970926 0x235a05cc3ab0752 0x1d8c397843d031a)) (q (w 0x23340c0879b12a2 0xe9c05c81270736 0x220c1ca82e90752 0x233c458816311a2) (w 0x24e01f8093023a 0x26d40d78be70879 0xe9c2438493140e 0x220c1ca83ab0752))))))) (q (q (q (q (q (q (w 0x2e604988c90cde 0xe9c0d784d90899 0x346464866f0756 0x1dd44da818d0879) (w 0x1a5c46b88cb01a2 0xe9c04980b90d22 0x24e01f88b10752 0x2e608e8607119d)) (q (w 0x235446484e7023d 0xba40d586690cde 0x2e404988c7007e 0xfe01f8093118e) (w 0x2a2c06840938c1e 0x1a4446a88d71822 0x23441d683a70432 0x20e205cc8b102c6))) (q (q (w 0xfc08786670322 0x18543048a4281a3 0x26d457b8579087a 0xe9c2438493164a) (w 0x43e01f83ad0752 0x23340838093118e 0x18ca08ec16311a2 0x13c612852f09c6)) (q (w 0x232c46b80b90267 0x47420486970d22 0xfa05cc8cd1162 0x9cc662411d8c12) (w 0x1a3402e804f11ae 0x47446785630f4a 0x234408788cc80bb 0x17404988c702c6)))) (q (q (q (w 0x24c01f8115072e 0x3443fd405d8172 0x1d8c3bb843d08b6 0x58c46883a9074e) (w 0x17602e8093118e 0xea45c7811d119d 0x1e9c0b188d1075a 0x94c46b405d80ba)) (q (w 0x183401f80b900ba 0x1834466405d807e 0xfe01f805d0cda 0xfe01f801f1135) (w 0xee202ec0030445 0x24e2f585c908fe 0x129c26882c7039d 0x2e61d984e31cda))) (q (q (w 0xb1c26b83cb0609 0x2e612080b881a3 0x39ac049801d150d 0x109a049c6070172) (w 0x95c4ac40b9881a 0x37a402480c6821f 0x1cec3e88bcf0606 0x138a024c03f12be)) (q (w 0x309427140c796ee 0xca08ec04f0c66 0x19a417f82a90c0a 0xa5c6bb413d937a) (w 0x7c1d083a5070a 0x7c31482031b9e 0x262c6bf862882c7 0x54a0c0c01f1302))))) (q (q (q (q (w 0x262c314818102ae 0x41c4c0801f0206 0x15ea081c98102c6 0x41e081866b02f2) (w 0x39320a9c03f0e9d 0x13c049ce6b0126 0xbc47268e6a82c7 0x2e20bcc1630482)) (q (w 0x5e43c4809302e2 0x2e407f83048173 0x107c1cd81790f12 0xf3c18840b982c6) (w 0x2e4302804f00c6 0x181c71c40638126 0x39ac1bb88608127 0x24c0318291003a))) (q (q (w 0x5cc3c440639c72 0xa4c182409382e2 0x2e606c80d30426 0x22d4042808b00b9) (w 0x281c297895511c6 0x1bc37e8d370066 0x2e447980f50fa2 0x4d427d88710182)) (q (w 0x211c0b880db01b2 0x7c5b788a902d2 0x238a02ec103007e 0x22e297895505ba) (w 0xc14068840d15d1 0x34dc019808b11e6 0x1740d68a33091a 0x36c06c80d3026a)))) (q (q (q (w 0x245c0b4884702e2 0x40c00f8b6f1152 0x6fc7da880880bb 0x174045c827108e) (w 0x3d1202ec16902be 0xdac246892b0c4a 0x3c741c182d91466 0x8e4306803304a2)) (q (w 0x36409a8fb51012 0x209c0b888bf108e 0x7c0b4815f00ba 0x7c454405d8206) (w 0x17407f851e8173 0x31432283ea81a3 0x161c37d82a91462 0x34dc1b580f5097e))) (q (q (w 0xa8c413808b1256 0x211c45f851d0a62 0x23cc156805d0a2e 0x7c4548a7101a2) (w 0x96c5a5841e81a3 0xab428d80d1000e 0x2e420b1c00b00ba 0x58c20f85630c1a)) (q (w 0x2c00380d104b6 0x28a02ec2ad00ba 0x2c00389e7103a 0x238c2be891e81a3) (w 0x12343b180e482c7 0x23cc1e380e58206 0x155c52b84e908a2 0x24ac4f388e30aaa)))))) (q (q (q (q (q (w 0x30428e85250a42 0x3ec480890d10e2 0x17400384470816 0x7c52d8155104e) (w 0x5e62748c3082d3 0xfac2ad864503b9 0x94449587c106d6 0x6060818d3b103a)) (q (w 0x17ec38981f115bd 0xf1c2a584591496 0x8e448b81811012 0xff41fb891f02a6) (w 0x3e44a8823f0a8e 0x124c23b87d50ec6 0x19bc16d8481091a 0x304471817911e6))) (q (q (w 0x3ec480890d10e2 0x22fc06d80d9026a 0x17400384470816 0x22a452d8155104e) (w 0x40c01f8169003e 0x15d43038f1c81b3 0xdac02e840b026a 0x40c128866f117e)) (q (w 0x5a627485d881b7 0x279c49580db11e6 0x1c22380d90142 0x22a452d8155104e) (w 0x78c38f40a1803e 0x54c52582330e26 0x1814072891f08aa 0x17e41de88b508ee)))) (q (q (q (w 0x243443882ef06f2 0x2bdc246877711c6 0xfc48086970926 0x62c2aa40d98206) (w 0x139c642804701b7 0xba43378f4511e6 0x3fc163894081cb 0x8846eb40ff91e6)) (q (w 0x26b2096c12d025e 0x39ac03f861f0592 0x1554023854111c6 0x384003812d01a6) (w 0x3fc404884701ea 0x34e02e80a101ca 0x65c06c836f117d 0x155c471842f00fe))) (q (q (w 0x13645cb853f1aa2 0x304003880901a6 0x3fc07a80e100ba 0x3a9c050884701ca) (w 0x1c8430f40b98172 0x14f42ab40c1908e 0x17ec09240d39bc6 0x1fc1de83c508de)) (q (w 0x238c07a8bad08a2 0x7c6a888a90aae 0x2024480890d10e2 0x20240df81031dba) (w 0x13e44798f5b1dba 0x209c2aa84d909d2 0x28442380b913f6 0x5ec23940d980ba))))) (q (q (q (q (w 0x2dc471183f319f2 0x13e419981a50ab2 0x22fc0df85a481c3 0x369467c82591012) (w 0x3962ac88271202 0x1c04f80d50189 0x39425882a1076a 0x7c454866f01ea)) (q (w 0x211c05c80ff096a 0x1e02e80d90142 0x7541288609123d 0x1c23388e30182) (w 0x15644fd88271202 0x39429c8e6b1256 0x7c454866f01ea 0x211c05c80ff096a))) (q (q (w 0x40c02e80d90142 0x8fc21d88e2800f 0x1cc07c83bb089e 0x39ac30f848d08ca) (w 0x13dc4478c9f0a7a 0x3d400384d9172e 0x3fc00f88a90cde 0x211c05c89fb1202)) (q (w 0x36428e805d0142 0x18c20540078206 0x2e6081826e80c7 0x9c206ac10304d9) (w 0x40c08c40d98206 0x3fe08181ac81cb 0xc0208cc1030361 0x40c18141258206)))) (q (q (q (w 0x4be081841a825b 0x12020aac1030885 0x40c24141798206 0x606081848482f7) (w 0x122a0c6c103090d 0x40c246418f8206 0x64e08184928323 0x204a0cac1030939)) (q (w 0xfc36a4197807e 0xe01f80028337 0x1d5a0cec03f0761 0xfc56a41a5807e) (w 0x1be081806e835b 0x9420d8c1030379 0xfc44b41bd8206 0x77608185cc8387))) (q (q (w 0x186a0f8c03f0bc5 0x40c28342018206 0x87608187108407 0x175a0fec10303f9) (w 0xfc5a8421f807e 0x51601f81448447 0x1582119c03f1dd5 0x40c7ac42358206)) (q (w 0x90601f8ec48473 0x1eba128c1031de1 0x40c25442538206 0x99e081898884ab) (w 0xce2135c10305b5 0x40c2fa426d8206 0x9c6081862a84df 0x160a145c10313dd)))))))) (q (q (q (q (q (q (w 0x40c1bf42938206 0xa7608185b28537 0x24e2150c1030bf1 0x40c2e042af8206) (w 0xb36081861c858f 0x2af216cc10308dd 0x40c31142db8206 0x6a608181a885bb)) (q (w 0x18b2170c1030725 0x40c19542e58206 0xc0608185f085ff 0x16da181c03f0c7d) (w 0x40c1a343058206 0xa36081828c861f 0x4fa03dc10300f5 0x98a09fc03f0206))) (q (q (w 0x40c01342638206 0x40c1714027807e 0xb5601f82d485c7 0x37a165c1030595) (w 0x40c0a340df8206 0x83e081820e828f 0x16aa03bc10300ed 0x40c58b431d8206)) (q (w 0x5660818158863f 0xd2a192c103159d 0x40c186432b8206 0xfc08180c8861b) (w 0x3260818160807f 0x4f2024c1030091 0x3a40aa41038206 0x15cc04589fa827b)))) (q (q (q (w 0x22a430681bd0182 0x58642388e3003e 0x38e4517837703f5 0x3a40b041fb9b76) (w 0x744049851f00ae 0x7ec1e882c307aa 0x18340de4057879a 0x24041fd89cd02c3)) (q (w 0xeec0c8876300ae 0xf4448f884711c6 0x268a02bc3cd03f6 0x3d143028057088e) (w 0xd7c00f83d501c2 0x13c26680930a16 0x15e274811f00d6 0x15c003c0070f11))) (q (q (w 0x24c285835e80af 0x33d47a983a2823f 0x18840df83611012 0x9fc495818f00de) (w 0x47c480806313f6 0x2c022882701d2 0x15c5b78847000e 0x3d4c1d2411f803e)) (q (w 0x5540df83151012 0xa4441389fb00de 0x2c0228b6f0552 0x67c0038057023e) (w 0x18c074801f1152 0x138c7148ebc8017 0x24c2858aff16fa 0x1c0058291009e))))) (q (q (q (q (w 0x2d7c0828847023e 0x552003cb5f0212 0x6aa005c17b0072 0x67c32e403985d2) (w 0x15e174805e808b 0x173a02fc01f1491 0x199477240638cd6 0x42633782fe8127)) (q (w 0x3b6a08fcd6d0cb5 0x23b447541ab850e 0xa1e75c85dc83f7 0x1672161c66b0609) (w 0xcdc13642e9833e 0x35444f1897a84db 0xc160938e9285ff 0x49a19cc04f0a2d))) (q (q (w 0x178417e4347893e 0x1efc228819d0e1e 0x1ec169864d0ab2 0x1ecc3e289510126) (w 0x55426c84dd09b6 0x37ec12981790326 0x22bc48e887b1226 0x6f203dc6710aee)) (q (w 0x1c2419040938c12 0x6b436c419d86d2 0xad42ed8c6885a7 0xcbc63442fd99ee) (w 0xa4420f43498652 0xf0c38d81908523 0x3dc47b434b8cd6 0xda629786a486bb)))) (q (q (q (w 0x31a1b7cb3b0379 0x7d2063c8730626 0xc2189c29b03de 0x311a018c555188e) (w 0x6d4224437789ca 0x13a42ac85550316 0x33c41978c168317 0x13c2007c0cf001e)) (q (w 0x8e2067c1d303a2 0x2db444f432f957e 0x11e023806a86f3 0x3c7c31e437b89c6) (w 0x6f21bfc8c5124a 0x35c26643818506 0x69206bcb1f0796 0x79414141a58db6))) (q (q (w 0xe0e2f5844a8507 0x98e1318a7f0319 0x177a1c2c2590cf5 0x38da1c3c7ad0276) (w 0xe2641e8ee11526 0xe163d2838512d9 0x138418583b50b89 0x8de11b81bc8617)) (q (w 0x362145c28b0ff1 0x205a1c9c1c7038a 0x9f44214395807a 0x3d409443978fde) (w 0x157400187928253 0x86e10d88da8007 0x23fa1cec5691221 0x19a403043a7804e)))))) (q (q (q (q (w 0xcfc09643a992ea 0x14b46f585c4867f 0xd5c41143ab8a56 0xec62748960875b) (w 0x20121d9c6030379 0x65c41843b5903a 0x15bc2b6834c832f 0xee61718092876f)) (q (w 0xf1e0278a010621 0xf0c1a58501060d 0x1fe440e88c4860f 0x1f6c12f87408697) (w 0x1d0c43d425f984a 0x71e0e381cb10da 0x2dc41bd84a50a85 0xdee07484d10aaa))) (q (q (w 0x11e1bd804704e1 0x582138c01d16c1 0x64451983cb8f92 0x9c44b0897501ea) (w 0xf363028385003e 0x2264453800102c1 0xf34000c8a1113a 0xf362b8801f0c0a)) (q (w 0x644140c2811e29 0x4d457980ff1466 0xeac28b839b05f2 0x67c00f804f024e) (w 0xf3e1e6860d037a 0xba603780bf05d1 0xf4629786051e29 0x4d41fa8bf705b1)))) (q (q (w 0x357423a85170a26 0x281c1e8855509b2 0x6f404784450dfa 0xf464b080f50c1a) (w 0xba41e886051df1 0x6f41e7896101ea 0x20321e7c3cd0c1a 0x4d41fa82f90362)) (w 0xeac28b85130736 0x25d47a2804f024e 0xf3c02b83a91432 0x2bc3cd003e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,38884604653131356489448748217614467103),(1,3911155618682440335366),(3,131955825270896),(4,98967590600839),(5,519971693202001500623472091158),(6,98967590600843),(7,810742501329780883),(8,657604719695413264),(9,1761425),(12,121509457936414),(13,14362787926),(14,121510666363086),(15,183),(16,65892213201735360400973840),(17,130868802688602808906743815),(18,1974491),(19,170161456581009091720979981990146307538975),(20,9297870661063897899023),(23,12550660253),(24,1035946675981107345),(25,15704932475),(26,12214255649),(27,91277847339953085911261201),(28,126456320417847),(30,12215099446),(31,20273120515096050092712021120447143958),(32,828755250840305799),(33,14698143901),(34,981886983817388059),(35,708177872841626550747164573727),(36,71946858811610900807382165356963610630),(37,927838841627598863),(39,14698602707),(41,126458401308791),(43,74961924139712844155584543),(44,16712081627),(45,96217939026059),(46,131956093378672),(47,12483715218),(48,120410953138230),(49,12618036865563303231567),(50,2676407962350506625884842403721156281785073686),(51,2072733),(52,9777116656828877479946),(53,119861264703694),(54,102266796482614),(55,4501536996335426945046),(56,1695901),(59,4665464295147507778444010981810218),(61,41875347272081345382504455502612070422),(67,16376414386),(69,8855423530570867408929),(70,16376414418),(72,136347428249630),(73,1925166),(75,9298140911678505844881),(76,1761437),(77,36876406926307849530499089),(79,66801121486524786289016966),(80,131952066846832),(82,57127464016958111372238895),(83,12766097227253968789533),(88,8855364976076176875535),(89,12416549003),(90,136904030019728),(92,1360113478899384334),(95,14698127387),(96,39881018441151757436835992793570820118),(97,114852565098913881226125341),(98,16376283314),(99,16980304017),(100,235303877918827),(101,96217871917086),(102,7969948304130679472264),(103,9298276004823047422086),(104,139099899060367),(105,16980304080),(106,1360113478899417102),(107,118761685901513),(108,1360112928808026126),(109,118761685917902),(110,139104328958133),(111,36876591411782778559782982),(112,2040048),(113,940945655644529078917372149817),(114,1288047087694594070),(115,995394484165582994),(124,3514715),(126,299615645461887276137289482254),(127,1288047087694594062),(129,127247965464211052829270038),(131,4501473984977803337766),(132,11437373171306787553299),(133,1080982671650783376),(134,8855473083357954695207),(135,103915929821352),(136,38219645775028732916483287467768012822),(137,6774919088359793276237139554197518),(138,118210050777247),(139,54408008319310170467590161),(140,1288046537603203086),(142,129207382008023),(143,139104932937909),(144,129207449108695),(146,11437512781245968597014),(147,1017933926738903222),(148,71032472414033340885360663),(149,102816082550923),(150,11437512780695877238806),(151,4501536996335426912270),(152,7969948288735503335560),(153,139103993290967),(157,10671595667),(158,5571466214289768374322),(159,2474746155720097595356687718596622),(160,36876037883342183842832395),(162,14351832620417824284678),(163,57496048109920639436951885544794873875),(167,8486322008206566809616),(168,139104932913368),(169,2028456387322359838346022978994186),(170,4501537009531177287702),(171,8080511661237051899962),(172,37783433399998032458252348),(173,10994750418568285085706),(176,1892398),(177,827016490425814930981164548110),(180,14429708435),(186,6973675491067398676618),(187,981871590655615111),(188,27716960374),(189,4501550554419013812280),(191,8043708259925788049435),(192,28992028790),(197,215),(198,28186722422),(199,27918286966),(200,28723593334),(201,28455157878),(202,4353913537139225280591),(203,36573917203500553495830604),(204,1099007516393037971),(205,1823976541990764550),(206,940929335145964265476970618906),(210,247613398103517349159771635746),(211,14508844018487257410486289),(212,36876406926325443863912462),(213,16712081565),(214,1751918947952836614),(215,12618104419557713788998),(217,139102985756733),(218,14497243343),(222,1425454),(225,309521584144435491191459741730),(227,9298212920341188534307),(230,8634062633025789968522),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,309521886412756851503273320474),(235,6789163014883785195658),(236,120960977658058),(237,846779546028277914),(238,4612217505313006092368),(239,257522661221303457866307723295),(241,23757373539),(245,1139547609553903830),(248,33853944816845430664527916),(249,36876591411765184360210458),(250,8855473062466562695215),(251,1135043461243691128),(252,14698610833),(253,846820507706706249576388157522),(254,4612217505313005895728),(255,8634058098081557733406),(256,24181431311148993462222862),(257,4612235522460898656348),(258,55012618834602977764950150),(261,13208400238163494641705),(263,86743637538542289527496718),(264,139104932790458),(265,124259512541362),(266,31435871731116696058249230),(267,55919534564749182701256838),(268,16711630971),(269,1135026966690226254),(270,37783285803524144230694929),(271,14942074387581001416719),(273,247605841542286926641138581510),(274,16980459677),(278,117269494126184688160931874),(281,30225322453892447301099559),(282,4501537005132593840166),(283,102815948431406),(284,747788327321254800621033611302),(287,12765696388745191309338),(288,14942272559708702466054),(289,837765199746654367),(290,7600878292668978028559),(291,70729023469513376347185294),(295,747786512751789650465547075598),(296,34156102417216046910119953),(297,4501550551669362327608),(298,36876406930837839584550929),(300,16980295867),(301,102816350814342),(302,11142342353119804121105),(303,9335110967619747152027),(305,1360510173384220876618152991292471604731494434),(307,292180448849430005111681400854),(308,8043748792322502131858),(309,4501537029324802768922),(310,4422075368418080772231588410023958),(311,34155991687194967395319822),(312,14631493838),(313,8486475169637500330190),(314,940939013525403961419945697309),(316,54408008319310177916690463),(317,138552895152284),(318,34155954825249060334985233),(319,76472601713312430122303634),(320,128655344189563),(321,792729753094307879),(323,931005871429635980159749652510),(325,708157922834867706985820971030),(326,623994321178711147178741071902),(328,124258908332213),(329,534822439094622193466812350478),(333,747788327911460538984306098190),(334,710613250030932999154857926673),(335,14698586323),(336,4501469473131100495894),(337,139102919475354),(342,14698569875),(343,4612217506962676211772),(344,16980517079),(345,16980517083),(346,11745468573),(347,14362001441),(348,41875550215019623198408184581956222993),(349,102815746965651),(350,76170960522693385527853179),(351,100949475365900790123454481),(352,9298212935736029659259),(353,302089712151728614191959236622),(354,7018293144695921463864569297854494),(355,4501537037571609673770),(356,12550643866),(357,614088989689316985125890285582),(358,3948067152569081397327),(360,1035947773545898086),(361,247603725516224686323537100806),(362,427414925608023961080626757365047582867462),(363,139104932872370),(364,24181431311140196295327758),(365,5111761502069724527679596390899759),(366,1927679194684670070),(368,4868357715826667284900997350473759),(369,36876591285657796515979290),(370,4178627032052375028906419399417882),(371,15168413909),(372,4442357790715453548602544925958166),(373,304564685535858085533243981838),(374,12617998490),(375,12618104419557713690646),(376,1058466323049701515),(379,16443400371),(380,128657626194065),(381,1657386792527724592),(382,96217804701712),(383,1794255),(384,4353841461399285653518),(385,2474746155720134506863633103118362),(386,8486520207831186456695),(387,56826971565961781539333572984324669454),(388,981871590654828571),(389,9187519000632232657100),(390,539804123670856232815307472938),(391,4501537040870547259440),(392,8671005662968737808584),(393,50183225198610909086043617702380429326),(396,55916029138370894235951130),(398,292170473846215007228316008462),(399,10551893420373029634070),(400,14020088513050138345532),(401,139104932872402),(402,11142315338119445266446),(403,1135035762783248462),(405,579418204780414449021329260586),(406,1135009370343432208),(407,6125881981042939786662924838977583),(408,1540267),(410,1053968765031506022),(412,120960977658010),(413,7342856270845887706040300701597738),(415,767558489845577924317393674262),(419,1017933926738870419),(420,101716369473552),(421,102262903357456),(422,14020088513050675347516),(427,1974429),(429,4353679325215831801870),(430,31240913378042831705264022370522632158464207675402),(434,7711644345302210756754),(436,16980336821),(438,9150666053128802877545),(439,12349218862),(443,14430052497),(444,837768498415755423),(445,1135026967362068503),(446,842269349062525062),(447,41875712484218715762078466484870701082),(448,792727004046802990),(449,1139547610694779085),(450,15705260155),(451,1053929734516383850),(452,139104396066922),(453,55500015417953797852650040129055219729),(455,108202698242195238399959087),(456,120960977428639),(457,166029410197518),(458,12214255644),(459,4665345441417797239818646549028894),(460,31131869222130632009891854),(462,1693489807252824152),(467,21376892397352551597660407676758220616943226077215),(468,1117013116325929079),(470,132506587021340),(471,126451823632439),(472,1777750),(473,1974318),(474,139103656787984),(475,1711436586065633340),(476,71028893439381638031335450),(479,12550840490),(480,465523393786755840861655188370248951742470),(483,8671005662968737808534),(485,708171525981028521994470285334),(486,74961924193767043591569439),(494,12765696388194831515674),(495,91277847448039477437923375),(499,8043618184635646017659),(501,14020088513050675216444),(508,1504246261309063182),(515,98968060428460),(517,1080983769819603056),(519,1053963273782313099),(521,1657386792259289136),(527,15168323762),(532,60152678570769512087882148296633573418),(540,1135043460707549394),(560,16980476117),(562,4501401918585793077279),(564,139104328958165),(565,16711909521),(566,136903896260813),(580,8080646800015084404883),(583,255041944258723001544604901393),(586,14508844000472858901004302),(589,2028466291749515992488444611100712),(591,124259243876499),(597,121510330286216),(604,136355213402167),(608,9335043409226149355674),(611,114861530230040104836759632),(613,124259512541365),(623,35666706289409375192080413),(629,13577312602188029493265),(630,16376021167),(632,1135043460707287218),(634,86441553765684210439553055),(638,9298212975317508284491),(642,134155586986199),(644,1017928976990388370),(646,4501537011730468978714),(657,1099006964489633939),(660,4353913519544891490351),(665,761195758334656650),(667,1017933376915914898),(675,12765628834750780792858),(676,126037084298715869127082010),(677,12322888959833724805134),(678,37783101309046414865981457),(679,120409141239967),(686,23757406307),(687,54408008319311277428695055),(689,15705358563),(690,1135009372893569078),(693,4501469454986541129742),(697,36876591285657796515979286),(699,1135033562149388407),(702,12322906976431257542670),(704,1135035761172635702),(709,337599989490859269897237404601989655625784),(711,14020088505352482938909),(713,102815746990234),(716,8634004047191259602959),(717,136905372786872),(719,12416548999),(720,1121528264047386837),(721,11437526291494759424041),(722,4353841461399285653526),(723,827016490278240978391219650574),(724,109411771653779054783848495),(726,136355549880488),(732,14905446625006609326090),(735,4501469454986473979918),(737,12765561280206010277917),(739,304567404733508494113661730833),(749,1433769),(754,16617195862012035563948715911860674566),(755,16980582545),(756,563014830714740765),(758,1135020368278282318),(759,16980582607),(761,136904969969843),(763,6125867125761287662359525789655054),(765,2028466291749516073564784185065478),(780,827014676003959742973000204302),(783,36876591177562608963338254),(787,1135043461982658740),(791,76170813065839330475040839),(795,114852565098911132782780508),(796,14832836811),(797,12550840474),(798,36876591411765734720004122),(800,8670811983991410868358),(805,1801505829498290228),(807,9298276030116445962375),(808,120410952818823),(809,62266321312731443424788495),(834,931005871429744064899861381174),(835,1035930181091385402),(855,12323366350190788861966),(863,522447874294402413589281587222),(864,1135009371148738588),(865,466993),(866,6862999539571422896186),(872,1802441),(875,139104060407869),(877,15089887040847405711394),(878,8486484144393913065499),(882,3547451),(888,8043744286519219970071),(889,3514641),(891,76169927532036406706036751),(896,10551803340134145040398),(900,11585104777371481120794),(902,14647165183078376472610),(906,11031603344631304355874),(911,13355924648408021327914),(918,37782879876059936313393181),(919,1909594969401598011),(920,76170813119880326979903527),(923,8633778867209890963487),(925,3547447),(927,1135026963469000734),(932,108203214751035348977377327),(934,3285347),(945,3514703),(950,1035908187906162790),(955,3514711),(956,972892431967518868),(964,1080944184179867760),(967,1116972981198831736),(970,11437373169657520209951),(977,3416427),(981,747786513489713412628992614414),(982,10671497351),(984,1053922586415644778),(988,3481969),(990,139102919286943),(992,108202661326189092844003375),(995,3449209),(1000,10551929453568162258970),(1003,13577366650333038239821),(1005,139104597401805),(1007,136355885326525),(1009,13872496542763753201752),(1016,8855148803294063091727),(1023,15827837888383175770134),(1034,120960977551443),(1038,2072721),(1054,1974441),(1056,8043618185727237677083),(1064,14497251528),(1083,11585118278274758623261),(1086,1135006073687965820),(1093,121510531891336),(1114,8855473096552094556231),(1132,13208413754460270542886),(1143,121510397894811),(1177,1612353544764842019),(1178,16712007884),(1181,7600878300365559554063),(1185,10551947470165694996502),(1186,8486484160886587252763),(1187,1135033564565299302),(1192,3481959),(1196,98967590625448),(1198,108203325476538537428508710),(1200,1753174),(1201,14698373277),(1202,14429692049),(1204,10671472775),(1210,136353804632183),(1211,136354878374007),(1212,11142315338119512449038),(1217,9187564042676223008968),(1218,13577348635934796931113),(1223,810742502202261534),(1225,14765744282),(1232,14429708430),(1233,14429708442),(1238,8855419042361449373723),(1242,3481935),(1244,16175005897),(1246,3449143),(1248,6369256027706776000641441565368346),(1251,138553096355963),(1253,3416379),(1254,12322780866295170981919),(1256,309519165923766794971609792538),(1258,1134987379708313724),(1260,1135009373028253852),(1261,1507501),(1266,8486340029207381065789),(1267,2072783),(1268,16980353224),(1270,16980345005),(1274,16980336794),(1275,3481903),(1277,8855419025868774957083),(1282,1139531116812337362),(1283,3449175),(1288,65893357062023359596052636),(1291,10671513742),(1298,3547439),(1302,16979976365),(1304,3416445),(1305,3514655),(1307,1053962723153666195),(1309,113812004135051),(1310,100063880265782),(1326,12550660243),(1330,1135028616763613340),(1333,842260551895662682),(1334,896306371543924372040243961903),(1335,16980517080),(1336,14698143891),(1337,9298140883638609731611),(1341,3416411),(1351,6715263390866586460175),(1353,16980517037),(1356,124523824063859528122957904),(1357,98968060395688),(1360,10670530575),(1364,138553096478876),(1366,927821796849270862),(1367,1135033562417815654),(1369,8486340030308973068315),(1373,1080965077316993168),(1375,8486484158686758821927),(1378,9298010295746184970396),(1401,927828394320977935),(1405,86868532969502),(1409,12322933991431280402446),(1412,981902378591944872),(1413,14698610895),(1415,26296202859679909463449614),(1417,13892837511),(1418,139104597278907),(1420,8043708243427744768027),(1421,14020088508102268911676),(1426,3449191),(1428,118211594215559),(1429,995413729243398294),(1432,16174768301),(1435,14832853192),(1437,12349464721),(1443,1482928),(1444,131953543463056),(1449,1135043461982617789),(1456,1802455),(1464,1769677),(1465,14765686987),(1470,102815948423322),(1472,109412398870107956041179215),(1473,136903627784342),(1483,1777868),(1494,26599578080272879938953242),(1511,10551929453568162258958),(1522,118761685926023),(1528,12617908281),(1535,1035947773277429850),(1541,104576695564619044209549341),(1544,13208413754460270772294),(1553,1704025),(1554,129207314825421),(1579,139100771664026),(1587,16175038676),(1588,810742502202146832),(1607,139104597401773),(1612,968389380350853254),(1633,1704140),(1634,16980336848),(1644,102816485294234),(1645,819754099772031030),(1648,127005807689782),(1650,981904030141407378),(1655,14765645969),(1656,1441961),(1657,1384593),(1658,1540277),(1659,1482909),(1667,6369300612288459218998474782474287),(1668,100949475365900790123339790),(1669,12416548918),(1683,950361788171845811),(1688,8855274904080005603375),(1691,1135039059975954544),(1693,96217938968721),(1704,1802447),(1710,12617969311018801094687),(1712,7600896314770914394139),(1718,16980582641),(1719,98967926202503),(1721,810746351097077906),(1722,837768498281513018),(1724,986391134678106271),(1726,71333560152741101678542877),(1727,11745353863),(1738,788217355763310608),(1739,8634062630277010899082),(1746,1135026967362044060),(1754,37783396502000237560561704),(1756,13355929156955920621615),(1757,1135039063197180016),(1760,1135009371282956318),(1764,1080981022584717456),(1775,14698127514),(1780,11437373169657520111647),(1781,121510733488343),(1785,9298194954321929101383),(1786,120407194738827),(1788,761937),(1795,120408268595339),(1808,127004197077022),(1812,1769641),(1814,8855148803289835233310),(1819,1053941280395296874),(1822,927840490828922958),(1823,8486430115490425069607),(1833,8633913996085943459883),(1838,1035926881885814886),(1845,1135039062123438192),(1847,23878056036510077672480790),(1851,109412398870107956040917039),(1853,12617900177),(1860,8855491110951476633678),(1865,126458199982199),(1868,96217939001489),(1871,136904030511321),(1873,14497210513),(1875,1286289),(1886,1080962878159519856),(1901,16712081628),(1902,1802385),(1904,2072757),(1933,1053944579600900150),(1937,1135035759562022942),(1939,7600896314764337471503),(1940,8855364976073895190575),(1946,12550799517),(1947,1135026962529476624),(1950,6862891436128740794384),(1952,12550774929),(1955,981886985562972214),(1956,981883686357368922),(1958,91278068826982759924899854),(1963,8043708236831480209423),(1973,9298140900131283918875),(1980,981897980947685454),(1994,1135035758622498832),(1995,981886983012835344),(2005,708177872841365309530366246959),(2008,1974492),(2010,1794193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574514 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc17186051e35 0x226401e83a9102e 0x6f402b88ad113a 0x15e00f83cd0c1a) (w 0x11e2738211008d 0x11c4b080f50795 0x15c10c81911466 0x1ae273806a808f)) (q (w 0x11c02b866f12c2 0x238413a881a808f 0x181402380008363 0xc2a000c571003e) (w 0xba2023c04f08da 0x2702185c0f50cde 0x1bec4e581370c0a 0x205c0cf893b0e02))) (q (q (w 0x13e40a8439b9132 0xc2c036839b115e 0x18340de804712c2 0x402b8219003e) (w 0x166c07040018c16 0x13a41bd40478666 0x29ec4e581b080af 0x1c440c406d9462)) (q (w 0x11aa0a8c7f9037e 0x11ca0d8c1f91d3e 0x1b12185c5570da2 0x6fc40c85db19ee) (w 0x51411687948667 0xa240f6822305aa 0x35419288210412 0x68409b814906b6)))) (q (q (q (w 0x28940c689bd01ea 0xadc33781810dca 0xe9a0a2c2310316 0x26b47b5835b11f6) (w 0x3d433781a1029a 0x23a20a4c18b056e 0xc7c0e388dd004e 0x3d40cf81490182)) (q (w 0xadc33781911466 0x27dc06c414d8316 0xc7408c83410dfe 0x22c0a28736838f) (w 0x67c03281351bbe 0x62c15b80f50cde 0xd41408fb5037a 0x516305801f0002))) (q (q (w 0x5240a6831f11c1 0x19bc0c88a3301ea 0x1920a4c18b056e 0x67c40e8067008a) (w 0xadc01a80f50cde 0x7c14080010316 0x6f430581450292 0x7c1408001006a)) (q (w 0x5162ff86050c1a 0x14bc0c18b1b1189 0x377c4c988190a3a 0x11dc6ae414d826a) (w 0x27342ac815309b2 0xfec0a5845108a6 0x53445b81470afa 0x182c4598f27063e))))) (q (q (q (q (w 0x22e407a819f037a 0x1f540a288bd10ae 0x1ddc3b18a3302f2 0x19bc140819101f2) (w 0x401a818b056e 0x51445f860d003e 0x2472000c5ff0c0a 0x9e48b8909004e)) (q (w 0x51611885bf06b6 0x7bc1428bf10249 0x7241b0802707be 0x5140d081f30c7a) (w 0x604512818d137a 0x3972013c01f006a 0x33dc15a81458bb6 0x52e2ed8e3c828f))) (q (q (w 0x16fa001c1cb0005 0xc6a0a6c1ef067e 0x1cf42bd820b0b1a 0x424155821f0006) (w 0x217471f812d024a 0x67c00f80c111be 0xc7c0c68b25137a 0x20c04481911466)) (q (w 0x532060c0f50c3e 0x62c15b80f50342 0x1bdc0f781c682a7 0x60e35e819f155e) (w 0x3de455f808f038d 0x23e34b86bd1e8e 0x134125819b0b71 0x3c40d185bf0ad6)))) (q (q (q (w 0x3ae0de82e301d6 0x133c55483d3013d 0x13a45858da5036a 0x279c0388d510026) (w 0x226407480f512c2 0x182407540f1803e 0x1a1c45d88570b5e 0x3ae00f88990002)) (q (w 0x22cc07585730125 0x400f86870c0e 0x13a406d855881d7 0x226407a80f112c2) (w 0x279c4e340db803e 0x3ed440e89c68337 0x6f40f78e6f1a62 0x36c30388b30c12))) (q (q (w 0x7c45d889901d6 0x62c4b040db8002 0x29c2bb40eb81ea 0x1bec1088b8314f6) (w 0x4c2053c97700a6 0x11cc1f783e30912 0x2642ac8b711b92 0x3d44b08fb509d2)) (q (w 0xf1c4b0413181d2 0x2582094c0e90252 0xb8a0d0c0f504e2 0x18240de84f5014e) (w 0x3042053c001003e 0x2c9404288ad0006 0x3b40c6830101c2 0x258474983c301e6)))))) (q (q (q (q (q (w 0x210440b889d014e 0x2294454803d1142 0x7c07481290342 0x430380db0b5e) (w 0xe41748092810b 0x4dc1dc40a78002 0x227403088171d26 0x400f80a7007a)) (q (w 0x259401f8960814f 0x1144a2817f10ca 0x67c03785a504da 0x17cc2a4403f8002) (w 0x9cc37d836b0a4a 0x154c4a18577102e 0x84401e8841003a 0xebc749805317fe))) (q (q (w 0x214053803f12ee 0x36c000801f0c0e 0x7c17f8128807f 0x62c37840858002) (w 0xcb2042c01f010a 0x18241bb81bd0572 0x1a4400083110266 0xfc06d8697010a)) (q (w 0x19c31740a785fe 0x155409a84d9175a 0x3b600085311bbe 0x4d409b89f50d81) (w 0x1afc61240ed81da 0x3ce2aa830b09b2 0x2abc2f680290d5d 0x3cc296852f1986)))) (q (q (q (w 0x67c34880011f6a 0x3b407286ff136a 0x21417f80a712c2 0x29e01f80db0d2e) (w 0x171c26c81f90fed 0x258409b83c304ce 0xf444e8061102e 0xbfc05388a51152)) (q (w 0x21435e8001003e 0x18601f80db0d2e 0x23a053c03f0336 0x18240de8067008a) (w 0x271c0428001003e 0xfc03080a70d2e 0x1fe201fc5fd01b6 0xa8415f84d903f2))) (q (q (w 0x3d445d88bf1166 0x6443b18035056e 0x400f818b1d26 0xca408b834880c3) (w 0x14c41f7888b0bb6 0x15642aa8b7108e6 0x54c6ef8822810b 0x2bcc30f8135026e)) (q (w 0xadc07a819f1f6a 0x60439d8061006a 0x400f818b1d26 0x94303803f0126) (w 0x29e19987f880c3 0x11430f80c11e4d 0xadc07a85af033e 0x3a4c3038061006a))))) (q (q (q (q (w 0x400f803f0316 0x5fc18381128183 0x3a9c579861f128a 0xadc07a819f0182) (w 0x1ddc3b18061006a 0x62c74986070322 0x24c000801f007e 0x60c08840618bfa)) (q (w 0x4d469b85ed09b2 0x14c46ef80670aaa 0x7c01a82b701ea 0xfc0c5860700c2) (w 0x1fe2060cfb50002 0x36e45d88b304fa 0xd0c1a283991565 0x3ce0df882281db))) (q (q (w 0x3b40e3814f03de 0x2bcc060808b01b6 0x4749819f1f6a 0xd40c582b701ea) (w 0x181c030801f007e 0xd2a060c609037a 0x19c13e8045011e 0x102c4e38f790d32)) (q (w 0x18240de80c105a2 0xadc07a80010c0e 0x7c01f80350316 0x1ba01fc5fd00c2) (w 0xf417f8131017e 0x7c2b183050502 0x3cf2030c03f0002 0x4bc6b0807f1f6a)))) (q (q (q (w 0xc14140819f00de 0xfc17f801f0ac6 0x1a12047c0610002 0x6c459d84d9062a) (w 0x205c380824503f2 0x23c09888991152 0x1f140c88a3300c2 0x158c182828102f2)) (q (w 0xfc17f8611003e 0x11d40fd40618002 0x15540af84d90a12 0x1ddc0cf85311bbe) (w 0x42b183050322 0xbfc00f803f0502 0x23e030818b056e 0x1364211881503f5))) (q (q (w 0x7c2aa85570616 0xc5403d8930817f 0xfb44ed84c7126a 0x2e5c661808508a2) (w 0x14742968b370a5e 0x22c7da8737017e 0xadc01a80f5011e 0xbfc30880610316)) (q (w 0x5e43bb87b30faa 0xc14140819f0322 0x400f803f0ac6 0x3d41d84061804a) (w 0xa04075806e80f7 0x28f2042c01f007e 0x229c450881704ea 0x1b943ea80f1010a))))))) (q (q (q (q (q (q (w 0x6040bc806f01f2 0x7c01f82810322 0x2160308045086e 0x14c06b85a110a1) (w 0x7c04289771d26 0x113a042c0710002 0x136423283bb0c72 0x1cc2338ea319de)) (q (w 0x3d403080450c3e 0x62c74982b7006a 0x7c01f82810002 0x30630781bc811f) (w 0x1cdc0a889e7004e 0xd474980f5011e 0x1c4042818b056e 0xfc000801f0502))) (q (q (w 0x3d404c8960804f 0x5fa042c01f007a 0x214072826d0516 0x9c030819f1d4e) (w 0xf401c81911466 0x7c01f82810002 0x29c06d81bc810b 0x62c15b8001117e)) (q (w 0x38f42af81a8811f 0xbf40a38cf71d7a 0x251204cc2b50bb6 0x6f40328af3029a) (w 0xe40c0873b033e 0x3d4753808f0132 0xf4042818b056e 0x18400f8281033e)))) (q (q (q (w 0x216013803f0002 0x1bc07a801312c1 0x400f82810072 0x1840428045007e) (w 0x75440e88ae8133 0x14c01840a7803e 0x205c053801f1d26 0x26445388a1113a)) (q (w 0xfc000801f0502 0x1840428045004e 0xe40d0806e8063 0xfc000801f0502) (w 0x1840428045004e 0x2284170889c8133 0xfc00f80310132 0xc6042802700c2))) (q (q (w 0x2b1409282570505 0x2cec73d8299062a 0x6f40a48f268133 0x60439d819f0132) (w 0xadc07a861f00e6 0xd40c58e93008a 0xfc000801f0502 0x1840428027103a)) (q (w 0x28b432940998062 0x23a2053c5db1dc2 0xa2036c8db00da 0x29c036807f0042) (w 0x26439b808f00ca 0x3a4c07a818f0c3e 0xc40c582b7006a 0x67c0138085008a))))) (q (q (q (q (w 0x7c01f82810002 0x2bcc1d9402180c2 0xa61ab8020804f 0x1bc171807b1139) (w 0x180c3008053037a 0xa0400084710ab2 0x114010801f007e 0x133a018c0610052)) (q (w 0x1294255809f0056 0x15544dc8a6f1b4a 0xb94074807b12c2 0x7c140803900de) (w 0x843008029008a 0xc4000803f00c2 0xc0402982928057 0x229c450889d048a))) (q (q (w 0x7c018802b1132 0x843008029008a 0xae000803f00c2 0x88413082df1611) (w 0x2f405d83a50746 0x1cc0138471054a 0xd474980f50c3e 0x1804015818b056e)) (q (w 0xfc1408001033e 0xa40228021003e 0xc4c2fb400180c2 0x2941d1402180e6) (w 0x8d403982850372 0x8c40c08a25064a 0x1746bf8788804f 0xde40f082428053)))) (q (q (q (w 0x14d40828b2a8057 0x49c02785cb03b2 0x3b840a54031803e 0x1167708144807f) (w 0x14e4958275104d 0x441e8ee1131d 0x1860f7802680bb 0x180c6ba8e5d037a)) (q (w 0x244549883d1dc2 0x22ca032c0011ada 0x7bc05c406d80da 0x1fb44118081051e) (w 0xc8a03dc81b104e 0x200203fc2d71a4e 0x21640787ed04ea 0x24a047c2310765))) (q (q (w 0x62c4b0809984fa 0x4421881d0fde 0x442389e71076 0x6f405381a8813f) (w 0x1fbc0c5825512c2 0x279c000883b103a 0xa0400088430b1a 0x211c425809f003e)) (q (w 0x414007409f8002 0x36a007c2691346 0x2d82052c8bf103a 0xc604f80310242) (w 0x264c4f6825f172d 0x5ea053c52f0aaa 0xc543228125096e 0x2c2455d85c3191e)))))) (q (q (q (q (q (w 0x3b842aa8e290a3a 0x60439d819101f2 0x156c45a87488177 0x17ac32285d10fc6) (w 0x2e5c4f48b730fb6 0x2ec26c84f709e6 0x2940f7807b0472 0x258430481bd0056)) (q (w 0x1f140c08a25103a 0xe40c68b2502f2 0x239c04c880c8057 0x279c4b0802b1252) (w 0x19c04f8031014e 0x176c1f3402b903a 0x3e5c13e81bd145a 0x2074015840b1ef2))) (q (q (w 0xc405389e712c2 0x28b4022402b9dc2 0x3bc0d686ea808b 0x16542cb80150076) (w 0x104c057813f045e 0x6f40fa808100ee 0x5e437987b3008a 0x237c168845b0322)) (q (w 0x21a4484891b0dba 0xac40288bb122e 0x19c4b08039103a 0x7c4f38031014e) (w 0x3c51680d0802b 0x3e77089a104d2 0xfa018c5471229 0x6bc30880450786)))) (q (q (q (w 0x258426c8a0508ea 0x14bc093855513da 0xa040c887770ac6 0x3a04cc469003e) (w 0x27c4f38099044a 0x116c166400f8072 0x3af46348f490177 0x176c022803f1c6e)) (q (w 0x166414d403f945a 0x2f60c08a25004e 0x53c48a81f5006d 0x29405e81ef1c7e) (w 0x604512803f037a 0x207401c801f0502 0x23f436e8030806f 0x3c01b89608063))) (q (q (w 0x544f380dd0132 0x15aa007c039013e 0x84200ace2d15e6 0xe0c185403f83d6) (w 0x842052c1b10a5e 0x2d42aa40d189ce 0x29401f40b589f2 0x1fa01fc5ef01a2)) (q (w 0xfc2b1801f023e 0x14c413d400f801e 0x24a01fc11d0622 0x163403fc961071e) (w 0x20ec42388431096 0x2544303803f0002 0xe441b884d0e5e 0x62052c001108e))))) (q (q (q (q (w 0x1c46a880d79552 0x20444b2801481b7 0x1fc30485e9037a 0x29441f80db1076) (w 0x3704397858d12a2 0x211c421884d1096 0x1fe01c8001106e 0x230c459858d071d)) (q (w 0x24c052c8bf1176 0x634592896101cb 0x8bc03b40eb8072 0x41c1e48f290006) (w 0x2c942c688d9071e 0x1cec0f78109031a 0x3dc01140ed8302 0x152c2b580030156))) (q (q (w 0x2c440481410f82 0x7bc08488e3116a 0x9f440640038e76 0x60400180ed11ce) (w 0x63459281910ec6 0x18240de8fb50007 0xe44b085af003e 0x8e17f803f01d6)) (q (w 0xc0c0c381c307d5 0x2c0c056820d07c2 0x20420982fb0172 0x1bcc40281f508b6) (w 0x60451281910ec6 0x245c0bc87d50f66 0x6f47da890910d2 0x247441189e50c12)))) (q (q (q (w 0x3ac011891b11be 0xbfc01f80430072 0xcb2055c00f00fe 0x18240de827d1f6a) (w 0x2abc69b85ed01db 0xbfc01f89610156 0xf8c23940ab801e 0x13a45b8855909aa)) (q (w 0x67413140f1820a 0xf0c49988dd1632 0x1b9446c858d1be6 0x2c940bc87d50302) (w 0x17a44954105831a 0x20aa083c901104e 0x41449889050bd2 0x3b74753851d020e))) (q (q (w 0x16bc00f800303de 0x63459281bd014a 0x62c4b089c70072 0x3a9c2f488228007) (w 0x21dc034410591fa 0xf8400b803b0842 0x8a4119822f041a 0x2e458180ad05f6)) (q (w 0x116c03b84eb015e 0x41440281f50102 0x242447e88df123a 0x1bcc00f8003122e) (w 0x1b9451281910ec6 0x2940bc87b30302 0x6345928609037a 0x62c4b089c70072)))))))) (q (q (q (q (q (q (q (w 0x5e303800f0156 0xee13a80711021 0x20dc4268845107e 0x1b940c880f90002) (w 0xa040bc87d50302 0x1a617f8039003e 0x285c055c05f0a6d 0x1c404b818b0042)) (q (w 0xa040c08a250ac6 0x7c30781bd0072 0x62010c2ff00d2 0x11442ab855909ee) (w 0x212c422858d051a 0x77200cc8471086 0x1ec43c7858d08b6 0xa400889d5155a))) (q (q (w 0x2f2008ce071afe 0x440de80a503de 0x29c401c818d164a 0x35fc33a858a8023) (w 0x6f407181dd1c0e 0xb6c2ea834d08b6 0x245448e89e5100a 0x4448b891b11be)) (q (w 0x3ed407889610086 0x5e43ea87b314e2 0x7c14080210032 0x6f2008c0010072) (w 0x4c07840298532 0x5f402a80b680d3 0x3a9c14c80fb0246 0x34ec59d8e99012a)))) (q (q (q (w 0x2a640cb8c1080ab 0x23843eb845b0786 0x247c492836d100e 0x25e3d9890b1246) (w 0x37cc483845b01bd 0x94a056c80f11d2 0x77407184511846 0x1ecc2c680ad0baa)) (q (w 0x209a056c1790faa 0x24ac3c4827500b6 0x16e05088bf1202 0x239c48280bb1019) (w 0x15404b805b015a 0x1b940c880f91afe 0x2c940bc87d50302 0x640348961031a))) (q (q (w 0x156000801f0502 0x9c1b6838f11c1 0x1540de80a503de 0x2584008818d164a) (w 0x7c140801900d2 0x15601080010072 0x29b441181470379 0x237c48a891d04ea)) (q (w 0x15445d891711fa 0x604372819101f2 0x63c3d181790faa 0x8401c801f0502) (w 0x3c00b80118022 0x209443b88fe801f 0x3840074017924a 0x3c549805c801f))))) (q (q (q (q (w 0x15603288bc8043 0xe402a80610711 0x319a02ac603037a 0x174c01884610a3a) (w 0x237c48a85a900ce 0x6f402a88bb11fa 0x63c07c87a30c06 0x8415986010322)) (q (w 0xe400f85fd0502 0x17f40074021801e 0x9d41ab881080b7 0x1b943ea8025107e) (w 0x3240c0817901f2 0x441b884d108a 0x25e00f82810072 0xb0a050c16904d1))) (q (q (w 0x22dc45e85471542 0xfdc23b81f0814b 0x137c2e1858f033a 0x249441288ff0286) (w 0xe3c2c880a5004e 0x341c0f780a112c2 0x1474301806d037a 0x63c3098fb106ae)) (q (w 0x60437282dd01f2 0x63459281790faa 0xa0401c80970c02 0xeb204bc025003e) (w 0x245448e88fd04ea 0x25e01280971176 0x5e407c86e50faa 0x16c14082dd0302)))) (q (q (q (w 0x840078039003e 0x3b6c02c80d68043 0x16e6b680010356 0x192a050c0a51175) (w 0xaac3a683eb08ee 0x5c2ae836b0b86 0x1f04492882511fe 0x1b4050803100c2)) (q (w 0x258437287d5164a 0x6340c780f9037a 0x180c4c1818102f2 0x16428e8a6505ba) (w 0x16c0d58edb0c02 0x86433880390bfa 0x3c01080179ada 0x38b4579824e801f))) (q (q (w 0x14bc30682f9037a 0x15340b040218002 0xc47da87ee8063 0xbfc41d8021109a) (w 0x28944228847106e 0x24400f82810302 0xec42640218002 0x6cc2d4403993ce)) (q (w 0xc240de851d0c7a 0x1e8c033860d058a 0x20fc01c883b031e 0x1b940bc87d50042) (w 0x2440c880f90302 0x20dc00f8281108a 0x32c408403b8002 0x21345368275037a)))))) (q (q (q (q (q (w 0x20fc01c883b0076 0x211442388370042 0x604372819101f2 0x63c3d181790faa) (w 0x4048801f0502 0xe604e81bc8043 0x6f201dc2650145 0xa5c0de405b847a)) (q (w 0x25604a81bc80c3 0x6f204ec2770379 0x99415340a1852a 0x2961328b488147) (w 0x6f2056c2651575 0x35bc0de40af9ae6 0x2ee6bf81bc816f 0x6f2064cc990379))) (q (q (w 0x8140de40cb848e 0x37e10b81bc81af 0x6f2078c4ed0379 0x99429140fb9b2a) (w 0x42651681bc820f 0x6f2088c1db0379 0x176c0de41139cf6 0x47615e81bc822f)) (q (w 0x6f208fc6410379 0x4540de412186fa 0x48e09581bc822b 0x6f2092ce070379) (w 0x9940014045808a 0x49e0c582b68007 0x37d453887ad0ed9 0xdbc4b480de8253)))) (q (q (q (w 0x43c00f8029012a 0x44c1b78b470196 0x143204ac029012a 0x14ca06fc189030a) (w 0x6e40dd80a302da 0xa144bc80730096 0x28e09d80aa8097 0x382055c3670445)) (q (w 0x384008410f802e 0x1004055412b8c02 0x20b411f81f306fe 0x3e4489890714e6) (w 0x182c09540ab8322 0x27a095c60713ce 0x1fa098c6050bfa 0x1fe09886050bfa))) (q (q (w 0x1fc087c605021d 0x4c601588ba80ff 0x170a022c02b0089 0x2e417a84bd01be) (w 0x1b740408b03027e 0x7d447e88df122e 0xac1da807b1212 0x19c093812b103a)) (q (w 0x1d8c022800f014e 0x604512819101f2 0xb42022c1310972 0xae05380450056) (w 0x70c181818507d5 0x16542cb82fb0172 0x2014275845b0102 0x1ecc094809303ea))))) (q (q (q (q (w 0x60451281790faa 0x245c48e890910d2 0x247446f882313ca 0x8c07580431236) (w 0xac007818b0256 0x49a011c07f0972 0x552022c00f01ca 0x6b438680ef062e)) (q (w 0x21dc0e087050e0e 0x8a42cb83c50446 0x13ac0408b03045e 0x4140fa880500ee) (w 0x247447e88df122e 0xc43489091236 0x49c000801f0126 0x1d8c0bc87b3001e))) (q (q (w 0x1140c086e50322 0x12e40c68b250046 0x271a001c12b0056 0x34dc2f68aaf01da) (w 0x49c095802b0006 0x43c30285fd001e 0x37404c80368007 0x4048812b013e)) (q (w 0x3e00781270006 0x17402a80651229 0xc140800f1526 0x25c008400f803e) (w 0x64407c81790faa 0x404881810dca 0x3c00f80030502 0x35d42cf8040801f)))) (q (q (q (w 0x10c4c989ed02ae 0x15f2008c52f06d2 0x1fe2011c45b0102 0x22dc0b08023103a) (w 0x22f445f88b30022 0x2440c887630256 0x8400f82810002 0xc0a008c003001e)) (q (w 0x4d4216839d0dae 0x264c18580bd09b2 0x33140b082f90aaa 0x5e43e2812b0a5e) (w 0x7c14080010122 0x44001800f0042 0xd9c03a82228057 0x238418187ab03e6))) (q (q (w 0x2374794881b0ffa 0x7b40c08a251632 0x3bc169403783ce 0x4fc1b3836307fa) (w 0x116c040830307f2 0x23fc41288070286 0x6443b1890b123e 0x1060f381ed038a)) (q (w 0x24047ab8f4d1001 0x1c2415586da808b 0x1e443c9824103e6 0x16a438f856d03c6) (w 0xdc0208231008a 0x2f40e281ed03ce 0x4ac034881d0036 0x1e8c0c086e5144a))))))) (q (q (q (q (q (q (w 0xa040008091031e 0xac0088571003e 0x3c010822502c2 0x4600785ff0006) (w 0x22fc3fc8d310439 0x22cc0b08fb50057 0x22f400080910256 0xc0078011118a)) (q (w 0x36d428e8202806f 0x2614015822b1dba 0x5e43d9857102c2 0x2e042ea830d1186) (w 0x63c3d188b3116e 0x231445f801f0502 0x2440958037117a 0xc00780110002))) (q (q (w 0x6dc119813c8057 0x276409a80d5062a 0x294181828f0102 0x60451280bd100e) (w 0x7c14080010122 0x247c485812b11c2 0x2094008892506d6 0x10c0158fb50006)) (q (w 0x3c0b080030042 0x15b41ff8222806f 0xb1c19d85290492 0x156c1b0838d1b72) (w 0x29402584f10746 0x1e8c0c08a251f6a 0x17c0218011031e 0x7b4118812b146e)))) (q (q (q (w 0x24401b802703ce 0x8400f82810002 0x3c0b0802b0006 0x1060b0800e806f) (w 0x1f54135833d07d5 0x13fc181404382f2 0x17ec0e180430d36 0x3541fc82fb0b2a)) (q (w 0xa3c040845b061e 0x2f440381ed03ce 0x6443b181790f66 0x7c1408181144a) (w 0x21b4485812b11c2 0x2092021c003123e 0x6c02183870bd2 0x244095801f00d2))) (q (q (w 0x3c01580210002 0xdc47f89230082 0x10e0088003124a 0x28c022855b0851) (w 0x8c400f82811d4e 0x1c7c480404b80d2 0x1624055855b1cee 0x3b741eb85ad0a3a)) (q (w 0x7b411887ad19e6 0x1b4554806903ce 0x10c01381e50096 0x3c010802b0082) (w 0x63c0c08a250f46 0x7c14080010122 0xc01b80110256 0x214011805280ab))))) (q (q (q (q (w 0x12c0368055008a 0x1d8c0bc87d50256 0x1b94512819101f2 0x440c787a30302) (w 0x40488043006e 0x3c010801f0502 0x17fc01580410006 0x3e0708003801e)) (q (w 0xc00785ff002d 0x95440e87f68007 0x22740538f47001f 0x22942c6809313ce) (w 0xc00f88ad1152 0x9547da87f68023 0x227400885650126 0x22b4454858d0c0e))) (q (q (w 0x5e00f8003114a 0x22bc00b85e91141 0xf440b88990022 0x17f400f89770006) (w 0xe9403980ca8023 0x116c45080610c32 0x1fdc44e809919b6 0x1d8c04a80c10212)) (q (w 0x3c6c0c880dd1152 0x7c000883512ee 0x227200bc0110006 0x3c6c00b89e7001e) (w 0x22b4454858d0022 0x3e00f8003114a 0xdac0ee8df91635 0x22a42c6800f115e)))) (q (q (q (w 0x229401e88171132 0x5e43ea88a7115a 0x7c00889771e36 0x1c2424d400f8006) (w 0xcac03181f30c7a 0x394c01381e90286 0xecc00d88a109b2 0x226415882b314de)) (q (w 0x20d401e88171146 0x6443bb88a70002 0x227478d81810dca 0x228200bc003003e) (w 0x5c4578275004a 0x3e4372800f0c02 0x5e40c881810faa 0x25dc00888a71e36))) (q (q (w 0x229401e88171132 0x6a2007c01f0006 0x463fb801b0102 0x179c049889d01a2) (w 0x3c10c88a50bde 0x5e001801f1152 0x22940d8803f0021 0x17a2008c01f113a)) (q (w 0x44450806b1d26 0x5c45780930c0e 0xf440b88991152 0x3c10c801f0006) (w 0x14944e840118bfa 0x3a00bc8a10286 0x1cb4450402181c2 0x16444e88af011e)))))) (q (q (q (q (q (w 0x229c01086011ada 0x205c44c800f0022 0x3e00f8003007a 0x342c0eb40118c0a) (w 0x27b44c98cdb02da 0x7c01e852f146e 0xd846be402181ba 0xcac26f863d0ba6)) (q (w 0x227445383fb0286 0xa3c04082008047 0x31c06987f708a2 0x22841fd802312ea) (w 0x182c729889d0042 0x3c01e881702c2 0x4478d88a9114e 0x7c44c8001106a))) (q (q (w 0x182c00740018006 0x1fdc28e82f88043 0x22b41d4803102b2 0xf440b836b114e) (w 0x8444e8017003e 0x22a400088af06d6 0x3c01e88171132 0xc0088f1b114e)) (q (w 0x600785ff003e 0x60008047001d 0xe07b81ed0259 0x642007c0b102c5) (w 0x3c48040118ffe 0x5e19b8000801f 0x2010c3710001 0x96c00040238476)))) (q (q (q (w 0xae0b98000804f 0x2018c1710001 0x5bc000403782ca 0x1060b58000807f) (w 0x2021c3550001 0x59c000404586a2 0x12e1ba8000808f 0x2029c15d0001)) (q (w 0xd7c000405586b2 0x17611b800080b3 0x202dc05b0001 0xd3c000405f86e6) (w 0x1961a9800080c7 0x2033ca5d0001 0x2df4000406994d6 0x1b6598800080d7))) (q (q (w 0x203fc4c10001 0x315c00040858576 0x2461788000811f 0x204ac1070001) (w 0x9fc00040979e82 0x27e08880008133 0x2017c02f0001 0x2c5400040a39422)) (q (w 0x29e2a78000814b 0x2055c5930001 0xe4400040b18f7a 0x31e1768000817b) (w 0x2065c9630001 0x66400040d1893e 0x37631d800081a7 0x206fc3bf0001))))) (q (q (q (q (w 0x96400040e5823e 0x3b666c800081d7 0x2077cd790001 0xb2400040f78242) (w 0x41e00b815a820b 0x2084c1150001 0x28ec000410f8246 0x45679a80008223)) (q (w 0x200bc0170091 0xa440004007800e 0x9c156841e8003 0x10c0e6404981ee) (w 0x193c067411f8426 0x33e02783470996 0x9c3288b290701 0x13c04780af0056))) (q (q (w 0x198c173840e811f 0x132c282804f019e 0x18c5a980f0819f 0x1c3e8896081e3) (w 0x24c2003c8471152 0x145a090c9050d1e 0x392091c52b053e 0x2f9421c85630122)) (q (w 0x13c19c82a31bd6 0x16c024404f8246 0x2bc678800c8093 0x2140e880ed00d6) (w 0x24c2b1804900b2 0x13643bb81fa8093 0x108c01985530322 0x146403f841500c6)))) (q (q (q (w 0x16e6cb84750a5e 0x3c404e8cf1013d 0x6c091897700b6 0x24c0248005009e) (w 0x2dc203400585fe 0x1402c80ed00d6 0x8467a40058092 0x2562024c0b70043)) (q (w 0x13e02e80dd022e 0x2f3c37881390729 0x28cc00d812f01fe 0x302c44e405b8322) (w 0x1764538817115e 0x2ac0358cf10145 0xf402e406381da 0x2bc031403d9142))) (q (q (w 0x1402c80ed010a 0x1f441224005809e 0x3ac00c811301fe 0x25dc0c88a330036) (w 0x19408f803300bb 0x24c2b181350086 0x10e002802b0182 0x37c109808f019d)) (q (w 0x3c8c18c858080c7 0xaa40ba805d073e 0xdc060813509e2 0x3ac00d80df0056) (w 0x14018804300c6 0x263a015c0930ac6 0x184050811d05ca 0x6c075802b0052))))))))) (q (q (q (q (q (q (q (w 0x4d44bb80df00c6 0xc406080930ac6 0xa60128043000a 0xb943e8881d0079) (w 0x6c0c880f91466 0x5dc17b80c88057 0x741128099014a 0xe1403780e901a2)) (q (w 0xe140378057026a 0xa44bb8005026a 0x7604985630182 0xa1c18a80af073d) (w 0x404680450c8a 0x7fc1ee8475083e 0x1c00e883b107e 0x28cc2b180d10766))) (q (q (w 0x5e43e2819101f2 0x1409a8029070a 0x6060809312ee 0xd5c00c400781d6) (w 0x1c42681d51022 0xac422883b107e 0x24c01483850002 0x25dc00281350182)) (q (w 0x16408b8a9a8003 0x31c02f80dd009e 0x3dc02483a2800b 0x312003c03100ca) (w 0x44c47787df008a 0x23bc21c401d85f2 0x6443bb80bf0a56 0x3042b1812712ee)))) (q (q (q (w 0x24c00e80eb0766 0x7600280010316 0xcc02280af0745 0xc400380df003a) (w 0xcc2003c0050126 0x2bc02a401d80ca 0xa6029804b022a 0x45c05180a101ad)) (q (w 0x7406f802902ee 0x28cc07a811900e6 0x1c1c281910032 0x62c4bb83b301d6) (w 0x24c0008035024e 0x382000c005026a 0x1e22000c0010766 0xb04556876d0352))) (q (q (w 0x28dc039803901f6 0xfc05881250372 0x24c17f81090036 0x162002c0250002) (w 0xe4013806701ee 0x1e000810f0372 0x1db42a38df90599 0x2ec03487b1155a)) (q (w 0x10409a81090036 0x64407c8001008e 0x30404981091d26 0x141c28001000e) (w 0x60b0801f0126 0x38b4086825d029d 0x27dc579807701b2 0x26c40740058326))))) (q (q (q (q (w 0x1e457884d123a 0x66028804d05b1 0x761268715020d 0x352014c1ef0469) (w 0x872015c19313ee 0xc642387ef1c5a 0x8467980971e91 0xb401d40339002)) (q (w 0x20b2016c1b9036e 0x944406403783fa 0x239c48289231056 0xcd448e40399096) (w 0x9c0e985368077 0x239a01ec041007e 0x10648d892904fa 0x53c3fe895d1009))) (q (q (w 0x9f440d40439012 0x210c13e8846808b 0x28a023c7ef1076 0x12667980970042) (w 0x1cc4090858d0429 0x12e00f8001128e 0x1cc4147858d04dd 0x7c0008f37128e)) (q (w 0x73c01380ee809b 0xfc0db810100ce 0x39ac040804a807f 0x123a025c0011e6e) (w 0xec6dd8581051e 0x7c0008f951e46 0x4003892a8077 0x7417d4007803e)))) (q (q (q (w 0x1ee418b890b0032 0x40c1ad829d034e 0xa3c37e86ff041e 0x3c8c5e780f508b6) (w 0x16040fb8dbb1f2a 0x182c3028af3064e 0x25d400d80eb0002 0x38400f8fb50316)) (q (w 0x8c02a4019804a 0x2c3c2cf82a900be 0x3341b283150236 0x2e5c33183ef01a6) (w 0x14b42958b371986 0x2f3c37e8a07017e 0x9407080cb0042 0xbfc579801f0036))) (q (q (w 0x47da818b01d6 0x116c14780fc8047 0x1fdc45488ad114a 0x940708001113a) (w 0x7c7da818b0036 0x13c0118046809f 0x6401d82ff15e6 0x6c07580250002)) (q (w 0x6600f8fb50316 0x116c14780370e6d 0xc9c7ca8f23037e 0x3ac000860b0c0a) (w 0x7c7da818b12ea 0x32c00c808b01c2 0x3cc4024023804a 0x77c36182ea806f)))))) (q (q (q (q (q (w 0x20343fe858d0786 0x62c00d802501c2 0x40f7801f1f6a 0xec0df80448077) (w 0x62c00d800115e6 0x94045801f006a 0x3ed400c8023006e 0xe5c41d403b8196)) (q (w 0xd404580230076 0x32c01280010032 0x7c7da818b0036 0x874670401985fe) (w 0x22a4457804f051e 0x3ac000889d0fee 0x7c7da818b12ea 0x8e17f802501c2))) (q (q (w 0x213400a803115f5 0x62c4ba80eb1076 0x6401280e1003e 0x3ed417f8af30046) (w 0x38a413c40318002 0x31c296805f172e 0x2f3c30f81351326 0x28cc011803101ea)) (q (w 0xbfc57980190322 0x3840c5801b12ea 0x401280cb1f6a 0x12200cc021003e) (w 0x28f2011c0191d4e 0x116c37880f50d1e 0x484147804d092a 0x1cc400d80e11cd6)))) (q (q (q (w 0x1f400f83850c0a 0x62c075873f1e6e 0x9600080190046 0xd5c41e806d0145) (w 0x86a018c0190042 0xd413e803b8c0e 0x3cdc4a38e6b004a 0x6400083850c0a)) (q (w 0x8c0c5801b01d6 0x53a012c031003e 0x2bcc07a80170c16 0x16c03e8a8f0112) (w 0x400c81810036 0x8c0c58975004a 0x5e01880e1003e 0x182c710821d1075))) (q (q (w 0x2134070801f12ea 0x38b4423818b01d6 0x8c3f780010062 0x210c06d8014808b) (w 0x7c0008835008a 0x8c0c580eb0032 0x124200ac0250062 0x1364279800b012a)) (q (w 0xe471480e30c8a 0x27ec05185d5055e 0xd8402f8fab0e6e 0x187c09a80c7020a) (w 0x84305860515e6 0x28c40c88a3301d6 0x640c987b9031e 0xc407089750002))))) (q (q (q (q (w 0x5c01a80f5004a 0x8c0c5801b002a 0x2ac03d400b803e 0x187c09c8227026a) (w 0x2894579832f000a 0x9400080190302 0x3d401880e112ea 0x6c00a8017006a)) (q (w 0x2c00f80230316 0x20c2ea801c800b 0xa41db83210fe2 0xa141b082070172) (w 0x7241d283a1015a 0x37a40968315059e 0x1c428e803703de 0x2c00380051aa2))) (q (q (w 0x5400b803501ea 0x63c512873b1462 0x38401289750302 0x62c075801b0062) (w 0x1600f80010046 0x2cc6618b970ef1 0x14b459b80e700be 0x8405e80a7007e)) (q (w 0x1e0028067005e 0x25c019868f10f9 0x84054881d19e6 0x116c025400b800e) (w 0x1405a83850c0a 0x39ac79b801f0036 0x2c0c580eb000e 0x3ac00383850076)))) (q (q (q (w 0x1c1c285fd0316 0x25c0098b088017 0x4e003802119e6 0x1ff44008b81100d) (w 0x63c3d18809101e 0x7c30289750016 0x84313808d0ab6 0x2aa40858ce5016a)) (q (w 0x19c003802f01d6 0x56009818b000a 0x22a4450845b0715 0x6443b18007113a) (w 0x2d44ba800b0002 0x7c009818b0c0a 0x5ea00bc015000a 0x1440e1801d062e))) (q (q (w 0xef42cb84fd0b6a 0xfe416583930056 0x20458184eb05f6 0x6c075800708b6) (w 0x60451281910ec6 0x1f1c1ce81930f72 0x62c4ba800b031a 0x1400980b5003e)) (q (w 0x69200cc001051e 0x30c115864908ba 0x168c292863703fa 0x206c4708e890676) (w 0x239c46d88e910ba 0x60439d828f0032 0xe740c78a310f46 0x40c687c709b2))))))) (q (q (q (q (q (w 0x2e5c20c89750016 0x314154801f0c0a 0x84313808d0ab6 0x2aa40858ce5016a) (w 0x19c003802f01d6 0x54009818b000a 0x17940ca4019802e 0x238c22c85250a8e)) (q (w 0x24ac0078827123e 0xc00c88711202 0x3141548015002e 0x3e43b1801b0c0a) (w 0x189c0c0873b0322 0xe740338ce50042 0x40c687c709b2 0x2d400f89750016))) (q (q (w 0x2aa40858b970832 0x1c009818b01d6 0x2032001c005005e 0x634592801b0086) (w 0x62c4ba800b0002 0x1400980b5003e 0xbcc008400f8006 0xef40e185fb02f6)) (q (w 0x116c58182fb07f2 0x247446f81e703da 0x1d8c147856b0172 0xe740c987b90322) (w 0x3ac554810b09b2 0xcbc0c687c7005e 0x6c0078041000e 0x60451283930006)))) (q (q (q (w 0x7c0c589750016 0x40028013016a 0x1442c8835c8023 0x169c1c785bf05de) (w 0x4448b88b511c6 0x6443bb87630726 0x1f1c26c839d164a 0x42c5cb8419031a)) (q (w 0xcbc01780eb1552 0x2c0c08a25000e 0x6c007804112ea 0x2d4001801f0316) (w 0x4600080050026 0x237c42e80e90781 0x20403c80750376 0x6443bb801b00e6))) (q (q (w 0x6343e384d9073a 0x2aa40858b970832 0xc197802f01d6 0x2c0c08a25000e) (w 0x2d400f818b12ea 0x3c00080050026 0x22a468488a4800f 0x3c0038011113a)) (q (w 0x6443b1801b0006 0x7c0c589750016 0xe0028013016a 0x34004803d0059) (w 0x4001883d00da 0x62c00280670042 0x1f7c04340018026 0x9c0e781d300aa))))) (q (w 0x46a88b130222 0x140338013016a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h57 h76 h95 h96 h97 h111 h112 h114 h123 h125 h128
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u112 (R u96 (R u76 Z822 76) 96) 112)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have good : Claims4 f s2574514 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3908,(R u1 Z9 1),(R u1 Z9 1)⟩,Z965,Z1872,(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z310,Z4018,Z310,Z310⟩,(R u119 Z1174 119),Z2093,Z3111⟩,⟨⟨(R u76 Z543 76),Z4129,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1366,Z2294,Z3465⟩,⟨Z671,Z1536,(R u119 Z2621 119),Z3739⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3953,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1010 82),(R u34 Z1924 34),(R Z2881 u55 55)⟩,⟨⟨Z346,Z4040,Z346,Z346⟩,(R u96 Z1225 96),(R u34 Z2134 34),Z3200⟩,⟨⟨(R u76 Z595 76),(R Z4159 u57 57),(R u76 Z595 76),(R u76 Z595 76)⟩,(R u96 (R u76 Z1426 76) 96),Z2336,Z3538⟩,⟨Z726,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2690,Z3801⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3973,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1069,(R Z1983 u55 55),(R Z2963 u125 125)⟩,⟨⟨Z406,(R Z4062 u57 57),Z406,Z406⟩,Z1277,Z2193,(R u63 Z3240 63)⟩,⟨Z627,Z1465,(R u112 Z2371 112),Z3589⟩,⟨(R (R (R Z800 u12 12) u32 32) u48 48),Z1754,(R Z2726 u55 55),Z3849⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3995,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1119 82),(R u112 Z2039 112),(R Z3016 u114 114)⟩,⟨⟨(R u76 Z486 76),Z4109,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u82 Z1328 82),Z2252,Z3335⟩,⟨Z652,Z1500,Z2525,Z3684⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),Z2769,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3914,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z971 18),Z1887,(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z317,Z4024,Z317,Z317⟩,Z1186,Z2103,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u76 Z547 76),Z4141,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1381,Z2300,Z3473⟩,⟨Z687,(R u96 Z1541 96),(R Z2644 u123 123),Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3958 u57 57),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1025,(R u98 Z1938 98),(R u119 Z2891 119)⟩,⟨⟨Z353,Z4046,Z353,Z353⟩,Z1235,(R u98 Z2152 98),Z3222⟩,⟨⟨(R u76 Z611 76),Z4163,(R u76 Z611 76),(R u76 Z611 76)⟩,(R u96 (R u76 Z1432 76) 96),(R Z2351 u48 48),Z3543⟩,⟨Z746,(R u34 (R u1 Z1666 1) 34),(R Z2696 u114 114),Z3809⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3978 u57 57),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1076,(R u119 Z1990 119),Z2978⟩,⟨⟨(R u1 Z424 1),Z4081,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1285,Z2200,(R u63 (R Z3247 u55 55) 63)⟩,⟨Z632,Z1470,(R u63 Z2398 63),Z3596⟩,⟨(R u18 (R u1 Z838 1) 18),Z1766,Z2733,Z3861⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4005,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1141,(R u112 Z2051 112),(R u63 Z3025 63)⟩,⟨⟨Z512,Z4113,Z512,Z512⟩,Z1341,(R u112 (R u76 Z2256 76) 112),Z3349⟩,⟨Z657,Z1509,(R u34 (R u18 Z2551 18) 34),Z3691⟩,⟨Z924,(R u98 Z1829 98),Z2781,Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3940,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z983 18),Z1898,(R u119 Z2855 119)⟩,⟨⟨Z328,Z4030,Z328,Z328⟩,Z1198,(R Z2112 u97 97),(R u63 Z3128 63)⟩,⟨⟨Z554,Z4149,Z554,Z554⟩,(R (R Z1392 u95 95) u123 123),Z2311,Z3491⟩,⟨Z715,(R u63 Z1568 63),Z2655,Z3773⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3962,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1038,(R u98 Z1948 98),(R Z2911 u128 128)⟩,⟨⟨Z385,Z4051,Z385,Z385⟩,(R Z1260 u57 57),(R u98 Z2160 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4167,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,(R u96 Z1438 96),(R u112 Z2359 112),Z3572⟩,⟨Z750,(R u34 (R Z1729 u2 2) 34),Z2707,Z3823⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3982,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1089 18),Z2011,Z2994⟩,⟨⟨(R u65 Z440 65),Z4095,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1293 18),(R (R Z2219 u111 111) u123 123),Z3317⟩,⟨Z638,Z1479,(R u112 Z2472 112),Z3635⟩,⟨(R u82 (R u65 Z864 65) 82),Z1789,(R Z2751 u125 125),Z3866⟩⟩,⟨⟨⟨Z293,Z4009,Z293,Z293⟩,(R Z1155 u55 55),(R u112 Z2057 112),Z3071⟩,⟨⟨Z529,Z4119,Z529,Z529⟩,Z1347,(R u112 Z2261 112),Z3375⟩,⟨Z663,(R u96 Z1527 96),Z2594,Z3716⟩,⟨Z937,(R u98 Z1839 98),Z2794,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3945,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1000 82),Z1905,Z2875⟩,⟨⟨Z340,Z4034,Z340,Z340⟩,(R u96 Z1216 96),(R u34 Z2119 34),Z3177⟩,⟨⟨Z558,(R Z4155 u57 57),Z558,Z558⟩,Z1403,(R (R Z2326 u111 111) u125 125),Z3500⟩,⟨(R Z720 u80 80),(R u63 Z1573 63),Z2671,Z3789⟩⟩,⟨⟨⟨Z139,Z3967,Z139,Z139⟩,Z1057,Z1962,Z2958⟩,⟨⟨(R Z401 u80 80),Z4057,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1267,Z2179,(R u63 Z3235 63)⟩,⟨Z622,Z1452,(R u112 Z2367 112),Z3578⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2719,Z3829⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3986,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1109 82),Z2018,Z3003⟩,⟨⟨(R u65 Z449 65),Z4103,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1319 82),Z2223,Z3327⟩,⟨Z647,(R (R Z1495 u95 95) u125 125),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3666⟩,⟨(R u82 Z902 82),(R Z1795 u97 97),Z2761,Z3875⟩⟩,⟨⟨⟨Z306,Z4014,Z306,Z306⟩,Z1161,Z2077,Z3092⟩,⟨⟨(R Z533 u12 12),Z4123,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1357,(R u112 (R u76 Z2268 76) 112),Z3456⟩,⟨Z667,Z1532,(R Z2615 u55 55),Z3724⟩,⟨Z960,Z1855,(R Z2804 u114 114),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3910,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z966,Z1875,(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z314,Z4020,Z314,Z314⟩,(R Z1176 u95 95),Z2096,Z3113⟩,⟨⟨(R u76 Z544 76),(R Z4130 u57 57),(R u76 Z544 76),(R u76 Z544 76)⟩,Z1367,Z2295,Z3467⟩,⟨Z674,(R u96 Z1538 96),Z2623,Z3741⟩⟩,⟨⟨⟨Z113,Z3955,Z113,Z113⟩,(R u82 Z1011 82),(R u98 Z1932 98),(R Z2883 u55 55)⟩,⟨⟨Z349,Z4042,Z349,Z349⟩,(R u96 Z1226 96),(R u98 Z2145 98),Z3201⟩,⟨⟨(R u76 Z599 76),Z4160,(R u76 Z599 76),(R u76 Z599 76)⟩,(R u96 Z1427 96),Z2337,Z3539⟩,⟨Z735,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2691,Z3803⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3975,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1070,(R Z1984 u55 55),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z417 1),Z4063,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1280,Z2195,(R u63 Z3242 63)⟩,⟨Z628,Z1466,Z2380,Z3591⟩,⟨(R (R (R Z802 u12 12) u32 32) u48 48),Z1763,(R u119 Z2727 119),Z3854⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3996,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1120 82),(R u112 Z2042 112),(R Z3017 u114 114)⟩,⟨⟨(R u76 Z497 76),Z4110,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u82 Z1329 82),(R u76 Z2253 76),Z3337⟩,⟨Z653,Z1506,(R (R Z2537 u97 97) u114 114),Z3686⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1826 98),Z2776,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3915 u57 57),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z972 18),Z1888,(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z318,Z4026,Z318,Z318⟩,Z1188,Z2106,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u76 Z548 76),Z4143,(R u76 Z548 76),(R u76 Z548 76)⟩,(R Z1388 u95 95),Z2302,Z3475⟩,⟨Z695,(R u96 Z1542 96),Z2647,Z3765⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3959,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1027,(R u98 Z1942 98),(R u119 Z2892 119)⟩,⟨⟨Z372,(R Z4047 u57 57),Z372,Z372⟩,Z1236,(R u98 Z2154 98),Z3223⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4164,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,(R u96 Z1433 96),(R u112 Z2356 112),Z3553⟩,⟨Z747,(R u34 (R u1 Z1668 1) 34),(R Z2697 u114 114),Z3810⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3979,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1077 18),(R u119 Z1994 119),(R Z2989 u57 57)⟩,⟨⟨(R u1 Z426 1),Z4083,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1286,Z2205,(R u63 Z3265 63)⟩,⟨Z633,Z1471,(R u63 Z2399 63),Z3613⟩,⟨(R u18 (R u1 Z840 1) 18),Z1777,(R u119 Z2738 119),Z3862⟩⟩,⟨⟨⟨Z281,Z4006,Z281,Z281⟩,(R Z1151 u55 55),(R u112 Z2052 112),(R u63 Z3035 63)⟩,⟨⟨Z524,Z4114,Z524,Z524⟩,Z1343,Z2257,Z3351⟩,⟨Z658,Z1510,(R u34 (R u18 Z2557 18) 34),Z3697⟩,⟨Z926,(R u98 Z1836 98),Z2787,Z3886⟩⟩⟩,⟨⟨⟨⟨Z88,Z3942,Z88,Z88⟩,(R u18 Z985 18),(R Z1900 u97 97),Z2859⟩,⟨⟨Z331,(R Z4031 u57 57),Z331,Z331⟩,Z1201,(R Z2114 u97 97),(R u63 Z3138 63)⟩,⟨⟨Z555,Z4151,Z555,Z555⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3493⟩,⟨Z716,(R u63 Z1569 63),Z2656,Z3774⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3963,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1043,(R u98 Z1949 98),Z2946⟩,⟨⟨Z386,Z4053,Z386,Z386⟩,Z1262,(R u98 Z2161 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R (R u76 Z617 76) u80 80),(R u96 (R u76 Z1439 76) 96),Z2361,Z3574⟩,⟨Z761,(R u98 Z1735 98),Z2709,Z3826⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3983,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1094 18),Z2014,Z2995⟩,⟨⟨(R u65 Z443 65),(R Z4097 u57 57),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1297 18),(R Z2220 u123 123),Z3318⟩,⟨Z643,Z1481,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3637⟩,⟨(R u82 (R u65 Z866 65) 82),Z1790,Z2753,Z3868⟩⟩,⟨⟨⟨Z300,Z4010,Z300,Z300⟩,Z1156,Z2060,Z3073⟩,⟨⟨Z530,Z4120,Z530,Z530⟩,Z1349,(R u112 (R u76 Z2262 76) 112),Z3397⟩,⟨Z664,(R u96 Z1528 96),Z2596,Z3719⟩,⟨Z941,(R u98 Z1840 98),Z2799,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3949,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1007 82),(R u34 Z1910 34),Z2876⟩,⟨⟨Z341,Z4036,Z341,Z341⟩,(R u96 Z1217 96),(R u34 Z2122 34),Z3197⟩,⟨⟨Z564,Z4156,Z564,Z564⟩,(R (R Z1420 u12 12) u32 32),(R (R Z2328 u111 111) u125 125),Z3517⟩,⟨(R Z721 u80 80),(R u96 Z1643 96),Z2678,Z3791⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z3969,(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,Z1058,Z1971,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z403 u80 80),Z4059,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1268,Z2184,(R u63 Z3236 63)⟩,⟨Z624,Z1453,(R u112 Z2368 112),Z3579⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1746,(R Z2721 u55 55),Z3830⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3991,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1113 82),Z2021,Z3004⟩,⟨⟨(R u65 Z450 65),Z4104,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1322 82),Z2226,Z3328⟩,⟨Z648,(R (R Z1496 u95 95) u125 125),Z2488,Z3680⟩,⟨(R u82 Z903 82),(R Z1796 u97 97),Z2762,Z3877⟩⟩,⟨⟨⟨Z307,Z4015,Z307,Z307⟩,(R u119 Z1162 119),(R Z2088 u57 57),Z3093⟩,⟨⟨(R u76 Z539 76),Z4125,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1361,Z2276,Z3462⟩,⟨Z668,Z1533,(R Z2616 u55 55),Z3733⟩,⟨Z961,Z1866,(R Z2805 u114 114),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3912,(R u65 Z24 65),(R u65 Z24 65)⟩,Z967,Z1880,(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨Z315,Z4022,Z315,Z315⟩,Z1182,Z2100,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u76 Z545 76),Z4131,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1370,Z2297,Z3469⟩,⟨Z675,(R u96 Z1539 96),(R u119 Z2632 119),Z3745⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3956,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1021,(R u98 Z1936 98),(R Z2884 u55 55)⟩,⟨⟨Z350,Z4044,Z350,Z350⟩,(R u96 Z1228 96),(R u98 Z2148 98),Z3220⟩,⟨⟨(R u76 Z601 76),Z4161,(R u76 Z601 76),(R u76 Z601 76)⟩,(R u76 Z1428 76),Z2339,Z3540⟩,⟨Z739,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2692,Z3806⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3976,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1072,Z1985,Z2965⟩,⟨⟨(R u1 Z420 1),Z4064,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1282,Z2196,(R u63 Z3243 63)⟩,⟨Z630,Z1467,(R u63 Z2394 63),Z3594⟩,⟨(R u18 (R u1 Z833 1) 18),Z1764,(R u119 Z2729 119),Z3858⟩⟩,⟨⟨⟨Z244,Z3997,Z244,Z244⟩,Z1129,(R u112 Z2045 112),(R u63 Z3023 63)⟩,⟨⟨(R u76 Z498 76),(R Z4111 u57 57),(R u76 Z498 76),(R u76 Z498 76)⟩,(R u82 Z1331 82),(R u112 Z2254 112),Z3339⟩,⟨Z654,Z1507,(R (R Z2538 u97 97) u114 114),Z3688⟩,⟨Z917,(R u98 Z1827 98),Z2778,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3916,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z974 18),Z1892,(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z319,Z4028,Z319,Z319⟩,Z1189,Z2109,(R u63 Z3126 63)⟩,⟨⟨Z550,Z4145,Z550,Z550⟩,(R (R Z1389 u95 95) u123 123),Z2307,Z3488⟩,⟨Z703,Z1551,Z2652,Z3767⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3960,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1032,(R u98 Z1943 98),(R u119 Z2895 119)⟩,⟨⟨Z377,Z4048,Z377,Z377⟩,Z1247,(R u98 Z2157 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4165 u57 57),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,(R u76 Z1436 76),(R u112 Z2357 112),Z3559⟩,⟨Z748,(R u34 (R u1 Z1669 1) 34),(R Z2699 u114 114),Z3816⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3980,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1083 18),(R u119 Z2000 119),(R Z2990 u57 57)⟩,⟨⟨(R u65 Z434 65),Z4091,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,(R (R Z2217 u111 111) u123 123),(R u63 Z3266 63)⟩,⟨Z634,Z1473,(R u63 Z2401 63),Z3620⟩,⟨(R u82 (R u65 Z859 65) 82),Z1780,(R u119 Z2739 119),Z3863⟩⟩,⟨⟨⟨Z282,Z4007,Z282,Z282⟩,(R Z1153 u55 55),(R u112 Z2054 112),(R u63 Z3036 63)⟩,⟨⟨Z525,Z4116,Z525,Z525⟩,Z1344,(R u76 Z2258 76),Z3353⟩,⟨Z659,Z1519,(R u34 (R u18 Z2560 18) 34),Z3704⟩,⟨Z934,(R u98 Z1837 98),Z2788,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3943,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z997 82),(R Z1901 u97 97),Z2871⟩,⟨⟨Z334,Z4032,Z334,Z334⟩,(R u96 Z1210 96),(R Z2115 u97 97),(R u63 Z3139 63)⟩,⟨⟨Z556,Z4153,Z556,Z556⟩,Z1394,(R Z2324 u111 111),Z3495⟩,⟨(R Z718 u80 80),(R u63 Z1571 63),Z2664,Z3784⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3964,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1048,Z1955,Z2947⟩,⟨⟨Z398,Z4054,Z398,Z398⟩,Z1264,Z2170,(R u63 Z3232 63)⟩,⟨Z618,(R u76 Z1440 76),Z2363,Z3575⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z1736 98),Z2710,Z3827⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3984,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1103 82),Z2015,Z2997⟩,⟨⟨(R u65 Z446 65),Z4099,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1299 18),(R (R Z2221 u111 111) u123 123),Z3325⟩,⟨Z645,Z1490,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3639⟩,⟨(R u18 (R Z900 u2 2) 18),Z1792,Z2755,Z3873⟩⟩,⟨⟨⟨Z303,(R Z4011 u57 57),Z303,Z303⟩,Z1158,Z2064,Z3085⟩,⟨⟨Z531,(R Z4121 u57 57),Z531,Z531⟩,Z1355,(R u112 Z2266 112),Z3424⟩,⟨Z665,(R u96 Z1529 96),Z2598,Z3721⟩,⟨Z951,Z1852,(R Z2800 u114 114),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3950,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1008 82),(R u34 Z1911 34),Z2878⟩,⟨⟨Z343,Z4038,Z343,Z343⟩,(R u96 Z1222 96),(R u34 Z2125 34),Z3198⟩,⟨⟨(R u76 Z593 76),Z4157,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u96 Z1421 96),Z2329,Z3524⟩,⟨(R Z723 u80 80),(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2681,Z3792⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3970,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1063,(R Z1979 u55 55),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z404 u80 80),Z4060,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1273,Z2185,(R u63 Z3237 63)⟩,⟨Z625,Z1455,(R u112 Z2369 112),Z3586⟩,⟨(R (R Z776 u95 95) u111 111),Z1751,(R Z2722 u55 55),Z3832⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3993,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1114 82),Z2030,(R Z3013 u114 114)⟩,⟨⟨(R u65 Z452 65),Z4106,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1323 82),Z2231,Z3331⟩,⟨Z650,(R (R Z1497 u95 95) u125 125),(R Z2512 u57 57),Z3682⟩,⟨(R u82 Z906 82),Z1799,Z2767,Z3879⟩⟩,⟨⟨⟨Z308,Z4016,Z308,Z308⟩,(R u119 Z1165 119),(R Z2089 u57 57),Z3094⟩,⟨⟨(R u76 Z541 76),Z4127,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1363,Z2283,Z3463⟩,⟨Z669,Z1534,(R Z2619 u55 55),Z3735⟩,⟨Z963,Z1867,(R u127 (R u119 Z2834 119) 127),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3913,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,Z1886,(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z316,Z4023,Z316,Z316⟩,Z1185,Z2102,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u76 Z546 76),Z4132,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1375,Z2299,Z3471⟩,⟨Z680,(R u96 Z1540 96),(R u119 Z2633 119),Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3957,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1023,(R u98 Z1937 98),(R u119 Z2888 119)⟩,⟨⟨Z351,Z4045,Z351,Z351⟩,Z1231,(R u98 Z2151 98),Z3221⟩,⟨⟨(R u76 Z607 76),(R Z4162 u57 57),(R u76 Z607 76),(R u76 Z607 76)⟩,(R u76 Z1430 76),Z2348,Z3542⟩,⟨Z742,(R u34 (R u1 Z1663 1) 34),Z2693,Z3808⟩⟩,⟨⟨⟨Z194,Z3977,Z194,Z194⟩,Z1074,(R u119 Z1987 119),Z2977⟩,⟨⟨(R u1 Z423 1),Z4079,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1283,Z2198,(R u63 Z3246 63)⟩,⟨Z631,Z1469,(R u63 Z2396 63),Z3595⟩,⟨(R u18 (R u1 Z836 1) 18),Z1765,(R u119 Z2730 119),Z3860⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3998,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1130,(R u112 Z2046 112),(R u63 Z3024 63)⟩,⟨⟨(R Z510 u66 66),Z4112,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1332 82),(R u112 Z2255 112),Z3341⟩,⟨Z656,Z1508,(R (R Z2539 u97 97) u114 114),Z3689⟩,⟨Z922,(R u98 Z1828 98),Z2779,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3917,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z981 18),Z1893,(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z320,Z4029,Z320,Z320⟩,Z1192,(R Z2111 u97 97),(R u63 Z3127 63)⟩,⟨⟨Z551,(R Z4147 u57 57),Z551,Z551⟩,(R (R Z1390 u95 95) u123 123),Z2309,Z3489⟩,⟨Z704,(R u63 Z1566 63),Z2654,Z3771⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3961,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1037,(R u98 Z1944 98),Z2901⟩,⟨⟨Z378,Z4049,Z378,Z378⟩,(R Z1259 u57 57),(R u98 Z2158 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4166 u57 57),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,(R u96 (R u76 Z1437 76) 96),(R u112 Z2358 112),Z3560⟩,⟨Z749,(R u34 Z1720 34),Z2700,Z3817⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3981,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1087 18),(R Z2006 u111 111),Z2992⟩,⟨⟨(R u65 Z437 65),Z4093,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1290 18),(R Z2218 u111 111),(R u63 Z3269 63)⟩,⟨Z637,Z1478,(R u63 Z2402 63),Z3632⟩,⟨(R u82 (R u65 Z862 65) 82),Z1781,Z2745,Z3864⟩⟩,⟨⟨⟨Z288,Z4008,Z288,Z288⟩,(R Z1154 u55 55),(R u112 Z2055 112),(R u63 Z3037 63)⟩,⟨⟨Z528,Z4118,Z528,Z528⟩,Z1346,(R u76 Z2259 76),Z3372⟩,⟨Z660,Z1520,(R u34 (R u18 Z2561 18) 34),Z3706⟩,⟨Z935,(R u98 Z1838 98),Z2793,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3944,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z998 82),(R Z1903 u97 97),Z2872⟩,⟨⟨Z335,Z4033,Z335,Z335⟩,(R u96 Z1213 96),Z2117,(R u63 Z3140 63)⟩,⟨⟨Z557,Z4154,Z557,Z557⟩,Z1398,(R (R Z2325 u111 111) u125 125),Z3496⟩,⟨(R Z719 u80 80),(R u63 Z1572 63),Z2665,Z3787⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3965,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1051,Z1958,Z2948⟩,⟨⟨(R Z400 u80 80),Z4055,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1265,Z2174,(R u63 Z3233 63)⟩,⟨Z621,Z1447,Z2365,Z3577⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1739 98),Z2718,Z3828⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3985,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1107 82),Z2017,Z2998⟩,⟨⟨(R u65 Z447 65),Z4101,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1316 82),(R (R Z2222 u111 111) u123 123),Z3326⟩,⟨Z646,(R Z1494 u95 95),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3641⟩,⟨(R u82 Z901 82),(R Z1794 u97 97),Z2757,Z3874⟩⟩,⟨⟨⟨Z304,(R Z4012 u57 57),Z304,Z304⟩,(R u119 Z1159 119),Z2065,Z3086⟩,⟨⟨Z532,Z4122,Z532,Z532⟩,Z1356,(R u112 (R u76 Z2267 76) 112),Z3449⟩,⟨Z666,(R u96 Z1530 96),Z2614,Z3722⟩,⟨Z952,Z1854,(R Z2802 u114 114),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3951,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1009 82),(R u34 Z1922 34),(R Z2880 u55 55)⟩,⟨⟨Z344,Z4039,Z344,Z344⟩,(R u96 Z1223 96),(R u34 Z2131 34),Z3199⟩,⟨⟨(R u76 Z594 76),Z4158,(R u76 Z594 76),(R u76 Z594 76)⟩,(R u96 Z1425 96),Z2335,Z3536⟩,⟨Z724,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2682,Z3793⟩⟩,⟨⟨⟨Z173,Z3971,Z173,Z173⟩,Z1064,(R Z1982 u55 55),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z405 u80 80),Z4061,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1274,Z2191,(R u63 Z3239 63)⟩,⟨Z626,Z1464,(R u112 Z2370 112),Z3587⟩,⟨Z779,Z1752,(R Z2724 u55 55),Z3847⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3994,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1115 82),(R Z2037 u48 48),(R Z3015 u114 114)⟩,⟨⟨Z455,Z4108,Z455,Z455⟩,(R u82 Z1325 82),(R u112 Z2250 112),Z3333⟩,⟨Z651,(R (R Z1499 u95 95) u125 125),(R Z2513 u57 57),Z3683⟩,⟨(R u82 Z907 82),(R u34 Z1800 34),Z2768,Z3880⟩⟩,⟨⟨⟨Z309,Z4017,Z309,Z309⟩,(R u119 Z1168 119),Z2091,Z3096⟩,⟨⟨(R u76 Z542 76),Z4128,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1364,Z2285,Z3464⟩,⟨Z670,Z1535,(R Z2620 u55 55),Z3738⟩,⟨Z964,Z1868,(R u127 (R u119 Z2837 119) 127),Z3907⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
