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
private def s2574514 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 126454441230366) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1384489) (lf 7315496973) (lf 16309182643)) (node (node (lf 43433863553039) (lf 138550948364346) (lf 43433863553039) (lf 43433863553039)) (lf 96218677297294) (lf 14832804051) (lf 1007679)) (node (lf 30238650327059) (lf 101717107957911) (lf 139103053766861) (lf 3359035)) (node (lf 8043618171440365453450) (lf 12617973936) (lf 109412288176133265261609034) (lf 3309941))) (node (node (node (lf 79187223900077411688054791) (lf 14362632278) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 58827831877675) (lf 100949364644899552838074382) (lf 1135041812513849524)) (node (node (lf 113810124955787) (lf 16242032718) (lf 113810124955787) (lf 113810124955787)) (lf 132503030849681) (lf 12617996333166656798742) (lf 3482023)) (node (lf 100615985488007) (lf 1531963) (lf 1802448) (lf 3342667)) (node (lf 1302559) (lf 56630151028807) (lf 62129722712141) (lf 3408255))) (node (node (node (lf 13490266249) (lf 11677491246) (lf 13490266249) (lf 13490266249)) (lf 8633859947400709554314) (lf 132505178595533) (lf 13872528070710125199448)) (node (node (lf 114908697059465) (lf 136354072559706) (lf 114908697059465) (lf 114908697059465)) (lf 133602810945683) (lf 16711885001) (lf 3440927)) (node (lf 1269787) (lf 103366643826842) (lf 13208364209916567371814) (lf 3539287)) (node (lf 158331889238044) (lf 14027399367) (lf 1135037413930401964) (lf 9664503824))) (node (node (node (lf 13624500363) (lf 12214640694) (lf 13624500363) (lf 13624500363)) (lf 12684992653) (lf 12470386349580669698066) (lf 114852675792889672658419772)) (node (node (lf 12013707411) (lf 16242311280) (lf 12013707411) (lf 12013707411)) (lf 16443154611) (lf 990912328639266970) (lf 3359023)) (node (lf 120407194837147) (lf 139100906021021) (lf 66528037642313) (lf 3457383)) (node (lf 98967590600866) (lf 129206509478091) (lf 111225898279995991998988336) (lf 126454307012636)))) (node (node (node (node (lf 1204363) (lf 136350046027806) (lf 1204363) (lf 1204363)) (lf 7046897705) (lf 13758980237) (lf 68727597867093)) (node (node (lf 25840603750407) (lf 15435874371) (lf 25840603750407) (lf 25840603750407)) (lf 26941189333009) (lf 14564368533) (lf 14093889000143992897598)) (node (lf 47830836371463) (lf 66524279136309) (lf 14832738461) (lf 3506491)) (node (lf 51129237069837) (lf 1507504) (lf 130307900334283) (lf 3424633))) (node (node (node (lf 13355786375) (lf 15436374118) (lf 13355786375) (lf 13355786375)) (lf 90068884532266470469812234) (lf 114363102478534) (lf 2040023)) (node (node (lf 113811198697607) (lf 14362124374) (lf 113811198697607) (lf 113811198697607)) (lf 16174686377) (lf 1777753) (lf 3522823)) (node (lf 10134659209) (lf 67623924949019) (lf 13060772240729089523746) (lf 3457359)) (node (lf 52228882882575) (lf 56630687883271) (lf 68727060930605) (lf 3539327))) (node (node (node (lf 1812062219) (lf 11677769774) (lf 1812062219) (lf 1812062219)) (lf 4094009387) (lf 16174948559) (lf 16712016089)) (node (node (lf 936828446616682632) (lf 16107044965) (lf 936828446616682632) (lf 936828446616682632)) (lf 8929061901273753084066) (lf 51133398278219) (lf 3178785)) (node (lf 50029859676187) (lf 68723570860085) (lf 15638257863) (lf 3473755)) (node (lf 417827) (lf 14564335817) (lf 7584211023) (lf 16241524752))) (node (node (node (lf 9887797121270329483274) (lf 16241836086) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 26941189316623) (lf 133604958691475) (lf 139104664395965)) (node (node (lf 12013756563) (lf 16913416316) (lf 12013756563) (lf 12013756563)) (lf 12685058197) (lf 1810525) (lf 3506479)) (node (lf 120407060603019) (lf 16980091053) (lf 132506789404841) (lf 3457387)) (node (lf 56628540153895) (lf 129207314800843) (lf 132506990739664) (lf 136349911810076)))) (node (node (node (node (lf 1105927) (lf 12214255651) (lf 1105927) (lf 1105927)) (lf 12416589993) (lf 15906611405) (lf 139104664576213)) (node (node (lf 87420906365067) (lf 16643981379) (lf 87420906365067) (lf 87420906365067)) (lf 62125695639569) (lf 1761367) (lf 3162371)) (node (lf 10671546515) (lf 12416639145) (lf 6376087631) (lf 3178821)) (node (lf 103914386186389) (lf 811075) (lf 129758144512202) (lf 3539321))) (node (node (node (lf 11208417415) (lf 16107462768) (lf 11208417415) (lf 11208417415)) (lf 129205167038635) (lf 113813011087502) (lf 1990839)) (node (node (lf 7600842263877932630150) (lf 16242098262) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 32439284441139) (lf 136903762043093) (lf 3244301)) (node (lf 14564139159) (lf 94905178124558541550600218) (lf 133056612294818) (lf 3244369)) (node (lf 86441664369572064459407374) (lf 127007486173319) (lf 132507057873101) (lf 10939924496))) (node (node (node (lf 5033517067) (lf 16241770542) (lf 5033517067) (lf 5033517067)) (lf 7315267629) (lf 14027432081) (lf 8389615707)) (node (node (lf 1204243) (lf 131956831289446) (lf 1204243) (lf 1204243)) (lf 4094074931) (lf 104576584825608357357961242) (lf 3178789)) (node (lf 32437673615379) (lf 68723570745373) (lf 15504007335) (lf 3318163)) (node (lf 1466531) (lf 14564270217) (lf 7449960495) (lf 10469269532))) (node (node (node (lf 918828891648401546) (lf 113262180548666) (lf 918828891648401546) (lf 918828891648401546)) (lf 91277957943850287122137102) (lf 1089988771796639890) (lf 139104597278908)) (node (lf 1243039680132456466) (lf 34638441930775) (lf 68725718605853) (lf 3309875)) (node (lf 102815008776331) (lf 9298010295745849426076) (lf 1080992019110232232) (lf 3342701)) (node (lf 96218610196615) (lf 981897982156300426) (lf 1085497268139327664) (lf 95668115193886)))) (node (node (node (node (lf 4764852231) (lf 1335363) (lf 4764852231) (lf 4764852231)) (lf 15637881001) (lf 43435743043599) (lf 139104933028021)) (node (node (lf 96217938927759) (lf 13825253454) (lf 96217938927759) (lf 96217938927759)) (lf 11879702697) (lf 47834326425623) (lf 3326211)) (node (lf 14429708439) (lf 16711622837) (lf 6375989279) (lf 3342661)) (node (lf 846763051944411276) (lf 1745101) (lf 1062978719843958954) (lf 3416479))) (node (node (node (lf 1122313) (lf 16912449571) (lf 1122313) (lf 1122313)) (lf 129204361715851) (lf 44535523123217) (lf 1117025763931635894)) (node (node (lf 44533509398537) (lf 126458467762266) (lf 44533509398537) (lf 44533509398537)) (lf 102816619602099) (lf 136903762043081) (lf 3277079)) (node (lf 118757323341960) (lf 103916399583387) (lf 958565) (lf 3408215)) (node (lf 10671571086) (lf 1646665) (lf 139104396091597) (lf 9664225296))) (node (node (node (lf 11476787339) (lf 12214362166) (lf 11476787339) (lf 11476787339)) (lf 15906218155) (lf 8855378520966094717072) (lf 8255135803)) (node (node (lf 5570256915) (lf 131957099724906) (lf 5570256915) (lf 5570256915)) (lf 7852171285) (lf 121510733439131) (lf 3162411)) (node (lf 50031738707979) (lf 16980091067) (lf 1908841) (lf 3342691)) (node (lf 1482915) (lf 58829979639883) (lf 1974385) (lf 102265050841116))) (node (node (node (lf 25839664226311) (lf 128655343566906) (lf 25839664226311) (lf 25839664226311)) (lf 792729753094504590) (lf 7852433491) (lf 1056863)) (node (lf 12147990677) (lf 11437260579666835947558) (lf 16980353243) (lf 3473719)) (node (lf 120409073868939) (lf 4228309039) (lf 61030211084331) (lf 3441009)) (node (lf 6715398561535624495238) (lf 6241755211) (lf 134706483716307) (lf 113260301500446))))) (node (node (node (node (node (lf 1138823) (lf 128653464518686) (lf 1138823) (lf 1138823)) (lf 3825541159) (lf 14027432139) (lf 133605898215603)) (node (node (lf 25840603750411) (lf 13825065027) (lf 25840603750411) (lf 25840603750411)) (lf 1450033) (lf 16443416787) (lf 909407)) (node (lf 47830836371475) (lf 12282290327) (lf 16980353237) (lf 3391803)) (node (lf 8043618172539877081226) (lf 12617973936) (lf 109412288176133265261609002) (lf 3342709))) (node (node (node (lf 9597689991) (lf 14630469667) (lf 9597689991) (lf 9597689991)) (lf 32438747488267) (lf 114912858300559) (lf 1135043461982617780)) (node (node (lf 113811198697611) (lf 136353267253326) (lf 113811198697611) (lf 113811198697611)) (lf 11879686289) (lf 12617996332616565440534) (lf 3514795)) (node (lf 118208171532423) (lf 33539064487979) (lf 1769680) (lf 3359055)) (node (lf 18144022454287) (lf 56630687899719) (lf 68726792478797) (lf 3441023))) (node (node (node (lf 900812294115631238) (lf 113261375242286) (lf 900812294115631238) (lf 900812294115631238)) (lf 8633913990596238000266) (lf 114912858316945) (lf 13872528070710125199416)) (node (node (lf 114908697043081) (lf 138553095848026) (lf 114908697043081) (lf 114908697043081)) (lf 133603213631667) (lf 1777865) (lf 3473695)) (node (lf 17044376608787) (lf 103366643761306) (lf 13208364209916567142438) (lf 3359067)) (node (lf 158331889238032) (lf 14564270279) (lf 1135039063399170220) (lf 126453501706256))) (node (node (node (lf 7453250302387237781643) (lf 126456051843126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906349229) (lf 12470404363979179180050) (lf 114852675792889672658288700)) (node (node (lf 10403111059) (lf 136355548954736) (lf 10403111059) (lf 10403111059)) (lf 12685090997) (lf 120960977617050) (lf 3408175)) (node (lf 102814874558611) (lf 12685058205) (lf 66528037642281) (lf 3506535)) (node (lf 1368103) (lf 113813212455051) (lf 111225898279995991730552880) (lf 128653330300956)))) (node (node (node (node (lf 1335435) (lf 138549069316126) (lf 1335435) (lf 1335435)) (lf 11879653543) (lf 14832771277) (lf 68727597867061)) (node (node (lf 43432789794823) (lf 15704342595) (lf 43432789794823) (lf 43432789794823)) (lf 62125695688745) (lf 16443482325) (lf 8658067577)) (node (lf 47832447049751) (lf 66524279136297) (lf 16980353181) (lf 3522875)) (node (lf 51131384602653) (lf 581699) (lf 130307900334251) (lf 3449251))) (node (node (node (lf 10134610055) (lf 15704342563) (lf 10134610055) (lf 10134610055)) (lf 102816082665643) (lf 936862535504150670) (lf 2039991)) (node (node (lf 113811198828687) (lf 126458199326806) (lf 113811198828687) (lf 113811198828687)) (lf 16174686353) (lf 66526426882133) (lf 3178761)) (node (lf 12416376981) (lf 67623924883483) (lf 133606435250403) (lf 3490127)) (node (lf 86441664369572614550798358) (lf 127007486189767) (lf 110016382146554406048989228) (lf 85771570872336))) (node (node (node (lf 2885804043) (lf 126455514972206) (lf 2885804043) (lf 2885804043)) (lf 3020251149) (lf 14027448465) (lf 16711884985)) (node (node (lf 936845489248256140) (lf 1982565) (lf 936845489248256140) (lf 936845489248256140)) (lf 8929043885775664726162) (lf 50033349713947) (lf 3244321)) (node (lf 50029725442067) (lf 68723570860077) (lf 15638257831) (lf 3490139)) (node (lf 811043) (lf 15638077641) (lf 7584210991) (lf 136349106503696))) (node (node (node (lf 9887797121271134789642) (lf 136351656640566) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 25841409253391) (lf 133605361344659) (lf 139104127525053)) (node (node (lf 14161240211) (lf 138555109113976) (lf 14161240211) (lf 14161240211)) (lf 16443220149) (lf 68725718605909) (lf 3522863)) (node (lf 120409073885339) (lf 16980091037) (lf 136905372803273) (lf 3506539)) (node (lf 30239724199943) (lf 120410416439435) (lf 132506990739632) (lf 138548935098396)))) (node (node (node (node (lf 1543577607) (lf 12215148598) (lf 1543577607) (lf 1543577607)) (lf 11879653513) (lf 14832738445) (lf 139104664576181)) (node (node (lf 96216999387275) (lf 16912449603) (lf 96216999387275) (lf 96216999387275)) (lf 11879702701) (lf 48934106587207) (lf 3187075)) (node (lf 12282159251) (lf 1515703) (lf 6376087583) (lf 3227973)) (node (lf 121506572230805) (lf 11953940565911115726914) (lf 129758144512170) (lf 3187075))) (node (node (node (lf 13355901063) (lf 1982499) (lf 13355901063) (lf 13355901063)) (lf 129204227498123) (lf 1712209) (lf 1892567)) (node (node (lf 7600842271574581174410) (lf 136353804124246) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 32439284424723) (lf 14564384981) (lf 3490065)) (node (lf 14564139157) (lf 94905178124557991190806554) (lf 827491) (lf 3162451)) (node (lf 87421577519247) (lf 963883583378350214) (lf 132507057873069) (lf 95667175669776))) (node (node (node (lf 9597722763) (lf 136351119769646) (lf 9597722763) (lf 9597722763)) (lf 7315365933) (lf 16174948553) (lf 8389615675)) (node (node (lf 1812127763) (lf 16242229350) (lf 1812127763) (lf 1812127763)) (lf 7852171315) (lf 104576584825608357357895706) (lf 3227941)) (node (lf 32437673615371) (lf 12685107381) (lf 127008828350631) (lf 3514795)) (node (lf 1859747) (lf 15638012041) (lf 7449927759) (lf 10940022812))) (node (node (node (lf 918828892453707914) (lf 117660227125306) (lf 918828892453707914) (lf 918828892453707914)) (lf 91277957943849737030778894) (lf 1089990970819895442) (lf 139104060407996)) (node (lf 10537312403) (lf 31339772698647) (lf 12839352759550854397980) (lf 3359031)) (node (lf 120407194820747) (lf 4228341815) (lf 1117020816129196200) (lf 3285391)) (node (lf 127005338443943) (lf 1053955576194228362) (lf 16443662563) (lf 100066161770526)))) (node (node (node (node (lf 2617434119) (lf 13825064995) (lf 2617434119) (lf 2617434119)) (lf 15637749897) (lf 100949364644900102929465414) (lf 139104664330421)) (node (node (lf 113810124972175) (lf 126457662455886) (lf 113810124972175) (lf 113810124972175)) (lf 132503030849705) (lf 52232641372183) (lf 3350935)) (node (lf 12282159239) (lf 1515689) (lf 14832836817) (lf 3375433)) (node (lf 990878240020267148) (lf 14228750536) (lf 129207784521898) (lf 3539325))) (node (node (node (lf 1188989886728839174) (lf 16912769148) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 129205167022219) (lf 62127843434513) (lf 2039929)) (node (node (lf 82209907429036952849072140) (lf 128657491050586) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 100617462112403) (lf 14564384969) (lf 3391773)) (node (lf 118759605059732) (lf 102816351084699) (lf 1892455) (lf 3424599)) (node (lf 10671538318) (lf 5436416071) (lf 139104396091565) (lf 113259361976336))) (node (node (node (lf 13624270987) (lf 113261912113206) (lf 13624270987) (lf 13624270987)) (lf 12685025453) (lf 1728595) (lf 2072701)) (node (node (lf 5570453523) (lf 16242262122) (lf 5570453523) (lf 5570453523)) (lf 12416622771) (lf 121510733373595) (lf 3244331)) (node (lf 87421711769747) (lf 103916399665309) (lf 66528037642343) (lf 3359079)) (node (lf 1417385) (lf 50033081278475) (lf 62129722499121) (lf 113260167282716))) (node (node (node (lf 43431850270727) (lf 131953878499386) (lf 43431850270727) (lf 43431850270727)) (lf 96768768688294) (lf 7852466261) (lf 1056831)) (node (lf 14295474325) (lf 11437260579666835947542) (lf 14832853149) (lf 3506487)) (node (lf 8043492070650799079562) (lf 4228309023) (lf 59930564976683) (lf 3457393)) (node (lf 8486322024707362447522) (lf 7315497035) (lf 134706483716275) (lf 117658348077086))))) (node (node (node (node (node (lf 1204359) (lf 131951999451166) (lf 1204359) (lf 1204359)) (lf 7046766631) (lf 14832738507) (lf 1099011914909499570)) (node (node (lf 43432789794827) (lf 14362001475) (lf 43432789794827) (lf 43432789794827)) (lf 26941189365777) (lf 14832836821) (lf 909375)) (node (lf 47832446984211) (lf 828762948696850582) (lf 14832803997) (lf 3440955)) (node (lf 1286173) (lf 1540280) (lf 109412288176133265261412394) (lf 3252619))) (node (node (node (lf 10134560903) (lf 14631067738) (lf 10134560903) (lf 10134560903)) (lf 58827831894059) (lf 114912858267791) (lf 2040051)) (node (node (lf 96217938911367) (lf 138552290541646) (lf 96217938911367) (lf 96217938911367)) (lf 16174686381) (lf 14564384979) (lf 3547567)) (node (lf 118209782210711) (lf 32439015923739) (lf 1859683) (lf 3408207)) (node (lf 17044242358287) (lf 56630687948871) (lf 68726792478765) (lf 3473791))) (node (node (node (lf 1138699) (lf 117659421818926) (lf 1138699) (lf 1138699)) (lf 1417261) (lf 14027448521) (lf 13872528070710125068344)) (node (node (lf 114910844559497) (lf 15435874405) (lf 114910844559497) (lf 114910844559497)) (lf 133603213598867) (lf 2040025) (lf 3490079)) (node (lf 17044376608779) (lf 102816283967642) (lf 13208364209366475784230) (lf 3391835)) (node (lf 319523) (lf 15638012103) (lf 7584211051) (lf 128652524994576))) (node (node (node (lf 15944059559947) (lf 128655075131446) (lf 15944059559947) (lf 15944059559947)) (lf 1433647) (lf 120410953392339) (lf 114852675792889672121417788)) (node (node (lf 12013723795) (lf 138554572243056) (lf 12013723795) (lf 12013723795)) (lf 12416622741) (lf 120960977551514) (lf 3440943)) (node (lf 120407060603027) (lf 16980091061) (lf 136905372803303) (lf 3539303)) (node (lf 30239724216359) (lf 129207314784459) (lf 132507057660081) (lf 131951865233436)))) (node (node (node (node (lf 1335443) (lf 11677319203) (lf 1335443) (lf 1335443)) (lf 12416524455) (lf 15906513101) (lf 13724936101521842143284)) (node (node (lf 43433863536647) (lf 16107044931) (lf 43433863536647) (lf 43433863536647)) (lf 62125695688721) (lf 14832803989) (lf 8658067569)) (node (lf 47832446984199) (lf 1405189058262892584) (lf 9298154428528259072156) (lf 3350935)) (node (lf 85837127663781805736280084) (lf 614467) (lf 130307900137643) (lf 3473785))) (node (node (node (lf 11208351879) (lf 15704809578) (lf 11208351879) (lf 11208351879)) (lf 96218878664843) (lf 114363102478478) (lf 1990887)) (node (node (lf 6420178585566483398790) (lf 128657222615126) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 8855234388183685070992) (lf 66526426882121) (lf 3227913)) (node (lf 14563860629) (lf 94905178124558541550665770) (lf 128658297348258) (lf 3539279)) (node (lf 86441664369572614550798350) (lf 113812943986823) (lf 110016824868412175078228012) (lf 86871082516496))) (node (node (node (lf 2885902347) (lf 128654538260526) (lf 2885902347) (lf 2885902347)) (lf 7315234859) (lf 132505178595473) (lf 1121530463204868280)) (node (node (lf 936845489248256136) (lf 16643981413) (lf 936845489248256136) (lf 936845489248256136)) (lf 1482805) (lf 67626072694811) (lf 3293473)) (node (lf 50029725442059) (lf 68723570860061) (lf 128108608413863) (lf 3539291)) (node (lf 1368227) (lf 14027399305) (lf 7449960551) (lf 138548129792016))) (node (node (node (lf 112711552868493) (lf 138550679928886) (lf 112711552868493) (lf 112711552868493)) (lf 91277957943850287122169894) (lf 1089990970954121427) (lf 139104597410012)) (node (lf 14161436819) (lf 9002857885867424759956) (lf 68725718605901) (lf 3162419)) (node (lf 102815008776339) (lf 139100905971869) (lf 132506789159081) (lf 3178861)) (node (lf 56628540203047) (lf 129206509461643) (lf 132506990543024) (lf 10603487262)))) (node (node (node (node (lf 2617319431) (lf 12482723875) (lf 2617319431) (lf 2617319431)) (lf 15637815465) (lf 1695823) (lf 134706483601589)) (node (node (lf 87420906365063) (lf 117661569302606) (lf 87420906365063) (lf 87420906365063)) (lf 97318524526737) (lf 52232775721031) (lf 3260675)) (node (lf 10671546503) (lf 16711622839) (lf 6376054863) (lf 3260741)) (node (lf 121506572181645) (lf 1679561) (lf 1062978719843958954) (lf 3375485))) (node (node (node (lf 13356032135) (lf 1982627) (lf 13356032135) (lf 13356032135)) (lf 102816082649227) (lf 62127843434573) (lf 1892535)) (node (node (lf 7600842271574581174406) (lf 138552827412566) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 11289650596080848748562) (lf 14564384969) (lf 3227925)) (node (lf 14564139145) (lf 103916399648939) (lf 860261) (lf 3342675)) (node (lf 87421510402190) (lf 1035941177416278150) (lf 139104127639757) (lf 100065222246416))) (node (node (node (lf 10403029131) (lf 138550143057966) (lf 10403029131) (lf 10403029131)) (lf 11879686315) (lf 14027399313) (lf 8255266907)) (node (node (lf 3422740499) (lf 136354877866086) (lf 3422740499) (lf 3422740499)) (lf 4094107701) (lf 104576584825607806998102042) (lf 3309861)) (node (lf 50029859659787) (lf 12685107373) (lf 15503777959) (lf 3162467)) (node (lf 10773348927599370633250) (lf 1663051) (lf 7449927727) (lf 95667980976156))) (node (node (node (lf 1171471) (lf 119859250413626) (lf 1171471) (lf 1171471)) (lf 97318524510351) (lf 1744981) (lf 1056891)) (node (lf 12147925139) (lf 30239992635415) (lf 14832853205) (lf 3408183)) (node (lf 120409073901723) (lf 4228341807) (lf 1117024664621220008) (lf 3375473)) (node (lf 127005875364007) (lf 1053962173263995018) (lf 16443662547) (lf 102265185058846)))) (node (node (node (node (lf 4764917767) (lf 13825761358) (lf 4764917767) (lf 4764917767)) (lf 1400875) (lf 100949364644900102929465358) (lf 1135043461982863540)) (node (node (lf 113811198713999) (lf 128656685744206) (lf 113811198713999) (lf 113811198713999)) (lf 11879702673) (lf 12617996333166656897094) (lf 3416479)) (node (lf 100615985488019) (lf 16711622825) (lf 14765719760) (lf 3244363)) (node (lf 990895282651873428) (lf 1630279) (lf 1941613) (lf 3359103))) (node (node (node (lf 9731907719) (lf 100067235512366) (lf 9731907719) (lf 9731907719)) (lf 6862972516324592599178) (lf 12396716465226405969936) (lf 66528306077785)) (node (node (lf 82209907429036952849072136) (lf 131956025983066) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 102816485367955) (lf 16711885013) (lf 3490077)) (node (lf 118759605059720) (lf 846779546229620890) (lf 57731273482279) (lf 3473751)) (node (lf 87421510402190) (lf 7047028807) (lf 139104127393965) (lf 117657408552976))) (node (node (node (lf 11476885643) (lf 117659958689846) (lf 11476885643) (lf 11476885643)) (lf 11879686285) (lf 50033618231379) (lf 68727732084845)) (node (node (lf 10134659219) (lf 136355146301546) (lf 10134659219) (lf 10134659219)) (lf 12685058227) (lf 120410684874907) (lf 3309867)) (node (lf 87421711769739) (lf 139100906021045) (lf 66527500755017) (lf 3408231)) (node (lf 1482921) (lf 99740291179273090748661770) (lf 111225898279995991999184976) (lf 117658213859356))) (node (node (node (lf 25840603766799) (lf 16241868858) (lf 25840603766799) (lf 25840603766799)) (lf 96768768688270) (lf 7852499029) (lf 1007727)) (node (lf 954862087519248530) (lf 11437260579666835849238) (lf 139103053766869) (lf 3522871)) (node (lf 8043618172539944263826) (lf 4228243487) (lf 67627146567723) (lf 3482023)) (node (lf 8486285992611741450374) (lf 5167996941) (lf 16309313747) (lf 119857371365406))))) (node (node (node (node (node (lf 1335431) (lf 16241639454) (lf 1335431) (lf 1335431)) (lf 7046832169) (lf 15906480331) (lf 2007157)) (node (node (lf 43433863536651) (lf 14630469699) (lf 43433863536651) (lf 43433863536651)) (lf 62125695688749) (lf 16443449557) (lf 778303)) (node (lf 30238650327047) (lf 1515577) (lf 16980353229) (lf 3473723)) (node (lf 51129505521691) (lf 1540272) (lf 109412288176132714901618730) (lf 3375481))) (node (node (node (lf 11208302727) (lf 15435874339) (lf 11208302727) (lf 11208302727)) (lf 90068884478223274941366282) (lf 113813078204559) (lf 2040039)) (node (node (lf 113810124955783) (lf 119861129461846) (lf 113810124955783) (lf 113810124955783)) (lf 11879653521) (lf 972895731106496662) (lf 3383707)) (node (lf 7896026205551422750854) (lf 67623924949035) (lf 13060754226330580041762) (lf 3440975)) (node (lf 52228882915343) (lf 47834057990151) (lf 68727060930637) (lf 3506559))) (node (node (node (lf 2885787659) (lf 119858445107246) (lf 2885787659) (lf 2885787659)) (lf 3288703019) (lf 132505178595529) (lf 13872528070709319761976)) (node (node (lf 792713258540826760) (lf 15704342629) (lf 792713258540826760) (lf 792713258540826760)) (lf 6863008549520194945170) (lf 1794139) (lf 3522847)) (node (lf 32437673631771) (lf 1548349) (lf 15638257891) (lf 3440987)) (node (lf 352291) (lf 13490512009) (lf 7584211047) (lf 131951059927056))) (node (node (node (lf 42333143965709) (lf 131953610063926) (lf 42333143965709) (lf 42333143965709)) (lf 26941189349415) (lf 133605361361107) (lf 139104664527037)) (node (node (lf 14161207443) (lf 16644980856) (lf 14161207443) (lf 14161207443)) (lf 16443187381) (lf 120410617757850) (lf 3457327)) (node (lf 102814874558603) (lf 12684992669) (lf 132506789404873) (lf 3391851)) (node (lf 56628003282983) (lf 120410282221707) (lf 132506789224625) (lf 16241623068)))) (node (node (node (node (lf 89070240874630) (lf 11678277678) (lf 89070240874630) (lf 89070240874630)) (lf 15637749927) (lf 14027432077) (lf 139104933028083)) (node (node (lf 43433863667727) (lf 1982531) (lf 43433863667727) (lf 43433863667727)) (lf 62125695672337) (lf 9003002018649834406036) (lf 8658034801)) (node (lf 10256632915856606773254) (lf 12416639157) (lf 6376087639) (lf 3547567)) (node (lf 85837127663781805736280076) (lf 680003) (lf 129207851638955) (lf 3506553))) (node (node (node (lf 13355835527) (lf 16107044899) (lf 13355835527) (lf 13355835527)) (lf 129204361732267) (lf 114363102445710) (lf 1990871)) (node (node (lf 7600770206283894702214) (lf 131955757547606) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1466419) (lf 14564384981) (lf 3178765)) (node (lf 12416376969) (lf 94905178124558541550665754) (lf 133056343859362) (lf 3178833)) (node (lf 86441664369572614550765582) (lf 118211393151111) (lf 139104396091627) (lf 9663963152))) (node (node (node (lf 5033385995) (lf 131953073193006) (lf 5033385995) (lf 5033385995)) (lf 4094042157) (lf 16174948557) (lf 8389615723)) (node (node (lf 936845489248239752) (lf 128658296356966) (lf 936845489248239752) (lf 936845489248239752)) (lf 3825639475) (lf 104576584825608357357961290) (lf 3326241)) (node (lf 50031738724379) (lf 68723570810909) (lf 15504007367) (lf 3244381)) (node (lf 1400995) (lf 15638143177) (lf 7449960527) (lf 86871887822876))) (node (node (node (lf 112711552966797) (lf 12482797626) (lf 112711552966797) (lf 112711552966797)) (lf 91277957943850287122169870) (lf 981902380739747986) (lf 139104597409980)) (node (lf 7748434236364146507923) (lf 1499191) (lf 51133398229021) (lf 3277107)) (node (lf 120407194820755) (lf 139100905906333) (lf 1117024664621465768) (lf 3309933)) (node (lf 56628540137479) (lf 129207314768011) (lf 132506722107568) (lf 10940039198)))) (node (node (node (node (lf 1543626759) (lf 12483584058) (lf 1543626759) (lf 1543626759)) (lf 12416524425) (lf 44535523139599) (lf 139104933028053)) (node (node (lf 96216999387271) (lf 119860592590926) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849709) (lf 48934106488855) (lf 3293443)) (node (lf 12282224791) (lf 1515701) (lf 6376054815) (lf 3293509)) (node (lf 121508719730837) (lf 1745097) (lf 129758144315562) (lf 3391869))) (node (node (node (lf 7305658333200028598407) (lf 16644333688) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167055019) (lf 62127843434569) (lf 1761463)) (node (node (lf 1187857) (lf 14630559834) (lf 1187857) (lf 1187857)) (lf 11289668610479358230546) (lf 1777879) (lf 3277077)) (node (lf 101165137297544) (lf 103916399648923) (lf 893029) (lf 3359063)) (node (lf 10671571094) (lf 1035945575462789254) (lf 139104127639725) (lf 102264245534736))) (node (node (node (lf 10403045515) (lf 102266795671606) (lf 10403045515) (lf 10403045515)) (lf 12684992683) (lf 16174948497) (lf 8255266875)) (node (node (lf 3422773267) (lf 138553901154406) (lf 3422773267) (lf 3422773267)) (lf 7852204085) (lf 121510733439179) (lf 3326245)) (node (lf 50031738740763) (lf 12685107357) (lf 1044962122311188646) (lf 3309923)) (node (lf 1417379) (lf 50033081294923) (lf 7449731119) (lf 100066027552796))) (node (node (node (lf 25839664226315) (lf 126456320278586) (lf 25839664226315) (lf 25839664226315)) (lf 97318524477583) (lf 5973385299) (lf 1056879)) (node (lf 14295408787) (lf 34638307581975) (lf 14832853197) (lf 3424567)) (node (lf 120409073868947) (lf 4228341791) (lf 1925227) (lf 3408241)) (node (lf 127005338427527) (lf 1679437) (lf 16443662515) (lf 10603749406)))) (node (node (node (node (lf 4765048839) (lf 14362001443) (lf 4765048839) (lf 4765048839)) (lf 32438747504683) (lf 100949364644900102929432590) (lf 1117027414004367540)) (node (node (lf 96217938911371) (lf 131955220676686) (lf 96217938911371) (lf 96217938911371)) (lf 16174686383) (lf 12617996333166656897046) (lf 3449251)) (node (lf 118208171532435) (lf 2039993) (lf 1802456) (lf 3260747)) (node (lf 990895282651824268) (lf 47834058006599) (lf 68727060930667) (lf 3383707))) (node (node (node (lf 11342520455) (lf 102266258800686) (lf 11342520455) (lf 11342520455)) (lf 8633913991695816810658) (lf 14027448525) (lf 66528306077753)) (node (node (lf 97316511015049) (lf 16242131034) (lf 97316511015049) (lf 97316511015049)) (lf 133603213615283) (lf 1777877) (lf 3408159)) (node (lf 118759605043336) (lf 103366643826858) (lf 13208364209916567371846) (lf 3490135)) (node (lf 18144022470673) (lf 99135754527527676485877768) (lf 1080994218401956012) (lf 119856431841296))) (node (node (node (lf 13624369291) (lf 119858981978166) (lf 13624369291) (lf 13624369291)) (lf 15906250925) (lf 50033618214931) (lf 114852675792889672658419804)) (node (node (lf 10403094675) (lf 138554169589866) (lf 10403094675) (lf 10403094675)) (lf 12148170901) (lf 120960977617098) (lf 3326251)) (node (lf 102815008792731) (lf 139100906021037) (lf 66527500754985) (lf 3424615)) (node (lf 1482925) (lf 120410416455883) (lf 111225898279995991999184944) (lf 119857237147676))) (node (node (node (lf 43432789811215) (lf 136351925076026) (lf 43432789811215) (lf 43432789811215)) (lf 96768768655502) (lf 14564368595) (lf 1007711)) (node (lf 1237015) (lf 11437260579116744491030) (lf 121510733455517) (lf 3309881)) (node (lf 8043618172539944263818) (lf 12685090993) (lf 58830516477995) (lf 3539313)) (node (lf 8486322021408760414342) (lf 7315628109) (lf 16309313715) (lf 10604027934))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226a2d6c5370b59 0x1502476c5c70b92 0xe6a477c1c50396 0xf0421648f18792) (w 0x172c42548f38862 0x175442748f591a2 0x9ba47ac8f50b8e 0x1e7c3ad48f780fa)) (q (w 0x23ee3c586e491f3 0x110c21648fd8ebe 0x23fe3c587888887 0x1e263c4878b0ef1) (w 0x1b8225dc4bb0735 0x156c32049018f3e 0x22e40ab88769207 0x1a9c3ce8688920b))) (q (q (w 0x24263cf8786920f 0x1e1a485c79f0f39 0x1e7c380490d91f2 0x24463508760921f) (w 0x1a24485c90b0f0d 0x242648486f29227 0x3a48ac3e909bd 0x23c248bc02b00b6)) (q (w 0x1e7c3ba49198806 0xe6a48ec79d1237 0x1a8c3c743e387c6 0x1b1a3c7c73f1206) (w 0x1d4c359491f8d4a 0x248611b82808d67 0x1dd2491c1ed04d9 0x1e9c34449259202)))) (q (q (q (w 0x1a2435287a8924f 0x1df436149298d8e 0x8dc3fa492b8dce 0x4540dd492d8fe2) (w 0x195432b8874925f 0x17142e688d09263 0x24d60ab81ac9267 0x1fd449bc22504dd)) (q (w 0xb1400749398fe2 0x1e4c376493b83a2 0x75415a86d10ddb 0x24fe1738622927b) (w 0x1a2c30583490cc1 0x250e48d875a9283 0x6b24a2c05b0b2d 0xb6c16349479256))) (q (q (w 0x252e2d785e89293 0x246235ac7850d69 0x138c28f852108fe 0x1e14389494d89ca) (w 0x13ce27983930e9e 0x7823a7c3571101 0x131409f494f862e 0x254e261852292a3)) (q (w 0x1c524aac29f0711 0x1d3a35bc6b70ee6 0x1124291474f86d6 0x256608c81ba92af) (w 0x21724adc119036d 0x25760db81170232 0x4644afc0ab1129 0x6e24b0c1b70372))))) (q (q (q (q (w 0x208400749638156 0x12dc08c813892cb 0x20f4055885a92cf 0x25ae04f800e92d3) (w 0x21524b6c83d1026 0x1ca24b5c83b12d6 0x107c3d2896f8efa 0x25ce262864c92e3)) (q (w 0x1caa4bac4530a45 0x25e637489778ea6 0x1ff24bdc69f0ded 0xdcc3fa497d8a1e) (w 0x5940b4800e92ff 0x26063cf874282d3 0x260e43a86511101 0x1c0a4c2c6a30e11))) (q (q (w 0x262635f89878f32 0x21d24c2c9850e95 0x3a0b4c81702d2 0x58c0b38825904a) (w 0x1e520b4c16902d6 0x143c45a498b9302 0x20ec007498d9186 0x264640b800e931f)) (q (w 0x1ade1c986b701e1 0xe141c4825b06e1 0xe4c34d87189327 0x11141cd49958dae) (w 0x148c2838503132f 0x13dc4cb49998a3e 0x26763d186889337 0xe6c283843f0a41)))) (q (q (q (w 0x267e4cc84c3097e 0x268628385030735 0x19cc4d1c25f070d 0xc6c4a749a586d2) (w 0x12ce25984ba929f 0x225a25dc1f504f5 0x229a4d3c8470156 0x22524d4c5110a2a)) (q (w 0x143c28889ab933e 0x26be27c894c935b 0x3a4d8c6a10dcd 0x1b8413849b38142) (w 0xc1c17e46e18d4e 0x5fc004817c936b 0x5fe21f839a82fb 0x26de3fc85171129))) (q (q (w 0x26dc28c85150ff5 0x2174287885e936f 0x5bc0b9800e9373 0x1bce3cf86f29377) (w 0x1bea484c90905f9 0x1b1417e89bd8d46 0x148448c84de937f 0x1e2c39d49c189f2)) (q (w 0x12844e2c6c11387 0x27263cf8736938f 0x19b24e5c97b0d81 0x27361cd861f081a) (w 0x273e2f186a50efd 0x26f636289bd05fd 0x1e924e8c813001d 0x1a2437389d38efa)))))) (q (q (q (q (q (w 0x4da4eac2710dcf 0x1baa4ebc313022e 0x276e13889d98d4a 0x12844eec9c30e4d) (w 0x8b413e49df883e 0x27861498386845b 0x14041cd49e386d2 0x279e3cc879693cb)) (q (w 0x782351c6a30d89 0x20f44f4c3530532 0x27ae12d88571026 0x21cc41089e91089) (w 0x2840dc49e984b6 0x21b24f7c17113db 0x253a4f8c85b133e 0x27ce1aa83591076))) (q (q (w 0x20ec42a829303c1 0x204c1aa894e93eb 0x2ac13e481390ae 0x27e60b8800e93ef) (w 0x253c1bc8293107d 0x21524fdc81710ae 0x7824fac9f50532 0x1c441c949fd9042)) (q (w 0x73c0e8833e93ff 0x20ec0f04a01929e 0x7841b483869077 0xc6c40b89fb1102) (w 0xde44fa4817862e 0x5c43f84a0390da 0x281641e837b1276 0xde43f981711275)))) (q (q (q (w 0x1b5a502ca0506fa 0x6e234dc1d50d36 0x4440db46d7813e 0x27e2504c16d140f) (w 0xd641a048219042 0x282e1ac838493f3 0x210a506c1750379 0x2092507c0a1013e)) (q (w 0x28460ba817102da 0x3a509c09f0379 0x165a50ac17102da 0x2ac0de4a17846e) (w 0x286e14f83829433 0xcbc50ec9870de9 0x14ac2c94a1f85fe 0x288e3cf87229443))) (q (q (w 0x202a512c7990e89 0x1d7c2a14a278d16 0x254618f89509453 0x28ae452844911c9) (w 0x1b0a516c4531341 0x28c620f8a2f92de 0x1cf2514c69f1451 0x23ec37b4a339222)) (q (w 0x10b4202852091f7 0xe1a51ac0ab087e 0x28e61b48a37854a 0xba4246819701f9) (w 0x10a4202839a9477 0x196445d4a3d8a42 0x28f2498c93110f2 0x37451d4a3f887e))))) (q (q (q (q (w 0x4fc09e851f1483 0x13dc0be80629487 0xddc41f4a45880a 0xdd43fa4a478fe2) (w 0x3f2523ca4706fa 0xba4524c0df0322 0x275c52181b70912 0x275e1898385022e)) (q (w 0x229a4bec97d0ff5 0x25f64be85170a26 0x200a521c3eb09bd 0xa02525c8050b8a) (w 0x174c3fc4a4d83ea 0x173c4014a4f9002 0x156c2a14a518ff2 0x2956407800e94a7))) (q (q (w 0x37c246819301f9 0x22542e988aa94af 0x207640e800e94b3 0xdf4138892b035d) (w 0x7f60e681fc94b7 0x17b42f583cb0ae5 0x17342e388d894bb 0x20040a387e094bf)) (q (w 0x1d4c3d34a6190ee 0x299649481ae94c7 0x299e1e483cf0bdd 0x213a534c6a10ef5) (w 0x2132535c8d90ba2 0x29ae53585cb0b8a 0x29b602f85970a61 0x29be12b82630b2d)))) (q (q (q (w 0x191a538c40d0b85 0x10ba3c4c5dd0f12 0x8941984a738762 0x10342e04a75869a) (w 0x86453bc5ef0bd6 0x29ee02c81b894f3 0x29f642f81ed1171 0xdc253fc2af067d)) (q (w 0x1e1c3234a8185c6 0x22bc31788e09507 0x18cc31788d2950b 0x22ac31688b0950f) (w 0x1e22543ca871513 0x1a0c33c859f0ab6 0xb6c17183408f13 0x2a3610889fc9517))) (q (q (w 0x1a42547c8fb04e5 0x43688a918f26 0x8941394a9383aa 0x2a5e24480fc952b) (w 0xe1409b813d06a6 0x2a6e1e880429533 0x22c254ec16f12c9 0x22ca54fc6250c52)) (q (w 0x2a8654f88e70c5e 0x2174551c6311161 0x18dc3178868954b 0x1a440004aa5954a) (w 0xf041db46918d26 0x2a9e4f387768d27 0xa7c2f74aa98cca 0x2ab6019842e9557))))))) (q (q (q (q (q (q (w 0x1a4e21886930859 0x1b8a557c2550485 0x9fa558c7030f32 0xa02559c281155e) (w 0x2acc55ac1cd039e 0x7ee0e681fa9567 0x2ade43f822510a5 0x9ca55cc4470735)) (q (w 0x1a943854abb83da 0x6f607f81bc8d4b 0x14ba55ec1ed0a89 0x243c3ca4abf83a6) (w 0x2b0e05381ba9583 0x166a562c6a10df1 0xcc2563c05d00be 0xfa42184ac9843a))) (q (q (w 0x16402d859a9597 0x2b3e2ad8646959b 0x1c8a568c5af0b25 0xd413f47239236) (w 0x2b4e50e82f89237 0x29ea56ac5af0cd9 0x18942974a7b80ba 0x18d42974ad78c4e)) (q (w 0x285411e4ad98c62 0x6ec02e80a70156 0x279256dc1cf036e 0x1a0c55d49e589fa) (w 0x39c0db4add8d0e 0x2b86243861e95bf 0x138a571c29f1009 0x28741964ae582ee)))) (q (q (q (w 0x2ba63be876895cf 0xbac3364aeb8e0e 0x97c13e4aed8ce6 0x96c13e4aef84b2) (w 0x2bbc3398af184ae 0x2bce105827c95df 0xa04105803103fd 0x1741404af584fa)) (q (w 0x1d8257ccab315ef 0x8942c24ac5958a 0x1614575833095f7 0x1d9e3cc876695d7) (w 0x2bf627e846709bd 0x137c57fc5f50cd9 0x2bf41cd8501081a 0x181416e82c695fb))) (q (q (w 0xe0a580c6310ce2 0x111c2174b038622 0x2c1e2f285be960b 0x2c2608a8111001d) (w 0x17a2585c6a50659 0x24941374b0d8ace 0x1a7c37b82f8924b 0x7b417c469f855e)) (q (w 0x2c3e24586728def 0x1c44399c7930e65 0x266e27a899a9623 0x2c5628f8b138a46) (w 0x295258bc4490a39 0x207258cc0a70156 0x5bc58c8843014a 0x6ec0db8057134e))))) (q (q (q (q (w 0x2c761f484e69637 0x19c258fc0a7125d 0xa0c2f04b2186b2 0x2b3e33c8ace9647) (w 0x1782592c59f0cc9 0x1e2c3af4b278b3e 0x2cae27b839a9653 0xe6a596c05d0371)) (q (w 0x2ac2164b2f890a 0x17b410a85729663 0x23ec1364b338bd2 0x13041cd48fb85fa) (w 0x2cde1e1839a966b 0x177c136853d0b05 0x1a843ba86e30ed2 0x1c0c38386a70d3a))) (q (q (w 0xd342cf83310e02 0x1a1c341867f0cf2 0x13d4595453d844a 0x1a864ed87908d3b) (w 0x1a9e38187990e49 0x1c062a18ac505f9 0x19e42f189430a85 0x181c32147038d06)) (q (w 0x250e11c82808ed3 0x16124edc3ef09cd 0xa3429e4ac595d2 0x5fe222817e8a7b) (w 0x268a59cc4f509bd 0x10c24d1ca7104c6 0x11242144b3b8156 0x7b43508ace967b)))) (q (q (q (w 0x1baa350c6870d06 0x143c4b246eb939e 0xb8c1c349cf904a 0x2a443884b3f8712) (w 0xe12548c3930002 0x2d064a482c705ba 0x2d0e15882b31525 0x2d1633482eb0c45)) (q (w 0x2d1e1ac83570a19 0x147a5a4c4810a3d 0x12dc2914b4b896e 0x2d3e229839a969b) (w 0x147a5a8c0910371 0x22525a9c5230816 0x2d564d488970a1e 0x6ea5abc4bf02fd))) (q (q (w 0x2d6e0dc8b5981c6 0x25925aec16f140d 0xd0a5afc81d0a2a 0x26540ea4b6186aa) (w 0xe2412d8384932b 0x14841e4851e96c7 0x19b25b3c4f916cb 0x14544564b69890e)) (q (w 0x14543dd4b6b913a 0x14544224b6d8f7a 0x145444f4b6f9086 0x14544584b71915e) (w 0x143c43a4b739142 0x143c45c4b7590e6 0x143c4234b779156 0x143c45e4b79908a)))))) (q (q (q (q (q (w 0xfa42144b7b915e 0x2dfe27c867096fb 0x20f45c0c07d0f69 0x6ac4e2849e9707) (w 0xa7413e4b858cfe 0x139c20284e2970f 0x154e2a98abe9713 0x14825c5c7990d7d)) (q (w 0x242c3224b8d88a2 0x28943d0490b8d12 0x2e4634484cf171f 0x14be31786330a5d) (w 0x2e4e1eb83db1521 0x138c26f805f07e5 0xbec4e581ae972b 0x2e5e20885c09397))) (q (q (w 0xd125ccc1750681 0xaa42f54b9b8b1e 0x17142cf8580973b 0xddc0d54b9f8c9e) (w 0x2e2c3a24ba182ae 0x2e2e0ab84d31742 0x1d140d8841709a5 0x1e8438787990d8e)) (q (w 0x2a42363c5130f52 0xe6a5d1c45f08ba 0x2cd25d2c4c3097e 0x113c5a744bd897a) (w 0xf640a484d2966b 0x97c5cb4b4f8caa 0xcfa5d3c5ef0bd2 0x6aa5d4c2e105d6)))) (q (q (q (w 0xa025d5c377028e 0x15c2164af395e6 0x85c0214bad80be 0x1a643868720975f) (w 0x1f52390c00107ba 0x16bc42a4bb181f6 0x1a3c3458bb3909e 0x2ede1a2883e976b)) (q (w 0x42c4e3c9c70355 0x156c5d94bb986f6 0x1d8c344853f0ca2 0xa9c1c447a78f4e) (w 0x2eee1b583849767 0xaa45dec3110711 0x2f0617884a0977f 0x12843448a630e7d))) (q (q (w 0x2f0e3d0868894c7 0x2f1649d82590479 0x1e825e3c3570709 0x1a245e4c7970f32) (w 0x1c641c9465f8cbe 0x151417b84a08e33 0x2f363ca86609797 0x1d825e7c37b1079)) (q (w 0x156c29f868913a6 0x14724e9c84f11ea 0x2f463ba85dd0866 0x156c29f890d0c8d) (w 0x2436425884f11ea 0x17fc2cd80591789 0x1f543a78342978b 0x55c0a48651107e))))) (q (q (q (q (w 0xdec02b81b10d12 0x1d43f880ad0216 0x9642cd40ad907a 0x18442f9874f8b86) (w 0x12fc09d4bd38732 0x4e25eac30701ee 0x12a407b813b175e 0x2c2407bcbd50c8e)) (q (w 0x162c05680a1001e 0x18c45e28bd30c0a 0x1df43c687a50d86 0x23d42ad85dd0ef6) (w 0x214c59e844b109e 0x10c421484330c4a 0x18bc4228b79076e 0x211c425859d101e))) (q (q (w 0x1e363a9873e815b 0x2f263448bc90cc9 0x298e085837b14c5 0xd125e9c23b1275) (w 0x2f561b9883f142a 0x147a5ebc4f10fa9 0x147a5ecc4870916 0x10cc2914bdb890e)) (q (w 0x1d6c3cf87750bba 0x12a42e9855b0a7e 0x13c45d8848e97bb 0x2411e4bb189d2) (w 0x19c416e8335058e 0x166c12c85c31342 0x19ac4d14bdf8c0a 0x12fc29183850a3e)))) (q (q (q (w 0x2f7c292890d060e 0x6e25f0c399101e 0x2f145e9823d158e 0x106a5e2c6050b36) (w 0x2e4c5e9c5230866 0x43429f855d097e 0x1e2c250875f020a 0x1d4c3d1872b0e7e)) (q (w 0x203442087a70d12 0x14441d284751092 0x162c5ea8be38ba6 0x1fc45e285250bfe) (w 0x16cc42a865114c6 0x174c5ec8be10b5e 0x189442983a50a22 0x2b4421862f108a))) (q (q (w 0x18c441e884b108e 0x14945ee4bc5901e 0x1674407884f17be 0x1a943d44bd58732) (w 0xcce344833317bb 0x22c5f2c45f1725 0x1cfc0d8841b0946 0x1b1c3a986c50e56)) (q (w 0xdec0a486890f4e 0x212440688410216 0x1b161d285110ba6 0x148c2f2894f0711) (w 0x147c2458bd50b66 0x214c3188bc50952 0x18bc42283a50c4a 0x212c40780ad1086)))))))) (q (q (q (q (q (q (q (w 0xcbc5608664815b 0x2b659c80ac8d8f 0xdcc395c359107d 0x1bf23d3c83d0d12) (w 0xbec3d486fd8e1e 0x16c0dc4bc58d12 0x1fc441f8a151276 0x20f4407837b06e6)) (q (w 0x12840de87f097cf 0x16c42183a514c6 0x1f520decac707da 0x13a42828665069a) (w 0x20fc25f8be9891e 0x6f4007893b01c2 0x1e7c3c587950e76 0x203c344879d0f46))) (q (q (w 0x2f9c3178845107a 0x1b1a0dec6310c0a 0x14143ea834d029e 0x20fc25f848f09d2) (w 0xfb4007893b01c2 0x19440de85d31086 0x2f9c157884b101e 0x2f420dec6310c0a)) (q (w 0x1e9c3ce879f097e 0x1b1c32c872a8d8f 0x19c442788f50ab6 0x6f442a89a10b5e) (w 0x214c318884b0b3a 0x18bc5bc88470c4a 0x6f6056858917b2 0x1b1e42183a517a5)))) (q (q (q (w 0x24ec0708be9107d 0x1ca436383ed001e 0x1e943cf877d0f2a 0xf5440786890f3a) (w 0x255c421472b8ca2 0x1e9e42588f50ba6 0x21545e8c9a10a3d 0x12a45f387a70e56)) (q (w 0x2de45ec8605037a 0x1624425859d108e 0x18bc4228631015a 0x20fc3298a62837b) (w 0x203c4dd81770fe2 0x194c1a68bc88e57 0x181449d883f06e6 0x13a427f848b0faa))) (q (q (w 0x1e9e254851e89ff 0x211427f84e30e56 0x13fe407800f16de 0x184427180e90c09) (w 0xe9427f885509fa 0xfbc421800f0ba6 0x20f442281bd07d2 0x2b42c486310c5e)) (q (w 0x2b6425859d101e 0x6f6216802f0851 0xd3419744ff8892 0x12843be873c8e57) (w 0x2f4e01984309377 0xe225f3c3070711 0xaa42f78be98432 0x6c4266849e97d7))))) (q (q (q (q (w 0x1e94361873d0d12 0x1dec1bd810b0efa 0x1d405385dd0fe2 0x210c0de84310866) (w 0x2f842ad839d074a 0x212c2ce884f11ea 0x214c4228631107a 0x211c0568bd90c4a)) (q (w 0xe1a5f0c62f16f2 0xcd40f08bed8552 0x203c302859b057e 0x1ce43ae8bca866b) (w 0x1e643cb86648e73 0x57c3ea873909e2 0x2f8c19f8345068e 0xcd429285ff0b16))) (q (q (w 0x16cc31288530b3a 0x19441d28a630fe2 0x20f42e985af10aa 0x1d7631788450c62) (w 0xdcc2cd852517c5 0x210c3ae883f047a 0x16cc42a865109fe 0x212c4078be10b5e)) (q (w 0x2114318883d0006 0x2b45ec862510a6 0x1d763178b79108e 0x6c40a08157176d) (w 0x1d405387f106f6 0x14fc1ce84970862 0x1df43cf86c30eb6 0x10cc2ee877b0eea)))) (q (q (q (w 0x2f523bdc55b037a 0x162c3bd8843074a 0x23d45ef85250bfe 0xe642ce880f109e) (w 0x2f64318883d1096 0x1d745bc8847015a 0x1894429862f108a 0x1e5e18383848ef7)) (q (w 0x1fc41bd810b178a 0x166c19a823c976f 0x8c09c4335901e 0x1b143f881150376) (w 0x14143ea83350a4a 0x194428f84e9091a 0x16cc27f88551086 0x12a4256877b0b5e))) (q (q (w 0xc42584750eba 0x214c4228631107a 0x211c0568bd90c4a 0x2edc41e43358c5e) (w 0x1b16183838289ff 0x1d0c3cf87870c8e 0x57c3ea84f109a6 0x98c1a1814109fe)) (q (w 0x196c32885c304be 0x268459044ff908e 0x13fe15784ff10aa 0xb742e189a10ce1) (w 0x156c27f82c703be 0x212c407884f11ea 0x12fc29144ff800a 0xe6427f84490e87)))))) (q (q (q (q (q (w 0x189442988450c62 0x148a27fc62f16f2 0x12a44ab899f1346 0x16341f8860509fe) (w 0xe6419a83d50b12 0xcd60568bd90006 0x10cc29044ff9672 0x1e7c3ba85dd0ebb)) (q (w 0x1cde08584a10e6e 0xb1c58081df0b85 0x1e9c39b87f102ea 0x213c2ad84f509c6) (w 0x20f41cc859d101e 0x181431288530c62 0x210c1d285d316de 0xe0a3bdc62f108a))) (q (q (w 0x1bec17d83070552 0x42c250873f0ea6 0xcdc0f087f106f6 0x20f440782bf02ea) (w 0x12fc247473f855e 0x1e9c39f82c705be 0x1dec2d984f509c6 0x18144218b6f074a)) (q (w 0xcd427f858907d2 0x18c4317884517b2 0x203c42580ad000a 0x189442940ad8c5a) (w 0xeda056c0ad176a 0x14720dec429037a 0x103429043358952 0x2b41cd848f8822)))) (q (q (q (w 0x13fe4898902815b 0x291c1bd82c31079 0x1dee08581aa8e7f 0x240e41f81750fe1) (w 0x2852489c91d0d11 0x12dc28e491d812a 0x1d543c987109603 0x11fc5a447118726)) (q (w 0x2b42478b398736 0x123e2ad853e815b 0x10c2389c7130725 0x3c1f6859b00b2) (w 0x183c3364bb5876e 0xdcc1bd8902976f 0x21544d08bb69797 0x4142514bd58d1a))) (q (q (w 0x3225efcba31726 0xf840de40c9807a 0x2f8e1cd817f17c3 0x6ea5f7c4a90a45) (w 0x12a45a94bf181fe 0x6dc48e81ba97e7 0x2fd62628522923b 0x2fde1f284f709bd)) (q (w 0x1e2c39d8bf10941 0x1ca420f80750f46 0x2fe61d287a50efa 0xe4a5fdc15709a5) (w 0x144c34447178e2e 0x2cd45994bfd8ca2 0x2c46588839297ff 0x139a3a5c7530e95))))) (q (q (q (q (w 0x2f743444c0182f2 0x300e08582fa97bb 0x13fe42788f509fd 0x212a4e9c9d31095) (w 0x112459944ff89fe 0x1cfe39f87f0980b 0x19b2603c373107d 0x13f43364c098a06)) (q (w 0x164403083f09817 0x2f741974c0d8b26 0x213c47a848e97bb 0x2f3c3f84c0f9096) (w 0x304627a8914979f 0x18446044c1396f2 0x305e3458855182b 0x165a60cc3470705))) (q (q (w 0xf5403a8b09165a 0x1164363841f123a 0x203c25485230866 0x210c1d285d30732) (w 0x24765e086468d8f 0x1e1c39e87270d8e 0x1df43c587f1107e 0x1d7c1bd83730f3e)) (q (w 0x303c4e9875b0ec2 0x131c3288c0d0a4a 0x210c1d28399107a 0x1b1e425884f0ab6) (w 0x1cdc250865d0f1d 0xe942e98a630216 0xabc196465d8ab6 0x164c302870b043a)))) (q (q (q (w 0x274c3d485250e1e 0x20fc329834d0d12 0x1fc40b081750faa 0x138c3d38bcb0cba) (w 0x213c363884709ea 0x18944298631107a 0x174c0568c0910aa 0x18bc4228843074a)) (q (w 0x1fc4b8465d9096 0x1342363c37b17fa 0x1ec5d181b90282 0x107c1ed83d700ea) (w 0x1e2c3a487270836 0x1c2e3b0875f0efa 0x7844a7835305d9 0x15642f58b9d054a))) (q (q (w 0x13a4246870b0a7e 0x203442084ad0f4e 0xe942e98849101e 0x1cf448e42ed9086) (w 0x1d843cf877d0f0e 0xe942e9853f0eb6 0x134c5f284d08e6f 0x174c385854503de)) (q (w 0x57c5eb470b874a 0xd4c1a081410e16 0x17ac5ce82a503c2 0x1d1439b85590aba) (w 0x20fc17687390f32 0x203c406884106e6 0x1fc432884751092 0x210c2e983a50d8e))))))) (q (q (q (q (q (q (w 0xf5c5ef42ed907a 0x106c2ae81ef07b6 0x1d7c394853f0a8a 0x1e943c5877d0e76) (w 0x17fc17686890f46 0x131c3288c0d0a4a 0x20f4424880d1082 0xe6431288530c62)) (q (w 0x174c604885508ea 0x18bc4228843074a 0x194c085890285db 0x1e9439e86890942) (w 0x2f2c20d87290efa 0x137c27187a707aa 0x1ecc176884709ea 0x197459984570866))) (q (q (w 0x212c42185d3074a 0x18bc4228631107a 0x2b460488550c4a 0x1a5c0aa800085db) (w 0x2ec41ea875109a6 0x117c0f785910eae 0x150c25485250a52 0x210453189d30946)) (q (w 0x156c2bb8849101a 0x42c328884b109e 0x1cec3d087990e8a 0x2ff43d1878b0ebe) (w 0x1c20aac37b11ea 0x141407d819b0896 0x165c0de82310476 0x5241ea883f0faa)))) (q (q (q (w 0x1344267814102ae 0x211425484931762 0x178a32ec6510732 0x148c14186c78866) (w 0x191c18384bf0712 0x1d140aa865d0e17 0x1e7c3cc87750f0e 0xdec5fe879d0f42)) (q (w 0x156c47a8845107a 0x6e20aac84b109e 0x197650a8a091366 0x2ed43c380e501ed) (w 0x1e74292879f0c0a 0x20fc1b9868913a6 0x2c7c291844b0cba 0x23d441e880f0952))) (q (q (w 0x1944425884f0ab6 0x215417681550fe2 0x18bc31288531812 0x26ea07bc0ad0c62) (w 0x303c486876105e2 0x2b6c48b81b885e3 0x181411882c50676 0xbc429285930b22)) (q (w 0x20f44078373107e 0x214c31788450c62 0xbcc2a147298c4a 0x1cec3af86470942) (w 0x1e8c3cf878b0f0e 0x3dc39486890f3a 0x156c47a8845107a 0x1fc4328884b109e))))) (q (q (q (q (w 0x302442a82ed02aa 0x18c4317862510a6 0x2e3c26840f7815a 0xdcc0a787298d12) (w 0x1974282883f0faa 0x124c5d88b1f0a3e 0x124e328880f0952 0x19764078b1f1429)) (q (w 0x6dc0dc80a11611 0xdcc41f880f0cba 0x1c2a32ec631107a 0x1e743cf87750f0e) (w 0x3dc249865d0d12 0x20f432881550fe2 0x215431788450c62 0x23d417680ad1812))) (q (q (w 0x1894429884f0ab6 0x30444238c051096 0x3de31280ad05da 0x57c0aac3570681) (w 0x1014201852085db 0xbc429285910927 0x10dc4ff42f1907a 0x1fc43aa8bf90f26)) (q (w 0x274c53186090a52 0x2104328868909fe 0xe942e98849101a 0x19b227fc84f1096) (w 0xbc427f465d9342 0x20f42bb8bf305e3 0x212c42183a507ee 0x21545fb884717fe)))) (q (q (q (w 0x18c40568be30cba 0x1894429862f108a 0x2f8a07bc0f70736 0x106a27fcb6f1826) (w 0x124c1cd470b874a 0x3dc2f9859117b2 0x3de056862f09fe 0x1a3c60b8bff109d)) (q (w 0x2b4312885301ee 0x2b0433140f78c5a 0x6dc02b81ba8927 0x1cde03f81ac89ff) (w 0x1ce603f8a310359 0x214a39dc4c510a5 0x14b23a2cbd50d1e 0x7340fc452d83a6))) (q (q (w 0x14c60e9853083f3 0x8f2165c1d10595 0x73c11f423d839e 0x90e0e78242847f) (w 0x7fa120c1cf0481 0x74416441ff839a 0xb1e0e882c68593 0x2c623adc1d11291)) (q (w 0x74c56b475f8142 0x1df60e78aae8ec3 0x2d123c5c1d315b1 0x74c297478f8916) (w 0x1e761bc8bca8a5f 0x1832113c1c7044d 0x194c4a0460d8a72 0xf761c683dc8f3f)))))) (q (q (q (q (q (w 0xada114c1c70451 0x72415a42b78392 0x16ae29b85aa856b 0x1182231c38f08c5) (w 0x72c2934461871e 0x14a60e585288a4f 0x2e823d0c3131025 0x27c4a147a38a26)) (q (w 0x204e4f98a00901f 0x27ea481c2c31409 0x2ad457a490d8626 0x24760e88b40922f) (w 0x24f23bdc37b0ef5 0x194c53a493d8392 0x2526282851e9283 0x1c824a7c6591715))) (q (q (w 0x291c49c4721871a 0x205e18988169273 0x29b24b8c5091489 0xdcc50f49b383a6) (w 0x272e1bd89ca9377 0x2e8a4fdc38d1725 0x146439c4a05871e 0x28561ca8a3e8e73)) (q (w 0x234bc6970001 0x1a5400046998d32 0x8635480208003 0x75234ac6d103a9) (w 0x1b540ea46a98da6 0xe4e38a839283ab 0x1a221dfc71b077d 0x1e9434446d18f52)))) (q (q (q (w 0x1aee3cc86ba8d13 0x8235ec7530d79 0x1e4c3aa40218e1e 0x1b563c986d88da7) (w 0x1aa2356c7850d59 0x1e1438946a98f0a 0x1c3e3b9871e8db3 0xe4a000c7730001)) (q (w 0x1d4436643938ee6 0x1a5e3a886968d9b 0x1b3a389c7510e2d 0x1c3436f46cf8e1a) (w 0x1a6638686988dbf 0x3a0e6c1cd001d 0x74c00741d983b2 0x73e0e7800e83a7))) (q (q (w 0x3a0e8c1d1001d 0x206400741d783ae 0x1c563f7800e8e1b 0x3a38bc829001d) (w 0x20c4007471b906a 0x1d463e9800e8e3f 0x3a3a9c837001d 0x1ec40074755905a)) (q (w 0x1e00381e0801f 0x782005c00b03c1 0xe44293400d801a 0x149e1c8852883c3) (w 0x149a0f0c53303c1 0x103458345278a66 0x1dce1ac8a008a53 0x25023bdc5170ef5))))) (q (q (q (q (w 0x144c4a7478586ea 0x1e6620989708f27 0x298a3d2c05d1365 0x2ce407b47a98a2e) (w 0x12b425587128f63 0x1f4e3ab85268957 0x211c59987a705e1 0xf942018405074a)) (q (w 0x21545b788430d16 0x21145f188530b22 0x18942fe883d0cba 0xfdc31885f50c5e) (w 0x15dc42587b10732 0x2b631680f7015a 0x2152178c3d90e15 0x17742ce859f0cba))) (q (q (w 0x2b442685cd0ab6 0xbc62e682f08e17 0x2134385859f1551 0x289439247b1815a) (w 0xf6417884d30fdf 0x1ec442784491086 0x2b442686550866 0x1f540a7834d0a46)) (q (w 0x1ec627484850a0a 0x112440cc2f11085 0x15cc2f748298866 0x20b62e0825f03b6) (w 0x1d6a395c14f0e55 0x1c0e843018602 0x1c2c42748318016 0x20de219844f106b)))) (q (q (q (w 0x2066219843f1031 0x77c4a0c05d0481 0x1e3c3118341067e 0x95c120494f9342) (w 0x3ac4b8c3450682 0x244c2f049b38012 0x1bc634b86f09403 0x213a50fc2a90019)) (q (w 0x1d16206844f0e8a 0x752518c3df0379 0x16942d182010956 0x198c332800b0c16) (w 0x1641a1834706aa 0x3fc01580b10942 0x213c0db81b908ae 0x1dd4269870b0282))) (q (q (w 0x288c51289e71386 0xe9417887250e4e 0x2104424884307b2 0x18944298845101a) (w 0x211c32a862f16f2 0x168e21980ad109a 0x5c448183f517a5 0x168c3af81bb0372)) (q (w 0xe6c056873f0e86 0x20d22d1c2c5057e 0x2b442684331052 0x211c3128853108a) (w 0x1d0c385c62f16f2 0x241c344877512de 0x18143d8883f0b46 0x140c240848b10aa))))))))) (q (q (q (q (q (q (q (q (w 0x212c2e6852d09d2 0xe6c3128853108a 0x211c32a862f16f2 0x67239fc0ad109a) (w 0x168a3afc35702be 0xdcc41f884709e2 0x21522d1c631107a 0x1d7c3ea85a31642)) (q (w 0x122423f84870c0a 0xdcc28f87f1107e 0x2b4296884b06f6 0x1cfc1cd8631107a) (w 0x1c2c25f851c8b47 0x1a243ba896f17b6 0x173439f85a3120e 0x18bc5bc839b1096))) (q (q (w 0x2b442688470caa 0xabc22d86048b47 0x28941ec832f09aa 0x1cb439288430d4a) (w 0x18bc42288290892 0x1f540a787430caa 0xd1c1ac836b107e 0x213c4d086110ce2)) (q (w 0x19ec345868f10aa 0x21344238b790b46 0x18bc056852d1096 0x168e1cd862510a6) (w 0x2c52385c8ff0c8d 0x119c0568b95097e 0x168e2d1839b09ea 0xe143a383070e15)))) (q (q (q (w 0x1c2e0a0833709a6 0x1d425089dd0841 0x1cfe0db81b901fe 0x1cfc385894f0c09) (w 0x20fc2548a0908de 0xdec1b98b530fe2 0x18c441e85cd0a5a 0x13a432a8b790732)) (q (w 0x1044599884f0ab6 0x211c1ec862510a6 0x210c1d280ad109a 0x168c2058405037a) (w 0x1c2e425862f108a 0x7bc21b80491409 0x177421084d3099e 0x1dd44b7874b0a86))) (q (q (w 0x241c34489271652 0xf641d2870b133a 0x213c421859f0ab6 0x102c59981bd10aa) (w 0x13a420884051342 0x212c2e6880d1092 0x214c4228631107a 0x2de42d183f70c4a)) (q (w 0x213442386550c5e 0xbdc2a1470b815a 0xe944e18b290942 0x213c42187270ab6) (w 0x12a4227843f1032 0x20f42e68b530a42 0x25bc40c852085ef 0x173438582f70d12))))) (q (q (q (q (w 0x214c42286311096 0x18bc5bc85a30c4a 0x2b442688470caa 0x1c2e2dc8b3285ef) (w 0x1a2c3478855109e 0x168c31288530e8a 0x20f43ce894c8e7f 0x193c48988368e8b)) (q (w 0x137c5b788550bea 0x1734201843f15fa 0x214c31780ad109a 0x18c427b87450c4a) (w 0x1cfc17b84f70a42 0x6b2056c84b0b46 0x5040dc42f7945e 0x1fc239fc0750b47))) (q (q (w 0x2d3c26980750b46 0x249c4b7874b083a 0xf642e786550d12 0x10a402d83f48e8b) (w 0x97c2e04747885e 0x16fa3afc5e90bde 0x30243cec67104c6 0x19944c584d28f63)) (q (w 0x20361a684f1029e 0x20661d3839f1521 0x5740dc80530335 0x20a61b3838680a7) (w 0x2e3241ac4f1169d 0x16412048378a12 0xd041a283551207 0x1a6439a494f8372)))) (q (q (q (w 0x340038a549447 0xe7c5024a3f8016 0x298e01189d6948b 0x60217bc2f70839) (w 0x10ec17b4a6d800a 0x167c5e442f780fe 0x29ae426884f14d6 0x306253ac3590ce5)) (q (w 0x167c5004a91860e 0x2aa620184de9403 0x6aa056c62d0159 0xe1a557c9270d46) (w 0x1ce255ac283068e 0x16746064ad7837e 0x2b6e1418be695b3 0x16c00183b7085d))) (q (q (w 0x164257ec3f515eb 0x9642e14b078b3a 0x2c6601681cc9613 0x27ee1d3839f13f5) (w 0x1dbe2d587130edd 0x2652596c0950375 0x178a2d4c5a90b4e 0xc1c31f83890506)) (q (w 0xe1412d82ac9673 0x2ce43234b418712 0x1e1c32087750f0e 0xa941aa83869673) (w 0x2e2e48985dc968b 0x185c3cec79d0cd9 0x116c1ea84de8c2f 0x2e4e0568850971f)))))) (q (q (q (q (q (w 0x2e860a484f109a1 0x19ca5d1c3110559 0xbac30f4bb185d6 0x2f061898384976b) (w 0x2f260db812d0335 0xe2412d82130559 0x2f2e4eb8313070a 0x2ed63368bb50ce5)) (q (w 0x11825e9c4050b21 0xf645c84b119622 0x12145b44b918b9e 0xe1a5eacbb516d3) (w 0xaac1c34bd786d6 0xc6c18b8a3e97b3 0xf141e085e897b7 0x17b41e585ea97bf))) (q (q (w 0x2fce15585ee97cb 0x18325fcc52b0b21 0xb5e320864705ae 0x3de1cd846701ed) (w 0x2ff62d883e50b21 0x1602602c3630015 0x1392604c3ff07f2 0x187a607c17907de)) (q (w 0xd7c1204c1185c2 0xd641a14c13868a 0x30661cb8622982f 0x14ac5fc84051819) (w 0x307616e82ca9837 0x252a60fc3450686 0xd0a610c3c9079e 0x3ac2384c2382ce)))) (q (q (q (w 0xf945fb8c2589ca 0x1482613c39909ee 0x2c8c1c34c29966a 0x30ae5b280ac9647) (w 0x274e42583a513a5 0x254a616c3c30a45 0x2b4617c397166a 0x130c0564c3190a2)) (q (w 0x26ca61ac5231867 0x30ac42849b381da 0x30de1d284a09857 0x2c8a61acc3510a1) (w 0x2134535859f068e 0x29ae3448a69109e 0x2ce43ab83fb0955 0x156c293841b0bba))) (q (q (w 0x18b442589d3074a 0x30d42198a6b0aee 0x215442988411092 0x249c4bb8907108a) (w 0x213c2e4868914d2 0x30ac27488511862 0x4f4520813e9093 0x2b5c3f84a41870a)) (q (w 0xd0a535c14102ea 0x2902591c3550462 0x29ac5918bdb97b6 0x10cc22a83cd0f66) (w 0x2d9427d87d50a46 0x18b442583a50986 0x193c426867d108a 0x19444238653107e))))) (q (q (q (q (w 0x21544248851015a 0x10d42d385dc8f67 0x30a4257851e9093 0x30ae2298b9294d7) (w 0x30c65c984b512e9 0x30e61ca85670ebd 0x1ece3d9862f10a1 0x139261dcc2112e9)) (q (w 0x11c400480eb07e6 0x3fc61b4c3d972a 0x1fc431681b71096 0x28942698b4f0282) (w 0xf644ce8bc31386 0x211442686550b9e 0x25d46188c3b0952 0x211c28587d509d2))) (q (q (w 0x21440568b6509f2 0x1db42d647f18f66 0x149c20d86d307ae 0x196c42989d3074a) (w 0x212c42785c90f66 0x16b431788448b5b 0x156c2ee85e304a2 0x10cc3a2862d1096)) (q (w 0x1f5427488530a46 0x2d9427c88470a16 0x25bc3d98851015a 0x213c2e4868914d2) (w 0x214405684c30fe2 0x23fc3b4866e84a3 0x178c15687790b6e 0xe1414183070422)))) (q (q (q (w 0x212c2ad8b47070e 0xe5421984550c5a 0x2b45b284f9072e 0x21344a9884f0b92) (w 0x94432c8655107e 0x2d9427c884710a6 0x1fc43d98851015a 0x4fc06e80fc84a3)) (q (w 0xaac1c440dd827a 0x166c2088b088b5b 0x1b6c11347458b22 0xc7c52046db8d52) (w 0x1db603a81b88ed3 0xe6a3bcc45b09bd 0xe22258c4b90962 0x102c47847b3863e))) (q (q (w 0x16c42f447d5890a 0x212e61284de8fe3 0xcfc1a180e90595 0x17741ea8b06909b) (w 0x1886175862091e3 0x252a4e9c3971725 0x2cd43f84b07966a 0x2c260a081b68fe3)) (q (w 0x19925a3c40b0735 0x1c442934b4f89d2 0x30962dd866e8e23 0x944618c62510a1) (w 0x10a41e181bc84a3 0x30fe23f8914986f 0x8f2620c3df1095 0x16dc3374c4384b2))))))) (q (q (q (q (q (q (w 0x122c2418914988b 0x185e30b839a988f 0x31261cd85b51769 0x30fa625c0590859) (w 0x7a42a04c3f890a 0x42c0d7455f8abe 0xc5618a8384989b 0x2cba627c31f0709)) (q (w 0x1d2c2694c51880a 0x5dc2734c53924e 0xf842214c5588d6 0x315e20385e88887) (w 0x2ae262cc3e10851 0xe545f04ab98882 0x30845b4839a97c3 0x17c0dc4c5b8b5e))) (q (q (w 0x1e8a62fc43118bb 0x101c4164c618216 0x318e16e82c6905b 0x1d7a632c263070d) (w 0x20b45994c6798ae 0x31a62b48b9c905b 0x138a635c2c50689 0x119c3388605066e)) (q (w 0x1c4c3c04c6d8c22 0x31be05f80428f03 0x31c61cc85b91769 0x16fa0fcc20b03f1) (w 0x4740db4c738732 0x31de5d2852298eb 0x30d24c2c9850661 0x94442189d302fe)))) (q (q (q (w 0x210e4d08c4884a3 0xe541e18c210e8d 0x30d627c85209843 0x2154291868b0e75) (w 0x1a344278c2b04a2 0x268239dc25110aa 0x215629185210982 0x213c3478c3110a5)) (q (w 0xf3c5c9425184a2 0x17a42dc8ba490a7 0x184c337485390a6 0x1cec42985229727) (w 0x9461288c2b04a2 0x12f239dc6a50661 0x13e428f4853887e 0x30c612f866e9857))) (q (q (w 0x31261528c650bd5 0x16a263cc2e70cdd 0x4ea63dc60b0c12 0x53c2684c7d85d2) (w 0x32060ad89d098ff 0x194442b817510bd 0x172c4b44c838ca6 0x8dc1a24c858b92)) (q (w 0x3226295859a990f 0x1992645c29d04fd 0x87413e4c8d869a 0x15842b185a8991f) (w 0x2c9e2e28b268b53 0xd12640c15d1901 0x194c42b4c918476 0x2c963278b249927))))) (q (q (q (q (w 0x32560a881530d31 0xe6a5fdc65917f5 0xd1264bc5090a0a 0x274264cc34305ba) (w 0x19ca64dc00d0016 0x18b44344c9d8a06 0x7e2650c863193f 0x28f20fcc02d04ee)) (q (w 0xa7c13d4ca38e86 0x216c2618ca2994b 0x17b2651c8650b9e 0x1c64d4ca7853e) (w 0x152e2a5827a9953 0xa6c2f7820f04f5 0x163430282c11936 0x189459985b30b12))) (q (q (w 0xe6c4e8848708fe 0x10bc1f083ed0152 0x328c43484c30852 0x175441e85d310b6) (w 0xb06434862d10c6 0xb0443385c71941 0x326e04b827e8583 0x1724433844f0581)) (q (w 0x8dc1a14ca3974a 0x216c5ab82c09957 0x179413e42c19946 0x20f2651c237142e) (w 0xa5c13e4cad8b96 0x17142248866995f 0x32ce05184309963 0xa0265ac4490859)))) (q (q (q (w 0x19c265bcaf303fe 0x16c46534cb985ba 0x1754433883d0882 0x329e64f88630b8e) (w 0xa0265dc58d0501 0xd465d4cbd806a 0x6f459983b7084e 0xb0425e84b30892)) (q (w 0x175441e85c710ce 0x329c434862d10c6 0x12145954ca78986 0x139407584de9657) (w 0xa7c2a485ee9977 0x219c2e8883d0582 0x21942e688630b8a 0x32c44324cbf994e))) (q (q (w 0x17aa653ccbf194e 0x20f42a48cb1853e 0x218c2e488670bae 0xb04653885b0ba6) (w 0xb042d88ba48583 0x173c2e4886510ce 0x18e2160cca710b6 0xfd2653c52d0c0a)) (q (w 0x5b44e84cbf8806 0x101c1f84cc182e2 0xb5a661c59b0b26 0x112c29042d78f02) (w 0x331618d83888f03 0xc5c1c24cc7854e 0x20a2665c3631993 0xb141a048298546)))))) (q (q (q (q (q (w 0x10bc2028b36999b 0xd8c1c24b37885a 0xd9c1b18ca8999f 0x6f4314857299a3) (w 0x7fa669c549078a 0x97c3394cd58aaa 0x83c0ff4cd784b6 0x2fe4295874e99b3)) (q (w 0x336e0f9827a8e9f 0x33761aa83531951 0x337e1a180e9067d 0x66c0ce826100e1) (w 0x338e0a7878499c3 0x3396433843b0f69 0x339e18b831b1951 0x33a60a485130359))) (q (q (w 0x33ae2fa84830c3d 0xd343c28ac11649 0x7b44848ace9583 0x33b617082ca9213) (w 0x742677c59d0bc1 0x2972678c0e50056 0x9ba679c1db052e 0x1bac1384cf593b2)) (q (w 0x2c9c11289248dd7 0x33de07281d0924b 0x139c2728481168d 0x32fe65f842e968f) (w 0x9245494cf99676 0xa3e14781d48493 0x33ee0e781cd0501 0x23ea62fc0a118bd)))) (q (q (q (w 0xcba47dc6830d0e 0x10442e14ad395a6 0x33fe108838499fb 0x310c2c84d01855a) (w 0x47c0db4c438b36 0x10b41e08b46823f 0xa343db4d038862 0x341e2ce85969a0b)) (q (w 0x1b5434a4d0987aa 0x342e4ec826c8dab 0x14ce1c885331525 0x21ea310c6690c41) (w 0x4744b246698bda 0x304c1a04d0d8242 0x343e10e8d069827 0x3446238848109c9))) (q (q (w 0x2c12689c48108e1 0xf142174b05875a 0xcb268ac4470ebe 0x345e1b982b10692) (w 0x148c68cc50502fd 0x44408a88249a37 0x3ec0bf85229a3b 0x148268fcd1d0276)) (q (w 0x12fc5d2817f0a12 0x31442904d1f9a3e 0x348e07481b69a43 0x6ea2dec5bd0ce5) (w 0x1d0c59b4d258062 0x1e04694c5231a4f 0x25f2695c09b0896 0x347e2878b551a3e))))) (q (q (q (q (w 0x4dc09d81dd1535 0x273c50880df06e2 0x267c68e8b1f036e 0x96c4be8b551a56) (w 0x24224e7c3850712 0x347c4e749098d0e 0xedc50a49cf8a1e 0x2c7c25f8ba50986)) (q (w 0xe2268fcb5512fa 0x18c445f4d2d8506 0x14245d24d2f8a1e 0x34ce4cf8b549a63) (w 0x2ddc69ac62d117d 0x23045bd87891a6f 0x12a432584330892 0x2d54183851f0a42))) (q (q (w 0xa343508d368f13 0x28f42028cd28d43 0x2e9c1e782190736 0x2cdc03a86a116f6) (w 0x192c3ea84851182 0x34ac3df83070952 0x230c3c4897d16aa 0x2c7c412464b9176)) (q (w 0x844156825519be 0xd1c1a68b75070e 0x1f7c3bb89e70cca 0x1414146859f164e) (w 0x10cc224817f16f6 0x1e24274864b0a46 0x19e445d8d331186 0x1efc4dc82650cfe)))) (q (q (q (w 0x192e4be8b551a56 0x1c0c24d84951211 0x143c69b81ed0ab6 0x29a46778592892b) (w 0xbf447d86f9043a 0x108c0f681bb01fe 0x1d84313874516ee 0x2dec14684951182)) (q (w 0x1a1c33c84330892 0x2d5469587bf0d06 0x347a24ac50f12fa 0x148c28788bf0c5a) (w 0x148224ac307092a 0x19fe28f849b96ae 0x267c5aa89b9092a 0x143c5aa8d2f0c96))) (q (q (w 0x214c2904495939e 0xfb4349464b8a3e 0xf141db46a18006 0x12141e183e28e07) (w 0x10bc2918521085a 0x28462e43e38892 0x1a823c4cb5512fa 0x2dd456088bb1a6a)) (q (w 0x13a40dc81411422 0x230c00186790a3e 0x2841f18b7b133e 0x2d5421f8ba512fa) (w 0x2842878789085a 0xf8e5aa897d092a 0x1f7c3c4c15d0371 0x25f424a80a107c6)))))))) (q (q (q (q (q (q (q (w 0xa021f1c50f16aa 0x1741db84958aaa 0x6ec68e811518be 0x2de44d489a70372) (w 0x1114287897d07c6 0xcc412455596aa 0x38c2aa842f175a 0x143c4d381bb0372)) (q (w 0x2d541f1897d1352 0x15561ac866e87c7 0x24262c984070b35 0x1eb24d3c43b0e71) (w 0x1eea4e7c081011e 0x273e4e787f900fa 0x1fca59bc43b0bc5 0x29925abc37d06f2))) (q (q (w 0x42c24f4b75811e 0xf9427b84e496ef 0x1fe40a387da975b 0x51c3f24c5d90e2) (w 0x164a677c87b100a 0x42c4e54d1d8b66 0x347e34685dc9397 0x227c46883a50841)) (q (w 0x34ce51487269a5f 0x21fa585cb0b0da1 0x1f2269ac8570c56 0x1c38d4d37853a) (w 0xa4c0034d398016 0xa4c69c4d3b8532 0xa4c4184d3d8532 0x27846734d3f8532)))) (q (q (q (w 0xc4c1bd83770f42 0x2c00389909a83 0x73c0e6827a9a87 0x28fc6a2c00b000e) (w 0xc4c654800d06f2 0xd126a3c3170636 0xdcc4c84d4982ea 0x45404f896d1a97)) (q (w 0x353613281b70372 0x353e08a80a50375 0x217a6a5cd4b13a1 0x352a6a8c87506e6) (w 0x354e6a68d4f02e6 0x354a4bfc97f0fe5 0xc4c6a0897f16ba 0x301e1bc8c069aab))) (q (q (w 0x301c3d083751079 0x17b44334d578626 0x10726acc4330876 0x1a1434084d30fde) (w 0x29bc4324d5b8d0e 0x35646ad83d507b2 0x95c13e807504c6 0x25a43da84f1029e)) (q (w 0xd9c3d087d710da 0x9f404c826506d2 0xd546ab831304ae 0x10ec3344d59870e) (w 0x29bc43c46698866 0x19a46ad83d507b2 0x1edc0db84f10282 0x44440b87d910e2))))) (q (q (q (q (w 0x2646ac8d4b06e6 0x9f403a80ab013e 0x35544bf8d511a9e 0x95c1318d571a82) (w 0xe1c189835506ce 0x205e0068d448cd3 0x2c62334c6691a8d 0x29be13e827b00ae)) (q (w 0x33741aa8379147d 0xdec1bb88569633 0x35160068d429a83 0xdd467382931079) (w 0x337a6a3c31306e6 0x4440b681b504ea 0x27c0e8833c9aab 0x35546a781b904ea))) (q (q (w 0x73c0e8833e867b 0x355419e8d4f02e2 0x2c0068714867b 0x32a41bd833d1a76) (w 0xc6c18b83130526 0x19a46a3890d06fe 0x2d5e5ab8bce867b 0x3f401184c30271)) (q (w 0x4544e981bb015a 0x57c52a833f0596 0x337c5ab834302e2 0x1662056ca3f04aa) (w 0xf541ec88650bfe 0x13c4339886c979f 0x2f3c6ad4d5589d2 0x216c21d83790102)))) (q (q (q (w 0xcfc1658d551586 0x330442f87d7022a 0xd0c0a0817502be 0xa8c43387b519be) (w 0x339c12a825f168a 0xcf45ab80ad06f2 0x19a41bf8d47121a 0x2b618d83170626)) (q (w 0x25fa19ec1710685 0x337c53746699a82 0x1204239490d8686 0x2c38a447389b2) (w 0x1c8c20e4bcf800e 0x350621d83d9164e 0x35025e7c00d179d 0x350634386850cf6))) (q (q (w 0x351e04f80a503b1 0x6ec56180ab03f9 0x3556171833e83fb 0x355e108820d04f5) (w 0x11ba6acc35f1099 0x2c3c30f4d5d8902 0x8ac5788342961f 0x355616d8d549abf)) (q (w 0x3586108820d04f1 0x1c4230ecb0f0c39 0x150c2a2845d0aba 0x1c9c5128b2909a2) (w 0x356c20f83d70e4a 0xe9434386850d02 0x2c3e2d98a5c8e23 0x352a6b1cb350bdd)))))) (q (q (q (q (q (w 0x32a26b2c0a5013e 0x17aa6a1cd4306e6 0x8340ff4d678b5e 0x9f413d80a51ad3) (w 0xa3e389828e9ad7 0x35b634d875903c1 0x6e26b7c3d90835 0xf6420e4d7195f2)) (q (w 0x47e0ad811e9ae7 0x1424290840f033d 0x358402e82429aeb 0x27c0074d618372) (w 0xfca6bbc0a50132 0x1a6bcc4e71712 0xd0a6bdc319063a 0xde442f4d7d82ea))) (q (q (w 0xde44e84847908e 0x1641a14a5594aa 0x14326bfc1710372 0x213a6c0c51f16a6) (w 0x2112427c86706f2 0xd026c1c85d06f2 0x19ba678c1b919e2 0x2044ef4d858c1e)) (q (w 0x1a1c34283a50876 0x361e1d2885a93bf 0x31c066840f00e5 0x295402c8c1e80e7) (w 0x18143128c189b13 0x2e244a7858f01ee 0x39c1628c5518d6 0x1045ed40f7836e)))) (q (q (q (w 0x120427b839b174a 0x295402d84e51802 0xd4c51f885101ee 0x6dc0dc802b06aa) (w 0x35fc67840f796ae 0xd143008c0097b7 0x2402c805b1b12 0x2d5c0db81b90056)) (q (w 0x39c58e894e8c03 0x18044e88cf70162 0xde466e8389054e 0xac5ed835901ee) (w 0x2b45ab81b70372 0x18061a98b1881ef 0x2952522c3a71489 0x2d5c0db8b570222))) (q (q (w 0x4540db8b569633 0x25745ab4c1996ae 0x3626520851e99e3 0x218c67889df0952) (w 0x216c1a282cb0c5a 0x3fc004883d0f6a 0x28402c884f0426 0x180415482a70372)) (q (w 0x2c64056838906a6 0xb2a4efcb571832 0x274c6c083451866 0x6e402c89df06f2) (w 0x2c6400480f716ae 0xd4c1ac83571832 0x2d5c0db80ad070a 0x20445028aa481ef))))) (q (q (q (q (w 0x216c1eb83db10c2 0x29a468385e093bf 0x277c26887491633 0x1a1c34286810cf6) (w 0xe241418d4110ca 0x1ed421d8d5b07aa 0x6ec03a885b109e 0x18cc43149df96ae)) (q (w 0xe861cf83a11b06 0x1c944f38d070cc9 0xf544ef83a1083e 0x350421d88651ab6) (w 0x1f5c3da885b09e2 0x1a1c34286810cf6 0x1d442783890506 0x4da1d0cb570376))) (q (q (w 0xe841bc89d301fa 0x444238b571586 0x1ed21d0c3891406 0x4541d048478102) (w 0xe2410982a9054e 0x29540af8141015a 0x2d5c0ba817102da 0xce41a98359068e)) (q (w 0x4da07bc60101ee 0x45401f813d152e 0x2b407b8384807f 0xe861a9838481ef) (w 0x18061ed83d71409 0x8dc427c4110b7d 0x35544efc6710cde 0x27ac1c44a0385ce)))) (q (q (q (w 0x34ea4f5c0ad070a 0x3dc05683890742 0x2a5e056838894ab 0xa6414983a1179d) (w 0x2d5e07b80ad152e 0xc845ab837b13d5 0x4da4f5c0f704ca 0x5c40dc4b578426)) (q (w 0x6d260cc0f719f6 0x306660c816d0222 0x27c13a81d10689 0x282c4b54c338712) (w 0x1c7c66187551a82 0xe24141829f04ea 0x207461981751422 0x2b41328d7703a6))) (q (q (w 0x3dc055809f00ea 0x9fa07bcc191412 0x3dc4f5496b841a 0x8dc66140f794aa) (w 0xd4c6aa838493d7 0x295611b859a9417 0x205a60cc62d194d 0x30ce1aa83531aae)) (q (w 0x2b7e0048adf1af1 0x329e1ca83970a19 0xc741c44cf196ca 0x8dc316852c9b17) (w 0x33340758cdf0c0a 0x36362cf8802999b 0x213e337884f0ce1 0x363e13d823714ed))))))) (q (q (q (q (q (q (w 0xe1a6c8c43317dd 0x280c1c24d9386b2 0x13646ae4a0386a6 0x365e302862f1b2b) (w 0x326a6ccc1f704fd 0x24c38a4c9b83e2 0x11541cd4d9b812e 0xc413f4d9d88a2)) (q (w 0x8bc68e4d9f8056 0x36862e585e29a3b 0x202c328869d0ff9 0x1641214da39342) (w 0x76c6ab8da584fe 0x177a6d3c211041a 0x17ec55f4da98ab6 0x12744ee841a8bf7))) (q (q (w 0x36b61ac83829b57 0x30e61cb8b351871 0x2ec62d78bb115a9 0x17aa6d7c9a10ce5) (w 0x196463f4db18aca 0x36ce59a851c98ff 0x134a6dac3d90ff9 0x167c5c54db787b2)) (q (w 0x8942c14b8b8d1a 0x36ee4bc82709b73 0x18326dec6530d11 0xfa4216460d8f06) (w 0x112c04e842c8f07 0x1fd4329880a9b7f 0xdd40a78c529b83 0x370e056813a98a7)))) (q (q (q (w 0x2ef22bac3cb0ae9 0xe6422c4dc58532 0x5cc0e64dc7872e 0xda41c141cd82de) (w 0x98c40b4dc98526 0x373602c827a9b97 0xa746e7c3cd0085 0x147c1c48a410532)) (q (w 0x37460568d4f0a46 0xe6c6e9c3cd0a45 0x20f44e98b5313ae 0xdcc1ba84a91ba2) (w 0x374e6e9804293a7 0xba46e1813f0236 0xa64149829d179e 0x12a405683850712))) (q (q (w 0x274c523837712fe 0x373413f497f8642 0x112422b89ce93a7 0x370e3168806948f) (w 0x373610a820f04fd 0x23ca68ac3951a29 0x1d526eac39507ea 0xc646bd800b001a)) (q (w 0x8d467b4d7b863a 0x2f1a6ebc3410686 0xa946544dd9863e 0x8742cb4ddb8552) (w 0xa8c1538ca89bbb 0x378627d894c9bbf 0x148a6f1c4af02fd 0x37741374de58966))))) (q (q (q (q (w 0x37a601280429bcf 0x37ae59a8d9d0559 0x274249bc5d1126d 0xf8a6f6c111022a) (w 0x97c29443e38922 0x188624586208a53 0x3432239c0eb08e5 0xc4c6734125824a)) (q (w 0x335601a8cd499cf 0x302a686c1171bd9 0x144c5fd4c0b8c22 0x2c9e3468b2697f7) (w 0x345a418c00d1061 0x1a345924d178ca6 0x2dde28b8b76964b 0x19a26f6c1151659))) (q (q (w 0x346a14d659aca 0xbc628882f09a87 0x1caa5d0c5131741 0x146439b472b8ca2) (w 0x20d628888348e6f 0x24d2424c5c91091 0xf2461049358a26 0x313628b8c4c9843)) (q (w 0x2cda299c1cb0a65 0x195c6dc4b378b92 0x28561cc8a149b73 0x2c425c2c6811709) (w 0x194c4064b11871e 0x2b063468ac0901b 0x2c3a501c1df1405 0x77401f4b0f83b6)))) (q (q (q (w 0x2b7e0b78ade807f 0x2e42518c3951461 0x146417b4b918caa 0x16a629a85a885ef) (w 0x31ea27ec4fd18d9 0x17145c54c6d8a6e 0x31ee28a8daa9717 0x2492629c65918a5)) (q (w 0x1a3c59c49258ba2 0x2cc00180b49673 0x2d63288ba08167 0x24d2424c68d1091) (w 0xdec626493586ee 0x31361628ccc9743 0x349a666c5d11b71 0x1401f4dab8faa))) (q (q (w 0x2e462888b90807f 0x33e217bc5c905ed 0x193c5c54cf98156 0x249634689249717) (w 0x188a6dcc2590b7d 0x30426f7c35906a6 0x136c1fa4c118bee 0xfa46df43f580be)) (q (w 0x37ce2ad8b389be3 0x6c00086b9021d 0xf6c1ec84c90e22 0xddc0a0816f10be) (w 0xdcc430881110b2 0x270c24e84a101a2 0xe94342841f0e4e 0x21ac0db868712fe)))))) (q (q (q (q (q (w 0x270c25080ff0c4a 0xe94342841f0e4e 0x25fc434862d10c6 0x61b98aa50d0e) (w 0xefc01c80ad026d 0x35aa00dc97f0aba 0xa7c6b383890486 0xb5c2ac855b10ce)) (q (w 0x13bc43689a50036 0x356c22e84e909e2 0x37c0b787d710be 0x3fc0db81411902) (w 0xe944e18c7b0942 0x1074431886b0e4e 0x2a94000862d0c4a 0x1a1c342867b10d2))) (q (q (w 0x1e1c430885912fe 0x2946b2896900ea 0x19a41ba883d013e 0x219a000c32106e6) (w 0xc413f829f1be6 0x245c435805d1a96 0x1a14316862510c6 0xdcc1ba883d12fe)) (q (w 0x19a40dd81b901c6 0xdcc43480010642 0x6e63c83848003 0x13c442d89fb09a5) (w 0x50462f845d08be 0x354c6a6839d10be 0x3434088849f0942 0x1f5c09b886d01fe)))) (q (q (q (w 0xd8c174836510ba 0xe1425b84c30086 0x350c0568dd11a9e 0x1a0414e82930532) (w 0xdd441e897f0d0e 0x27241b988611022 0xc8433480011302 0xc5364001952e)) (q (w 0x148c6d585208073 0x339216bc433021f 0x2a5c1dfc29d053e 0xdd441e82d710b6) (w 0x336216bc00106e6 0x372a277c0350a9a 0x2cfc2f685ef0432 0x10ec4338389070e))) (q (q (w 0x25a404c83bf0f6a 0x20f4000843305ae 0xdcc1ba83210cd2 0xb5e1ca85c08003) (w 0x149a1b9c3a50a85 0xc3c51f454d8eb2 0x45c0dd45c18622 0x22941d288d68d73)) (q (w 0x29b612b83868e23 0x98c12b84bb19e5 0xb5e16b85728977 0x29ba63cc0610d25) (w 0xe9440e4c7b80ba 0x3fc08e81250942 0x3206274875c824b 0x339646b855b11d5))))) (q (q (q (q (w 0x164c2c880610479 0x18412a823c9a97 0xe12510ca2117f2 0x84c4eb45c18b82) (w 0x354e31888509a9b 0x21d1c3a31409 0x33ea1bac3751aa6 0x354e0dd811d0242)) (q (w 0x4840074d5b8156 0x20726b2c1bb16b6 0x356c0dd8b5b0242 0x6e41818af69b97) (w 0xdd4000809f0376 0x359421d8dca8607 0x359621d87c895ef 0x3a46e5c30f0609))) (q (q (w 0x374608e8c75001a 0x29413b8d65103a 0x43188d5b15ee 0xa64149829d0606) (w 0x6ea181ca9706ea 0x28c38a4af78132 0x18c440347158152 0xddc18180011ab7)) (q (w 0x35960548aac8607 0x356a6f9c3650709 0x354a6fac00106ee 0x170a6a9c2750472) (w 0x354c2e1c5931212 0x156c4734d538f16 0x156c46e4df791a6 0x2c9c6a98df9919e)))) (q (q (q (w 0x1a1433d85e319ca 0x17641ba8a970506 0x18ac31a8df50606 0x4941824ce58002) (w 0x27c05280ab04ee 0x2a5c000897f0d0e 0x474182412586ea 0x29413b81250e2e)) (q (w 0x1dd44e486b9013e 0xe141b282dd19ca 0x18d46fa8375152e 0x33ea35cc1df0002) (w 0x34ec0058ce5801a 0x2ce26a9c2930532 0x1d4c092855b1392 0x20c40068d530e2e))) (w 0x25fc3428d3b0016 0x18ac31a8df50606 0xa6414986b90002 0x92ca9706ea))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12214329403),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(13,139104060145845),(16,130868802688602808906743815),(28,981886983818403975),(31,828755250840305799),(41,990879339733221515),(57,53199082445646305766228104),(86,1515583),(89,927837191354318991),(90,12765709898993713274909),(100,936828446616682631),(110,7969948304130679472264),(123,12550848575),(135,13960339598),(143,118208171581587),(146,101162653573179),(170,102816283861146),(180,707150362641645626),(190,981886983952629915),(191,14228791503),(222,8486466158589753508040),(230,986380138286637190),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,14905419600110310195234),(235,95117554827398),(236,99515601338502),(240,23757373539),(252,100067437764751),(253,1035927981531660455),(254,8486434611399444652182),(255,1035927981128999046),(275,10994736874783114616842),(276,10994736881380184383498),(278,792729753295634571),(286,837765199746654346),(287,1053944579064430763),(288,1053937981860438154),(289,1053944578930204810),(292,16616688737389691836617105506075492358),(296,95663820357678),(327,153824246902122092289668271055942659096593),(346,1378131176279400466),(347,1378133375302656018),(352,119309226336310),(355,837769598330101906),(356,1089973376620331187),(357,1089971177462849682),(363,623996741945458426917663637672),(374,102816283877533),(376,100949254004974105169363023),(379,279798327893830694733579763729),(384,837771247530205330),(394,16711647415),(409,2596450519885927753596099096821786),(410,14765654105),(414,846779545692659851),(441,108202919607636519172038694),(442,11677458491),(457,14794739153262386675778),(464,12550865077),(465,17115838912022541379696567684838801414),(479,6715412076177025261622),(494,12175328513094859710474),(497,14630510679),(506,1053963822531436699),(545,1058459725644046478),(560,1522263958689046546),(561,1522266157712302098),(569,133055739748507),(583,108203325476542386793103430),(585,95207631224151948569313340),(586,1040440927074992270),(589,14765727951),(597,122408203798455938494070850),(600,136903762043084),(601,14564384972),(605,74962292998031483535220909),(606,16711885004),(631,128106460790951),(633,247616118703174372530829410332),(638,9335147000265996673211),(639,10671538315),(659,23757406307),(660,130307833077937),(662,15705358563),(663,1859799),(664,16242262243),(665,29922832695026112912244742),(670,20771479611374824904953459109236260881),(677,1049465718582927530),(678,27381284963),(681,133056142303399),(682,139104597409979),(687,108203325463027739284398121),(698,1117024664621293736),(721,10671472667),(724,2535600816102142132265419658395682),(725,13429734148749316948012),(726,16174743697),(734,1139531665762648237),(736,846777346937946158),(737,9298240006267967209642),(765,134705611301043),(768,2028466291749516073564784185065478),(774,1837536825540509748),(779,76473745650166570851860680),(782,9150688575525389566132),(784,134706416558269),(805,16711909583),(814,139104597409992),(815,2596457951153752797660602337820734),(820,102266796490815),(831,1802447),(836,15643415502335595233342),(840,14351864145614343323654),(841,8486466158039661658246),(842,14315123789751604543522),(843,14942159955973048975366),(844,15089733908562725388294),(845,15089887040847405711394),(846,14832853192),(847,15532964688485360787494),(848,8671005660219421343883),(849,3514655),(850,3547451),(851,2744635),(852,14647165183078376472610),(854,3252489),(857,3514641),(858,3252501),(859,247613398103517356856889745426),(861,3416349),(862,3514653),(866,12617908281),(867,111228886720091576758763568),(870,3318049),(871,3350817),(872,15938563407514948059198),(873,3187043),(874,11031603344631304355874),(875,96217939001483),(876,14647165200672710262850),(877,2150183021712667094620374800023562),(879,3350827),(880,124825649438156246720233486),(883,11179303436497883742270),(885,21269940117222110271070761202089246734),(886,3186995),(888,11326598117525976858630),(889,3383607),(891,93695551328666912121307183),(894,3547447),(896,2231322579062277784232364159057942),(897,1049465171377447046),(901,76473708761179823231574216),(902,80273610948675),(903,3285323),(904,9298194954321929101383),(905,14942313105852063088706),(906,7637740263321761865758),(907,1035908187906162790),(908,15052993570294320398402),(909,133050705985670),(911,1080944184179867760),(912,262466865186225991416331452422),(913,3023183),(916,2596450519885927888721682251628570),(917,94905288935628472513347613),(921,3187027),(923,86441110967250403264249873),(924,2231263150686837168278198202613777),(925,130870721258093759498108954),(927,10670530575),(929,1745104),(930,9298240006267967611082),(931,8634058125577939419334),(933,3514715),(935,76171292834334579537576138),(936,702641815480746012),(937,1116972981198831736),(938,1053922586415644778),(941,837771247731761298),(942,1802321),(943,9298244509318241714380),(944,2040035),(947,3416427),(948,136904030486664),(950,10671570959),(951,2271899778577775247328590166507564),(953,139100771786924),(956,120960977551443),(957,10551929453568162258970),(958,1053944579265749130),(960,14765645969),(961,1058466322915647630),(962,94905289007684416478355482),(964,87421711663243),(965,1859767),(966,3514711),(967,136355885326525),(969,27808651491856696322809878),(971,1540153),(972,66800715536541482602315915),(974,9335151511563212128460),(975,14020088512500382261301),(976,103916264439862),(977,10551947470165694996502),(978,1090000867430719627),(979,1802329),(980,316949526353235657380768178207),(984,76473561182725833756418252),(985,2039984),(1001,27112849507),(1002,14832836817),(1015,2842959),(1016,1085496718383546573),(1030,316950432973840415854866948125),(1031,1058442130840871051),(1033,102816753746044),(1035,810744701695393960),(1036,16617114724944771795730637837180223498),(1038,927821796849270862),(1040,64684431147823790921138262),(1042,981864992377716826),(1044,11611119761),(1046,623996742093032377856596467912),(1048,98968060395688),(1050,104576695564619044209549341),(1051,13758603409),(1053,1135006073687965820),(1057,9335169527061300281544),(1059,6715263404610951700495),(1060,13577366650333038239821),(1061,8929215044004330766538),(1062,8929070911221921120426),(1063,9335151511563211866284),(1065,136903761993935),(1066,16980582608),(1142,126457662546031),(1143,1612349146718330915),(1144,7464508634271310528418447090122827),(1145,113813011112078),(1146,131956831797359),(1147,747749031476021552104815714321),(1148,3383655),(1149,235225534455054903770786086934),(1150,2941231),(1151,3449209),(1152,3383599),(1153,1053937981860438159),(1154,8486484160886587252763),(1155,15237587132713985097790),(1156,129207784546474),(1157,2596450523211285630467598665105464),(1158,846779546095444138),(1159,3383611),(1160,3481959),(1161,13614273654227544555582),(1162,1058466873409683663),(1163,8486322025257252348046),(1164,119311240405195),(1165,896313094615187591),(1166,102266796662930),(1167,3547423),(1168,1058448728514674830),(1169,747749032988717620942231429162),(1170,2535581007247054731934273276076046),(1171,15790989454925271646270),(1172,10589007626139178090558),(1173,2482463),(1174,8670739917045080899614),(1175,10671472775),(1176,128657491705979),(1177,131956831281259),(1178,10551947470165694996494),(1179,91277847263391892245962766),(1180,6125748266591521449312779784929294),(1181,1094477525801844870),(1182,30225137972940911122120722),(1183,1135043461982617785),(1184,1053937981860438171),(1185,1058442130840731787),(1186,1062978716085379211),(1187,91579599102934788543299598),(1188,14497259677),(1189,1139543212648366288),(1190,14765744282),(1191,8633918497494601556122),(1192,16711319688),(1193,1704137),(1194,16174743727),(1195,16175005903),(1196,14429708430),(1197,14429708442),(1198,87421509877814),(1199,7895994680903249608782),(1200,788217356299714638),(1201,113811198828698),(1202,963850593868234838),(1203,118208171507848),(1204,6715330993791345016878),(1205,833262699832221838),(1206,55011991514685236757053486),(1207,3481935),(1208,8633918497494601515146),(1209,136905574121656),(1210,16175005897),(1211,3514703),(1212,2744623),(1213,3449143),(1214,119861130018911),(1216,3383643),(1217,1135026965348048954),(1218,104878816136379232241926170),(1219,3416379),(1220,2580767),(1221,3121499),(1222,1135026967227105375),(1223,1134987379708313724),(1224,837749804301860922),(1225,1135009373028253852),(1226,2028448957264014187371642338213922),(1227,116562259992780),(1228,16980312271),(1229,121510733422799),(1230,15495841549745918820414),(1231,2072783),(1232,16980353224),(1233,138554573168849),(1234,16980345005),(1235,2292184655900149302366533903925265),(1236,119861129502799),(1237,139102582915150),(1238,139102582988891),(1239,16980336794),(1240,3481903),(1241,1053958323832209555),(1242,11437814525719537303574),(1243,117661569892447),(1244,981902378725531702),(1245,302075505649890532680580415510),(1246,10588710351726105116694),(1247,10588710352276196474902),(1248,1139531116812337362),(1249,3449175),(1250,2810143),(1251,1906764406486890646808698917437462),(1252,3383639),(1253,232759023588511171590498803726),(1254,626472622208433566263493066932),(1255,927828394320977935),(1256,819735405792378934),(1257,96768768655499),(1258,2596450519885927753590051581509646),(1259,12282224776),(1260,3547439),(1261,1058466323049431179),(1262,2810191),(1263,626471413208682846405227020459),(1264,12617900205),(1265,16979976365),(1266,139103053766856),(1267,3416445),(1268,7896057741189812011054),(1269,71032730812578761746538634),(1270,113810125045899),(1271,113812004135051),(1272,100063880265782),(1273,103916399698044),(1274,1135006074023149614),(1275,932341891634380959),(1276,139100771729562),(1277,2028466291749552967052931537059858),(1278,963869287847886934),(1279,14315123807345938333762),(1280,21270183535850636224066439779113746480),(1281,1139542659670909103),(1282,2028466291749516060052333485178886),(1283,10671571091),(1284,12550660243),(1285,12550840490),(1286,986391133402873998),(1287,716150965162065966),(1288,842260551895662682),(1289,788217356300238987),(1290,13893214406),(1291,1062978718233223343),(1292,932341340804694166),(1293,132503769120943),(1294,2580791),(1295,1085466478122467475),(1296,73450951463264431780536494),(1297,12507189738243388162054),(1298,3416411),(1299,1134993976173994014),(1300,15532653963203970646054),(1301,1135022013384884302),(1302,139104395960529),(1303,2744607),(1304,8486488679886492393677),(1305,2941271),(1306,113813212225695),(1307,16174776493),(1308,16980517037),(1309,121508719665298),(1310,954877484105007302),(1311,810743601982406702),(1312,121510531891336),(1313,990912328639307915),(1314,2028466291749516073565333873770506),(1315,1085482419764977679),(1316,954867036932235413),(1317,1080992564033478686),(1318,1040432130981970062),(1319,1035941174596984862),(1320,1053955573106466846),(1321,108203325476542386792874022),(1322,1058470170803527855),(1323,121508115734677),(1324,1035945575864721494),(1325,2231297803637913398598737577820174),(1326,9150670557827942449320),(1327,131957099716711),(1328,8486340030308973068315),(1329,100615985422471),(1330,2596450519885927753581254414614542),(1331,132505715417264),(1332,3481969),(1333,16175038679),(1334,11812577451),(1335,792729753094414482),(1336,1135039063399211180),(1337,1040445877024571527),(1338,139104060407995),(1339,9298244509318241452204),(1340,76171219020309195453202601),(1341,11476918411),(1342,8486484158686758821927),(1343,103366643761203),(1344,9298010295746184970396),(1345,15200693644016407478328),(1346,16107044950),(1347,835670),(1348,14362132566),(1349,102816753819802),(1350,7896039728446677811286),(1351,93998041037982652673867790),(1352,11811659833),(1353,2028404384168011861222355525255174),(1354,747749033136291575730863915022),(1355,1441855),(1356,6899911031670782967944),(1357,977373487780929670),(1358,66196584546522057168437334),(1359,2039894),(1360,983126),(1361,14362796118),(1362,704566),(1363,3121521),(1364,990912328639324365),(1365,132506722107567),(1366,936862532081139847),(1367,2596450519885927753581254414647318),(1368,2580783),(1369,8633913992245169733770),(1370,499761),(1371,9150422825756194070571),(1372,132505379938511),(1373,747749032988717620942164279310),(1374,108202919603130169624551471),(1375,16242229475),(1376,309519165923766777377276010522),(1377,113810125013127),(1378,128452869835063674763034666),(1379,129207784136843),(1380,94906986175694842307764250),(1381,1058466322848465038),(1382,129207784038539),(1383,113643491664804369251631160),(1384,1139543212648317098),(1385,2474607494346439441127606554247194),(1386,1139544862318485724),(1387,2231263150686837168277648312582161),(1388,8670987648019868516461),(1389,466993),(1390,91277699838055891182370830),(1391,1053962723153666195),(1392,1117027414004408500),(1393,797233351916126238),(1394,990912328639144083),(1395,93998483759847569669636138),(1396,3481963),(1397,20272958268203758727243901650770149402),(1398,139104060407989),(1399,1139531663749259406),(1400,103915594293390),(1401,96218677321870),(1402,69521130771167260804972683),(1403,96217938968721),(1404,8633913992245169840270),(1405,896305464738883709021490470959),(1406,4746653365566915466453483746058440),(1407,1139544312227004627),(1408,14765711568),(1409,103366375375017),(1410,1085481323139809415),(1411,1139543212648366292),(1412,10671538203),(1413,2596450519885927753596649456681002),(1414,1085497268072218825),(1415,9150670557278186635437),(1416,30226318708694410943070226),(1417,121510733480143),(1418,14698610895),(1419,132505916866767),(1420,8620605974427450418953501048176688),(1421,716154810164428846),(1422,1058466323049865370),(1423,13892837511),(1424,139104597278907),(1425,129205167038618),(1426,14020088508102268911676),(1427,13577366650333239574576),(1428,3449191),(1429,121510733488328),(1430,87421241925767),(1431,121510599164104),(1432,936862535503962271),(1433,9150670557827942711496),(1434,16174973137),(1435,111225898279992691517685777),(1436,124523824041339880718663760),(1437,932356186829086879),(1438,132505044336838),(1439,1482928),(1440,1080965077316993168),(1441,16616688732438838669006218255830958086),(1442,16174768301),(1443,986403230916870298),(1444,14497259731),(1445,1802455),(1446,1761488),(1447,114856106900799831187226684),(1448,87421510361227),(1449,1769677),(1450,119861130412127),(1451,828759649557856404),(1452,87421577486478),(1453,10671513742),(1454,14698143891),(1455,7896134285344537362527),(1456,102815948423322),(1457,1507501),(1458,1802441),(1459,16980336841),(1460,139104060383445),(1461,1053959974374162527),(1462,963883579619401744),(1463,963883581632667694),(1464,1080981572138434655),(1465,133055269945439),(1466,21270122658905520784662051456232448022),(1467,12617969311018801094687),(1468,981902378188660782),(1469,1080983771698561119),(1470,1058466322915647686),(1471,139104597270716),(1472,6715263390866586460175),(1473,6715398548333900587023),(1474,304559849242337851056201089046),(1475,96218677125262),(1476,120410617782426),(1477,37783101309060161110409278),(1478,14765629585),(1479,120960976576587),(1480,38689574245281106435366974),(1481,1139544312226742453),(1482,8634067138824709456076),(1483,1135037413930541228),(1484,986391685037965471),(1485,8670992143371883397274),(1486,132506990739625),(1487,13356005721448725102666),(1488,10551929453568162258958),(1489,72542375296441073282678928),(1490,1777868),(1491,9298244509318241820880),(1492,134702725243050),(1493,86441664356061815668711446),(1494,129207314784410),(1495,900821639964467334),(1496,1139543212648267957),(1497,12349415569),(1498,9335169527061367455956),(1499,1139547611231781084),(1500,232759326963731764560974307354),(1501,16980050077),(1502,12282364073),(1503,16174735529),(1504,1540279),(1505,15348267597156242407486),(1506,2596450519885927753594450164989974),(1507,12550865053),(1508,8117544760973053870220),(1509,1080964527561105552),(1510,124524082349806706056069180),(1511,810742502202261534),(1512,16980312264),(1513,1062978719844114637),(1514,9335169527061367455961),(1515,16979984541),(1516,16174776465),(1517,846779544954421399),(1518,2596450519885927753596649456680986),(1519,132506990485703),(1520,8671005660219488985293),(1521,8671005660219757420744),(1522,132506990485680),(1523,1441849),(1524,15637807273),(1525,16174940329),(1526,16174776489),(1527,1704025),(1528,10671472663),(1529,132506722107537),(1530,2040016),(1531,129207314825421),(1532,1094504467595583690),(1533,12765561280205473407007),(1534,1085496717980950733),(1535,9150670557827942744264),(1536,986403780672577675),(1537,93694961032856553415655455),(1538,851274898848587915),(1539,102266258841655),(1540,109412288176132714901774413),(1541,1139544312226996437),(1542,8707921672962785788108),(1543,1058466873409495179),(1544,136355885252787),(1545,76473192009122789901680778),(1546,139104530301141),(1547,139100771664026),(1548,614092012926716688527107997874),(1549,73450951463264434129682638),(1550,1089975025887764626),(1551,8929066404872709161106),(1552,9335137988668561154249),(1553,846779545692643467),(1554,1139544862318100653),(1555,1090000317138518221),(1556,16175038676),(1557,16980336856),(1558,13960290503),(1559,1974473),(1560,1139544858761240749),(1561,6973711534709166956714),(1562,16980336848),(1563,8486479672687237652682),(1564,1135039612953878729),(1565,139104396075209),(1566,599233709292125307270466224332),(1567,1058466323519676623),(1568,73148129640483477639520461),(1569,8670987639222433071242),(1570,1139544861915447469),(1571,1103511116020621519),(1572,16175136941),(1573,936862535503929483),(1574,9003105586046356021395),(1575,2039996),(1576,121510599155912),(1577,2596420804489207969647326115782685),(1578,1094495119531794579),(1579,1085495067505434827),(1580,1058460275534569670),(1581,1139543212648243404),(1582,7600896314770914394139),(1583,113812742332555),(1584,86441553801713007995387935),(1585,851282596369686674),(1586,15906242733),(1587,9298244509318241714379),(1588,132506990731433),(1589,1094477525197996179),(1590,2535600817311215543840439949131810),(1591,7379494858986439647366),(1592,9335169527061703000269),(1593,1080994218402029740),(1594,100615985512595),(1595,1704140),(1596,69521130766643865874161798),(1597,792729752087707787),(1598,972881435710365846),(1599,104575551798932480008347677),(1600,761937),(1601,6715331000391569465398),(1602,6715330993793694294070),(1603,1058448728716075162),(1604,1094503917571096746),(1605,96218408689806),(1606,940873120095352194018654511133),(1607,96768768458795),(1608,1058448728715903115),(1609,837769594638655542),(1610,123615100291544634567647238),(1611,14832697501),(1612,102816485294234),(1613,792729753027223687),(1614,139104060350652),(1615,15503638582),(1616,12214648886),(1617,72846451542859436610936974),(1618,132502896591014),(1619,1135028616763613340),(1620,819754099772031030),(1621,1058449279075868826),(1622,819750797277257782),(1623,1085463729074946190),(1624,132506990739631),(1625,932356186829086859),(1626,132505044336782),(1627,8486322025257252274310),(1628,1139544860908757171),(1629,120960977551507),(1630,896312544523829383),(1631,70730204160228680669446282),(1632,6899902026121131114550),(1633,8670987648019868237962),(1634,1441961),(1635,1384593),(1636,1540277),(1637,1482909),(1638,13355929156955920621615),(1639,12349513885),(1640,851280396406726710),(1641,8597119600884155211944),(1642,109413622153383),(1643,139102986313901),(1644,1049465169229701254),(1645,1040428282691272873),(1646,851283146125410358),(1647,103366643761299),(1648,66498447057536491931697290),(1649,94905289007702009469853725),(1650,54408119017795615619891334),(1651,12416548918),(1652,86441553689108172293513230),(1653,136355885244596),(1654,1103514961828012178),(1655,8855274911783164182555),(1656,138553096478876),(1657,9150670557827942441133),(1658,130870278536229392593797134),(1659,98416425255046),(1660,70730204160225930347012234),(1661,788210208669253766),(1662,1135039063399309484),(1663,12617916585),(1664,8855283929428987838608),(1665,986402131404865678),(1666,6862837375892594237487),(1667,129206173646957),(1668,129204025663563),(1669,130870278536229392593797158),(1670,87421308977206),(1671,129206173147179),(1672,73148092724475682144600210),(1673,1089992620221554834),(1674,9298244509316563935374),(1675,11585118260682304167978),(1676,121510062317725),(1677,121510532079773),(1678,1085496717980590253),(1679,111225787599531549741875280),(1680,119310971920584),(1681,98416962224275),(1682,91819892392071),(1683,995414828620832910),(1684,121509995208846),(1685,13892837521),(1686,1507377),(1687,55500137171839795978186892115943440398),(1688,14832836765),(1689,12359813982525927768102),(1690,102262634922038),(1691,133052786663440),(1692,1089970077414260882),(1693,98967926202503),(1694,1089970077749862546),(1695,810746351097077906),(1696,2535581007247460636867287574519822),(1697,6863008549519725232191),(1698,837768498281513018),(1699,815247750492995727),(1700,986391134678106271),(1701,8707921672960638042284),(1702,100617193595039),(1703,11745353863),(1704,981886985562701887),(1705,98967926202510),(1706,102816753819818),(1707,101716571013289),(1708,76473487157030168680571050),(1709,12282216478),(1710,995415378779332754),(1711,842269349196808334),(1712,579412160262253580686080598158),(1713,132506722140336),(1714,936862533691826311),(1715,1139543212648366256),(1716,1035929631335964806),(1717,69520060742900351029821599),(1718,30831298194872739230449698),(1719,826977195650700046106884694086),(1720,8633913992245169873038),(1721,826977195650700046106884694030),(1722,112712559599764),(1723,788217355763310608),(1724,8634062630277010899082),(1725,1121524962492252266),(1726,986391685037899935),(1727,103366643671179),(1728,1135026967362044060),(1729,963870387493060671),(1730,1139547611231781052),(1731,7600878270131204579382),(1732,14497022088),(1733,16711549097),(1734,8633787863964255625246),(1735,623994626140594960057253593254),(1736,729169),(1737,16980074672),(1738,995413179554291858),(1739,73753441132047226266411154),(1740,1040428282691043463),(1741,6457072074813548388382),(1742,14228791441),(1743,96768768532615),(1744,111225898279992691584794671),(1745,995405479415865374),(1746,70729023428980979902275750),(1747,1053944579802652841),(1748,911162559004888583535338512432),(1749,121510599188622),(1750,139100771778736),(1751,139104060244156),(1752,1121528814205984944),(1753,132505916866772),(1754,8043492043707663343646),(1755,856691383371008017142481805338),(1756,1080994218401956011),(1757,101251595955670977813463054),(1758,128150859808643995033649211),(1759,113813010899089),(1760,1135009371282956318),(1761,15503441950),(1762,12282355881),(1763,1080981022584717456),(1764,139100570378413),(1765,824258249557852310),(1766,128104850071694),(1767,941344690761965702),(1768,6752283042483721724051),(1769,972869888153559174),(1770,8634058125027780444298),(1771,6936818041062713122950),(1772,16711639197),(1773,1085467577835462710),(1774,129758144315435),(1775,819754100107386934),(1776,14698127514),(1777,119311441731791),(1778,14430109900),(1779,6125872079033192049917112040677390),(1780,900812294585450633),(1781,7822360836893427728552),(1782,10671497351),(1783,1117027411990913211),(1784,1058466322848276625),(1785,16980050101),(1787,1117025763930808425),(1788,9150639029324163661929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574514,get4 s2574514 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574514 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34ec005800d0e2d 0x492181c2990526 0x343a94125815a 0x6e235cc0070016) (w 0x37d604f897f82e6 0xdd26fdc09f0375 0xaec6e54dfd8dae 0x374438f42bb801a)) (q (w 0x37f40dc80a504ee 0xa7c14c82930002 0x372e0928a9706ea 0x9dc0d982bb0e3d) (w 0xa7c14c8293014a 0x1c7c08e81ba8577 0x49414f8dcb0576 0x4760008a9706ea))) (q (q (w 0xaec08e81210375 0x49454b83750002 0x45c1ba8dfb1b96 0xc3c1c240018002) (w 0x4940008ae2823b 0x61bb8a9706ea 0x205a092c22f04f5 0xd0215dc35506a6)) (q (w 0xd4c08e43759282 0xdde2d78a74823b 0x30924a0c2a91605 0x34e22ddc5bb0c3a) (w 0x340e94ae3801a 0x20c2581c0070016 0x10ec45042b98572 0x13c44604c258f92)))) (q (q (q (w 0x13c445f4dcb8fd2 0x246c2184dd18fce 0xefc42d491b8152 0xc7414c8382877f) (w 0x37f611b890c9bf7 0x1a626ffc035085d 0x63a0a1c1450286 0x19a2027c04f00ca)) (q (w 0xfbc600406581ee 0x2c945538b26828b 0xb0e161833e954f 0x2652600c61d0cdd) (w 0x31cc30f49958c16 0x1fd2639c84f1802 0x356e6ad800101ee 0x3806639825f1801))) (q (q (w 0x380e2e1825f0b25 0x29da702c28d0f59 0x156c2a042d785ae 0x382614c8cda9c0f) (w 0x29ba705c5c71001 0xe943fc4e0d82ee 0x384663686629c1f 0xe2428f82131481)) (q (w 0x382611b8e089c27 0x38566aa8d571605 0x1d521aec35d0681 0x385e006800b000e) (w 0x38660068007039d 0x3400580071039 0x226c0f6885a9c37 0x23f647e82709c3b))))) (q (q (q (q (w 0x387e2ea85d1119d 0x20fe1288001107d 0x34e2710c1470fbd 0xd941b4800d0c4a) (w 0x17445754d39870a 0x2bae0008657044a 0x215a711c6570661 0x3882712c00106f2)) (q (w 0xaa46c54e2182ae 0x34e618f8d391c4f 0x2282714c359067d 0x7b43804e2b8102) (w 0x215c11288648e03 0x67402a80709c5b 0x90c13e419d833e 0x1f3a717c003005a))) (q (q (w 0x35ba718c14f02ae 0x5243ec4d6f8b9e 0x21946b9885a9c67 0x38d6005800e9ae7) (w 0x2c00680070e2d 0x9bc4bc841c9c6f 0x342e68586d092f3 0x36f6000868d1b79)) (q (w 0x92271cc10b05f9 0x12e138826d0096 0xbfa124c00117b9 0x40698bdd8566) (w 0x175c0478a5a81a7 0x38f61be8d5a9c77 0x38fe1e680c10085 0x24dc43281ed119d)))) (q (q (q (w 0x167c6664e4184e2 0x12dc69887dc9c87 0x391e14e83869c8b 0x156c0f686e11671) (w 0x3dc43846e18b96 0xa8c1c34e498002 0xe942e9841e9c97 0xeb61d6842e9c9b)) (q (w 0x2802727c17f014e 0x17b2728c68d0876 0x134a729c5af0556 0x9fa4c2c659130a) (w 0x30b41cd4e5583e2 0x1fea616cb35167a 0x2f6c0db4e5780fa 0x3966131890c97b7))) (q (q (w 0x166a72dc4e90669 0x1d5c0f04e5d87de 0x39863058d6c9cbf 0x398e18583090d35) (w 0x2fea732c16312c9 0x18fc3304e6787aa 0x2640dc4e698bbe 0x39b611c827c9cd7)) (q (w 0x2802737cae90b05 0x28c13e4a018b8a 0x28063278a009ce3 0x139a739c15d16a1) (w 0x39d623586050b1e 0x36f273bc1530d21 0x194c2e2859f1cde 0x39e622b85ec9cdf)))))) (q (q (q (q (q (w 0x30b239dc73b0da1 0x30b622481bd072e 0x39ee2d883e10b2d 0x39f64db83e912f9) (w 0x367273fc44b0a45 0x148c740c51f0a0a 0x3a1641b8ba51d07 0x6e448b81411591)) (q (w 0x6d2564c0010376 0xbfa743c11102b6 0x15ec2694e8983c6 0x355c1c4457b8cca) (w 0xcc410e8ca503fe 0x2a449a86bf130e 0xa7c329800100ea 0x2cfc4fe4e8b82ae))) (q (q (w 0x9f41178e8d998a 0xa7c52c88731d16 0xcc468786649d17 0x6b435f898713ce) (w 0x32ec27384e90282 0x1d4051896508d6 0x229c1f4891b0d26 0x22b4457829f1d16)) (q (w 0x2a1c52c85cd0b8e 0x21cc32980010c5a 0x246e3fd86830cee 0x171c457829f070d) (w 0x246e48d8347150e 0x22bc217855b0d8d 0x2bcc141829f19aa 0x1d410e828104fa)))) (q (q (q (w 0x1a9453489350662 0x1a2c3688689123e 0x55c32980011542 0x1ef410e8b868d8f) (w 0x24d439b833100ea 0x1a2c368891f0d4a 0x436388951542 0x18b445581570ca6)) (q (w 0x1d46a983868d8f 0x247c49a8a599996 0x4550868b0da2 0xd1c1a687dd0ca6) (w 0xd9c4fe46c78d8e 0x32ee66289fc970f 0x1fec453897d0d8d 0xcc403a8c8e8d8f))) (q (q (w 0x27f2647c001035a 0xe241b38e8b8636 0x37843ee4e8f870e 0x4da748c141028e) (w 0xc5c013838505d2 0xa646a9828103fe 0x323c07f8075043a 0x3a4455781ad0662)) (q (w 0x4368891f0d4a 0x2a82647c62d0ca6 0x3a3a647cc8f0d16 0x323c3fd4e8f9996) (w 0x323e439891b0d8e 0x28c20cec2e50339 0x2e9458a4e93887e 0x26dc3168e959d26))))) (q (q (q (q (w 0x246c3638c8f1d2f 0x29640d64c8f90e6 0x1a2c368891f1d22 0xd1c32980011542) (w 0x3a5c439834d0fba 0x21cc48d86c7191e 0x2bc454046c78ff6 0x246e1c38e8f0712)) (q (w 0x332c14c829313f9 0x13dc6204a599d1e 0xd8c5c34c418732 0x1b1e36388b0970f) (w 0x27f40df8ccb0fb9 0xa6414e82930f7a 0x25c31681fe991f 0x95c662891b04f6))) (q (q (w 0x196c1c48e8f1502 0x1f740df87bd070e 0x1fec3638c8f1d1e 0x55c74888a6812f) (w 0x25e04b88b08d8f 0x171c48dc62d1155 0x2cdc4af8ac8991f 0x36f45e18a69130e)) (q (w 0x257e34686530002 0x2d6c140805d0301 0x2d544d480ab12c2 0x25944078d7092c3) (w 0x257c4b08b5d1a8e 0x22ac55081ff0ab6 0x1ef4141862d1a9e 0x1f741a688af191e)))) (q (q (q (w 0xa7414f88731996 0xa6414989fd012e 0x18b46b5495f9162 0xe1c1c4837104ae) (w 0x257c59f865b1d1e 0x22ba04bc8b1012e 0x41c348495f853e 0xa4c16d89fc92c3)) (q (w 0x26a61c383850532 0x662564c5691acd 0x10ec4d54c8f84ba 0x35c65d2851e9a8f) (w 0x3a4632b88ad0b6a 0x4ec09b80271535 0x279254dc2e305d2 0xb466c4e9797ca))) (q (q (w 0x3a6e2068ba49d33 0x25f274ec07504f9 0x15ac6b14e9f89f2 0x3a86244819e8ad7) (w 0x147c29084bf1b39 0x3a961b28cc89d47 0x22d4149829913fa 0x359c6d34ea7812e)) (q (w 0xda465d4ea98432 0x25c45a8eab86ca 0x25e75383871d4e 0x24a62e489290e6d) (w 0x922753c36913f9 0x1b4437e82b301a6 0x149c2af40d38002 0x1a4434b86950eae))))))) (q (q (q (q (q (q (w 0x299c208839a9d5b 0x7846664eaf8bda 0xbe22d2c5a5199b 0x2a4a573c00115ce) (w 0x41c7564eb18616 0x415883250362 0x41c1848eb09d5b 0x34c75682ff05f2)) (q (w 0x1bf449386a303da 0x44ce8b290da2 0xbe2756c21f0446 0xe1a758c30b03ca) (w 0x41368eb38506 0xcca75ac347044a 0x3ade00081510566 0xbfa75ac1e51d69))) (q (q (w 0x22b275cc273034a 0x81c2a04ebb844a 0x1a443ac86950a4e 0x9cc04180890d32) (w 0x6c275ec1ed04da 0x39da75fc27305ea 0x79434a815182a2 0x345c75c834b03d6)) (q (w 0x1bf44ec8333065a 0x432986d10d4a 0x21142ea8a889cef 0x217456e891a9d73) (w 0x2f0c38389b1108a 0x22cc3458653130e 0x404b8eb9116a 0x112c3de4ec190e6)))) (q (q (q (w 0x3b0403a807d085a 0x26dc3fd88451cfa 0x1a2c32989871786 0x25c75c88b51166) (w 0x2a1a760c8730002 0xcc438389b115ba 0x22ba761c6530002 0x13a45958b251a2a)) (q (w 0x1ef42258e7f0a42 0x22b4761807500fa 0x2f0c4db897d1d82 0xcc448789870f2a) (w 0x194c422885d0002 0x1fec36380971d72 0x22d4459868b10e6 0x15dc75e8a869d83))) (q (q (w 0x211440f88a9110a 0x3adc76083490696 0x2ca436889d910ba 0x194c459868b133a) (w 0x404b8eb9116a 0x2d0a75bc8730ff6 0x3afc04180891d6a 0x1a8c4ec8eb7115a)) (q (w 0x221449386d10666 0x2174000881f1152 0x25c75c8653108a 0x22cc34587fb0d8e) (w 0x21cc45a8ec10696 0x1f449288ac9d6b 0x22bc3de8c3f051a 0x10cc224844b02fe))))) (q (q (q (q (w 0x25f427d85210a3e 0xd343ee8eb5136e 0x211443980011d82 0x3ad63fd88b5012e) (w 0x2a1a75bc2890f79 0x207c45488851d5a 0x3ab63458653044a 0x110e73f84431749)) (q (w 0x23c03e88950f7a 0x22b442e8ead00ea 0x4044b04ead844a 0x6c413582fe92c3) (w 0xc8c758869512c2 0x1a8c37e8ead0692 0x22a444289270da2 0x194c42e8001103e))) (q (q (w 0x87c111868b0d8e 0xd2661b852284d7 0x23e43ba85dd0866 0x30b4457855b0a82) (w 0x3a4c292859d03da 0x32242cd85971156 0x9ac4db897d1cfa 0x3ad410e8225115a)) (q (w 0x211442e88b30d16 0x25c75c87fb116a 0x3abc290426b90e6 0x30b615589618e86) (w 0x2d0a73ec2a513f9 0x87c11181eb03ca 0x3ad61a38c4e9d5b 0x9ae458862504d5)))) (q (q (q (w 0xbfa75cc5d51235 0x6dc45580ff03da 0x3adc5a14ebd8c5a 0x5bc4b28011012a) (w 0x22140db81bb00ae 0x259275bc81f1152 0x38c0b98ebf822a 0x3b0e0dd8ec18372)) (q (w 0x2c2a762c3190709 0x2c2e00085d1044a 0x3af445583251575 0x50475c80010c5a) (w 0x169255dc6fd13b2 0x2aec36845a58eb2 0x3af675c86530002 0x2d54050811112c9))) (q (q (w 0x1d4459868b1d7a 0x5040dc81b70056 0x3af63458ebc9d8f 0xc2c6178c6d115d) (w 0x440f888505fa 0x381c4574ec98772 0xa0c2c98be50a4a 0x26c456e8271043a)) (q (w 0x198c2ce8ec90df2 0x2aec3b2879b0cca 0x1a2c75c86530002 0x198a55dca8703da) (w 0x279c4bd86651d92 0x89413986e30dca 0x2a1c0f68abb115a 0x13dc27a839b1d7a)))))) (q (q (q (q (q (w 0x3fc763894d09d2 0x5040dc81b700ea 0x1a2c75c86530002 0x2b6c17e4abb9166) (w 0x6dc03a80ff04e2 0x445a14ebd8372 0x56c5c389650402 0x3b1e40f88a9110a)) (q (w 0x314c13183d50b2d 0x3b1c3ee8a8109e2 0xbf407f81bb00ae 0x8741c38389060e) (w 0x894456821f0446 0x261c1988ead1d7a 0x207c55d82491786 0x276437e88851152))) (q (q (w 0x22cc34586530da2 0x21141358eb9116a 0x21cc000885d012e 0x3b2e29385449d7b) (w 0x398c5a187590032 0x6ec07f82fd0616 0x3ada766c00100ea 0xc1c45382fd01fe)) (q (w 0x9c414183891d7a 0x3ab431688ab1d9a 0xcc41128223043e 0x261c4ec86fd1652) (w 0x2f0c368899d0492 0x440f88a9110a 0x22cc3458eb90ca6 0x211445a826b1576)))) (q (q (q (w 0x3af6439885d012e 0x3b3407f830705f5 0xa0c14281bb0712 0x2b74136807500ee) (w 0x1c144d8891112f6 0x7b400083310e0e 0x11245f589fc85f7 0xa3459f88af161e)) (q (w 0x108c2cb4beb8506 0x2f8c33287430b3a 0x22d43ee8cf109e2 0x56c5034ecd914e) (w 0x2844b28ecd1d9f 0x279c45a8653014e 0x3b1c3cb40a78dc6 0x1a8407f818105fa))) (q (q (w 0x29c0dd81b916b6 0x21cc00086e512f6 0x3afa053c8b50d16 0x1d40dd8b5b0d42) (w 0x21cc00080a704e2 0x217445581ed1166 0x211413587bd17d6 0x1d413840a7812e)) (q (w 0x1c1c07f89b10376 0x2fac053832f1376 0xbec10e8223043e 0x22145aa8d2b0f7a) (w 0x194c000881f1152 0x22d455d88b31d72 0x7b475e857710e6 0x2174135862d1156))))) (q (q (q (q (w 0x3b0a053c097108a 0x1c1c4d88add00ea 0x31b217dc0010662 0x2c3c1dc88af0516) (w 0x19943318a810736 0x13a427d84f513ce 0xbf44a68bad0dea 0x207c44280ff0366)) (q (w 0x1a2c43986530002 0x22ac0f688b51166 0xe1c04b884510ba 0x9ac1418389060e) (w 0x2b4e0008ad29377 0x2b4c75b89bb1d81 0x194c1418389060e 0x7b41358873116a))) (q (q (w 0x25c422885d1156 0x1a642a6855e9377 0x2a722a6c2b31686 0x3b241cd455f80ae) (w 0x13a427a86650cc6 0x6dc4a68bad01fe 0xcbc2a680110abe 0x261c4f3897b1652)) (q (w 0x1d413886e30dca 0x88c10f89bb1d86 0x22ac0f680a705f6 0x22a444285770c5a) (w 0x3ae43298001103e 0x9ac55d88b30d16 0x217404b8845116a 0x26d2053cebd10e6)))) (q (q (q (w 0xa0c0dd838901fe 0x2b7417dc26d00ea 0xbec139455f83da 0x25ec2af8a8685f7) (w 0xcc438387051362 0x3af405388ad044a 0x194c42e80011576 0x21141358eb910e6)) (q (w 0x2592053c8b5012e 0x5840ad8b551586 0x3fc0db81bb00ae 0x26c44bd868905fa) (w 0x57475f455f8dca 0x1d40dd81b916b6 0x22ac0f6855f04e2 0x211475c80010c5a))) (q (q (w 0xe1c141885d0f2e 0x7b4543455f868e 0xd342af87dc936b 0x194c459868b014e) (w 0x25c1358873116a 0x261c0a08e22814f 0xbec03a86f50372 0x9ae112800104e6)) (q (w 0x148429185090979 0x22c431280a68abf 0x1bd66b388ae814f 0x3fc0d281b50ff5) (w 0xe0a0dac0750282 0x6d417e83071d56 0xe0e13682730506 0x7b42ea80010662)))))))) (q (q (q (q (q (q (q (w 0x15642ad86f49377 0x7413885430506 0x359a00ec5d5002e 0x6445782710506) (w 0x15042a285590ab6 0xbf473187590a4e 0x88c10f854d003a 0x22a444288ad1376)) (q (w 0x7b42ea8001103e 0x8941c18e228033 0x7454943838002 0xbfc111821f0612) (w 0x22141968eb105f2 0x7b4000881f1152 0x2ca41c188ad0032 0x34c4c389d90dfa))) (q (q (w 0x7b45e186d1133a 0x3a9a00ec0010baa 0xaa46b340d386ca 0xcb62ac855b115e) (w 0x34c4fe85af1725 0xcb62ad832d115e 0xcb445782a51acd 0x1a5a196c5590ab6)) (q (w 0x9b21c1c0890106 0x93e000824f043e 0xc1c2a6c3470709 0x26ee2d785ec8deb) (w 0x148406683d11341 0x1482066c0750a46 0x3ae44224a9d88ae 0x6dc3fd4abb812e)))) (q (q (q (w 0xbf40a086c701fe 0x261c4bd83310d8f 0x2b4e00086e30dca 0x1bf419881b505f9) (w 0x45e186d1130e 0x26ec60a8b34836b 0x21c5a14add8b5e 0x3342258895011a)) (q (w 0xa1c146828b0f7a 0x9b41418add115e 0x22a44428ad304e6 0x3364588001103e) (w 0x2fae42e801d150d 0xaa40698b9313f9 0x2b762d78add054a 0x1bcc48788f90031))) (q (q (w 0x364456740199202 0x1dd43c389018bc6 0x2b74457832d0032 0x18325c9c8b1115a) (w 0x2b3c321869b08f6 0x645c987870516 0x2b744578a87065a 0x26d4066821f17d6)) (q (w 0x196c40f88a9115a 0x6642e88b10562 0x6a41988a1d05f9 0x9ac0da87fb034e) (w 0x8940008ad304e6 0x6642e8019136a 0x261c4bd86c71c45 0x33600086e30dca))))) (q (q (q (q (w 0x1e040d3c7431d5d 0x1f444a87bd1cfe 0xa0c3fd8a47011e 0x334139826d04d6) (w 0x246a066c2250002 0x22b406681a983da 0x6434788af15ba 0x75200cc85d1162)) (q (w 0xbec14587fb0706 0x1bf4127827304da 0x207c454888513b2 0xcb448040cd8002) (w 0x6d656e88af0d1e 0x1b4475988b1150e 0x26d4066877f0f22 0x456e88af0d1e))) (q (q (w 0x3361a388b110ba 0xbec3fd808f1355 0x21744ec86fd04e6 0x19140bf8334849f) (w 0x3a7c5bf86070c22 0x365a135c9b712fa 0x19c417dc60501d6 0x11ee15288ae866b)) (q (w 0x184c32189fd0ab6 0x3fc0db83350c0e 0xa0c108852d11f6 0xe141c38a870c5a) (w 0x93c3c886d104d6 0x40d488b110ba 0xc8c06683471162 0x217415882b30032)))) (q (q (q (w 0xc6c73e40cd855e 0x22bc1c28cc9070e 0xd1c066824f8d1e 0x2a1a00cc8b30032) (w 0x12a46a380810dc2 0xa9c70988af0f7a 0xe2406982830552 0x225418380010f2e)) (q (w 0x2aec00c80cd933e 0x211442e88731162 0x6645980a7012e 0x9ae42e89b515cd) (w 0x164c28f866b070d 0x6d429284a90506 0x24443c38541159e 0xbe437c86f314d2))) (q (q (w 0x22ac0f6801d065a 0x2b74457868f0c5a 0x9ac10e8225115a 0x2174066885d0002) (w 0x40d482f8803b 0x6d475d40cd90ba 0x2a1c14181ed04da 0x26c43c386d1070e)) (q (w 0x1be437986fd14d2 0xd1c42e8001019a 0x741a3824f003a 0x2aec00e83470f2e) (w 0x29c04b884510e6 0x2f5200cc0191166 0x13e4290851f1d36 0x25e22485ee803b)))))) (q (q (q (q (q (w 0x22c431280191161 0x3362fc85908033 0x305432e89191382 0x3a4428f8b650a42) (w 0x13e44588657115a 0x29c00c8659114e 0x174681401990e6 0x165a053c59b159a)) (q (w 0x19ba0d4c25504be 0xa6c75441b585c6 0x6d617381b4849f 0x24d2135c0750375) (w 0x15b41cd4323811e 0x19641ec8afa865b 0x12f428f43358bae 0x2682228c52108a2))) (q (q (w 0x183642a845108aa 0x89449b8ab11c45 0x77454d83048cdf 0x34c725430585ba) (w 0x64187831113fa 0xe2415380d28d37 0x233a34dc69b070a 0x2282363c93314be)) (q (w 0x22ea370c8db0b9e 0xada379c64f0ca2 0x8ac53b46f18de2 0x1e4611a8c228df3) (w 0x1e5e0d7892b04e5 0x207e1c5838f0945 0x78c134827f04a1 0x1bc2134c28300ea)))) (q (q (q (w 0x366206bc1c901ae 0x18b470546f18152 0x28c57948a9900a 0x240632888be91f7) (w 0x2af2495c64f11b5 0x18b45274933874a 0x26d605482809357 0x227a50ec5d716e9)) (q (w 0x10a523c5cf0b8a 0x240447443d387a6 0x175c2ea889a9203 0x2ac6327886c94bf) (w 0x386214ac29504f9 0x2c0bd4abb8016 0x195446d4acf801a 0x2b764898da095a7))) (q (q (w 0x27562ea81ed13a9 0x227a1bac375067d 0x22f2573c5d70b96 0xd1257dc7e50292) (w 0x2aba5bacabb159e 0x150a5c9c1570cb2 0x36ec72648fd91fa 0x370c4004beb83da)) (q (w 0x225c0a787da9847 0x366632988c29b23 0x14d629c85350c81 0x217a320c6ad0d61) (w 0x2132356c8a70216 0x2b4c45f46b18462 0x36ee0b38e6495a7 0x382e001800502f5))))) (q (q (q (q (w 0x38d25bac83116e9 0x60a70cc007001a 0x21ea0c1c003000a 0x215a711c8e50ca6) (w 0x19646cc4e3582ae 0x2ade55b88dc9b33 0xbfa732c5a91b41 0x7b41b94a8f951e)) (q (w 0x239432788d886e7 0x230c32a88de9cfb 0x123409c46f38de6 0xafc1a04485890a) (w 0x239432888bc9d23 0x1c00687509d37 0xdb46a24e9f8016 0x3438f436d86de))) (q (q (w 0x29da1b7c00b000e 0xbfa753c5eb04c6 0x3aae19f8ea9855e 0xe8e24f83a30941) (w 0x854757c2551575 0x21f432b88da9d63 0xd141aa8aba9d6f 0x52417b4eb98682)) (q (w 0xd9458142f787b2 0xd944274ebb86d2 0x38144024ebd83be 0x1fa467188c09c0b) (w 0x338e43f88dd11d6 0x21e275fc1470f09 0x193c4404ec18ca6 0x195c4324ec38cae)))) (q (q (q (w 0x89446c4ec790ae 0xd4c6644ec990f6 0x200c327880a9d9b 0x7740ef82ac9da3) (w 0x21c404787f49da7 0x3416682887a9dab 0x3b5e44f828d0f75 0x389607b8e25107d)) (q (w 0x23a24c1cd991305 0x3b6643e8d998ca6 0x1efa76dc357070d 0x194445c4edd8ca2) (w 0x3b7676e87cc9dbf 0x21f2770c3551c95 0x215a771c8bf0cb2 0x2092772c85f0cb2))) (q (q (w 0x3b9e006800b000e 0x36da774c3a511a1 0x55c43f4db78caa 0x2aec7144eeb9182) (w 0x392a777c2b91ddb 0xa9c6c54ef186d2 0x225c04087be9de7 0x3bd414682709deb)) (q (w 0x3bd657388bd0f7e 0x23d2760cec31d81 0x31745574ef78c6a 0x352a77cce3d143a) (w 0x24ac4744d4b8b5e 0x139c30187449257 0x3b0446f460389ca 0xd9c6474ec19d86))))))) (q (q (q (q (q (q (w 0x22040ab88c2991f 0x30161b38c049d87 0x3bee440822511bd 0x3bf631b862b1165) (w 0x213a541c9071505 0xda46224c319862 0x21c432c8896988b 0x3c062ad8a829dff)) (q (w 0xda42db861d1889 0xaa42b48a768c3b 0x97c1564c4583b6 0xe0660283809e07) (w 0x30162e58e650bc1 0xa342ea8913166d 0x2b762ad8adc9227 0x39965d587a30fbd))) (q (q (w 0x51232fc59f0cbd 0x24044958c0f1a26 0x251e4a3826e981f 0x8f2689c15d13d9) (w 0x2444bf4f0594f6 0x31d60b78c749e0f 0x1c7c2ad80011505 0x3c2638b87531322)) (q (w 0x1f2251bc367146d 0x10141fa4e2b9c56 0x38fe0118e3e87eb 0xdb238ac0ab0e29) (w 0x4197436d86c2 0xcc60008330865f 0x24da395c0010e55 0x145472649378002)))) (q (q (q (w 0x35be2888d6e9c9b 0x38ea30ec1df0c39 0xc6c7094e3b8a32 0x36a63478da89c27) (w 0x19ba54dc1dd1535 0x174c499466f8002 0x303e0048c0e9267 0x1ec2646c6531919)) (q (w 0x77c2dd47b18a06 0x249600089248b77 0x39823b7c5370edd 0x44c24e618396) (w 0x272e28b89ca930b 0xc12585c6571615 0xe5c2b5430585c6 0x3ab60e48eac8ad7))) (q (q (w 0x27525dcc5171771 0x174c1b949d586f2 0xbde0df82f686e7 0x25e2199c0010665) (w 0x472049798bae 0x1c061bc87009c83 0x28725a1c1c91685 0x439d4a1d8a32)) (q (w 0x2a3e1bc8a8e8e77 0x393a6b0c1db1ac1 0x173c7284e4f872e 0x24a628c89289ca3) (w 0x15ea5f5c5d317d5 0x143c1d1457b8c9e 0x143e3458c048747 0x123a602c6871c49))))) (q (q (q (q (w 0xdec71c448f8b8e 0x36a62e38da89c4b 0x36da601c37b1805 0x303c76c4db78a22) (w 0x1ec630887b0981f 0x390271cc5391cc1 0x1a345004e1f9c3e 0x28761be8a1c9403)) (q (w 0x3942720c5b50b21 0xde45f54e518c9e 0x398612c8aba97d7 0x902776c8311dd9) (w 0xa9c5de4f0b84aa 0x3c361878df2977b 0x3932787c28317ad 0x383c4004f118e46))) (q (q (w 0x21dc1d288709c1f 0x1f3432787c49e27 0x3c467888b369e2b 0x3c5e3db86590f7d) (w 0x894764828d0f89 0x36f44d889369e33 0x21f447488e111b6 0x2f2e1328bca9e37)) (q (w 0x275c0dd80bf0711 0x1faa05fc1170626 0x13c43ec4f1d829e 0x2fc5e54f1f90ea) (w 0x8c05f80429797 0x45c61789d70376 0x15c05840bf977e 0x2f2e05f8bca9e43)))) (q (q (q (w 0x3a862828ea10a3d 0x1f9c03e81bf19d1 0x38f440387c9117e 0x240449386a319d3) (w 0x2f041ab82651dee 0x2b8a791cbcb1c7a 0xd4c1aa8f23177a 0x2f8c4504f239782)) (q (w 0x384c59b84c3097e 0x18d45a087c91bee 0x238418983890506 0xe4c21b83dc9e4b) (w 0x143c15a86ef0e1e 0x134c22e80db0b4e 0x13a416680b5191a 0x3a147518ae30fce))) (q (q (w 0x88c46d8f25177a 0x55c39d8249044a 0x21f447488e1117e 0x232c45888e7100e) (w 0xa0c12d888f1066 0x9941c28389068e 0x1dd41898f2305de 0x2f0c51289070f2a)) (q (w 0x2d64808bcb1c7a 0x2d605a85cb11c1 0xe4e1aa83530d71 0xd54377c35315c5) (w 0x3c8e48c884a8e1f 0x12fc5958f278a42 0xd4c5718e130986 0x2d4189838506aa)))))) (q (q (q (q (q (w 0x13dc6ce8c769657 0x3c6a794cea309ea 0x9943e48f2500fa 0x2cac76c89070eea) (w 0xc4c1c482831c7a 0x2d47948bcb100e 0x2eaa05ac2651dee 0x12fc6144b2b837e)) (q (w 0x1f9a78dc51f1def 0x3fc43e87c91656 0x1a8c2d68371060a 0x96c3778ed9124e) (w 0xe144038bbf0712 0x2f2c71e80b50626 0x2cae6658ae28ddf 0xe141c4825b0dde))) (q (q (w 0x2d605a8bbf0626 0x234a377cbe11749 0x18ac05a85d50c6a 0x6ec79081b6816b) (w 0x3c862198e4c9797 0x12fc4d089cd0a41 0x2d47868e130986 0x3c341c2836915c6)) (q (w 0xae471440b5816a 0x300470085b71cc2 0x147c57086708573 0x18ac18980b495c3) (w 0x3c962cf8da8816b 0x2492795c43b1c99 0x10ec7884f2d8876 0x21c42ad80811e23)))) (q (q (q (w 0x21fc43d87b710ee 0x207c4424f2f90e6 0x3cce18983889e63 0x3bba79ac2630b85) (w 0xd64161838704aa 0x117c49e4f379e1a 0x53c45c42d185a2 0x18c405a493d8fc2)) (q (w 0x23442e9889e816b 0x37dc54148ed91da 0x3cee0a38aae9e73 0x20fc1a98355147d) (w 0x236c2e688d2947f 0xb5e16b8a5c9e7b 0x22fc33284f10fcd 0x3d062e3836e9e7f))) (q (q (w 0x2b8a7a1c0b510a1 0x3d0c12d83530532 0x2f027a1c313070a 0x3d0c7994f4586ae) (w 0x3d1e2618c509e87 0x22842908523186e 0x1dd459c8b370866 0x156c2e389070f92)) (q (w 0x23b405186a09e93 0x33bc0df8aaf0d8e 0x1f943e3871f100a 0x3b6443e80011e92) (w 0x148c6e7813e9e93 0x1b1c5f188ec9b9f 0x298400081bf155e 0x1f843e188771002))))) (q (q (q (q (w 0x12a425f84c31e92 0x44c08d81171b9e 0xdc4174830501fe 0xa7414c82831db2) (w 0x44e18983850526 0xa64089836315c5 0x3d0c41f86350526 0x44e1898385016a)) (q (w 0x45c40481bf1e75 0xd8c18287e901fe 0x1ae43e585c70002 0x44c47188d51a6a) (w 0xa4c31a8313070a 0x3b641778299053a 0x44e05a8f43107e 0x3cca08dcf3911c1))) (q (q (w 0x28fc2e041138226 0xa7c59f8816860b 0x20fa182cbbf060a 0xa945a283870976) (w 0x44e05a8113060a 0x278225dc5c71e01 0x18c408945c186ce 0x234414687c28227)) (q (w 0x44e31b811293c3 0xcc251fc2dd1991 0x9d42164d35843a 0x11642914f018b2e) (w 0x3cee1ea80629e73 0x13fe0db84ff0301 0x3ce2796c28d1e59 0x51c4d34f3996a6)))) (q (q (q (w 0x3d261878cce9e87 0x1f9c43e8ebf11b5 0x30b661685229d7f 0xae27a5c5cf1135) (w 0xe1c08e83850622 0xae6318811306b2 0x25042dd8f0d1ddd 0xae44a08f3706b2)) (q (w 0x200a15cc11306b2 0x196445c49399272 0x18dc05a494190ee 0x21da05ac2b9107e) (w 0x9ea15cc87b0b8e 0xa641c44da59b4a 0x37143188ae29ddf 0x2d408989e31e1a))) (q (q (w 0x20045d587e0816b 0x3d3604089369e6f 0x3d3e285836b15c1 0x14841c385290ce5) (w 0x39b27a8c50b06d6 0x73c2e14e6d8126 0x3d067a08e369ea7 0x3d5638f85c70e2d)) (q (w 0x1d427abc15f17b5 0x225a3a8c16d02be 0x20927acc8711726 0x310a412c9910cb2) (w 0x8e472e4c4387d2 0x21ec32c88bc9cbb 0x5b40b887529eb7 0x312e0308c4a9ebb))))))))) (q (q (q (q (q (q (q (q (w 0x16ea385c70b0735 0x3d7e6a58ad104ae 0x352a7b0c5b319e5 0x3a5a568cad104ae) (w 0x174c4384e978cd6 0xb8465c4f6390ee 0x284c50c83f29973 0x284e7a588ce87e7)) (q (w 0x3c4a7a5cab90851 0x2272789c7110ca6 0x284e50985cd0ba6 0x3d9640085cd1005) (w 0x1a4e02f80570d25 0x2292211c42307e1 0x3b540478f678ca6 0x36dc3fc4f699b82))) (q (q (w 0x37c09c4f6b9006 0x3dbe222851c9edb 0x4860908a630375 0x201a531c3e91a05) (w 0x340e45885178a2e 0x2a9409086310a2d 0x1464450412185de 0xe542da865c8a2f)) (q (w 0x228428888be8a33 0x27b60b989ec8a23 0x2a7b8c0ab19f5 0x2e92116cd53045a) (w 0x18c46814c419882 0x344668884e69ee7 0x201a7b9c6371ee5 0x144c40345178a2e)))) (q (q (q (w 0x101c4254513917e 0x14544514f758732 0x31d47b94f779166 0x5cc1f58d1098eb) (w 0x3dcc0908c750e36 0x3dca1f5c6370c62 0x48463a8b5f12fe 0x16c688497f87d6)) (q (w 0x31d45af817312fe 0xfac7b986310242 0xf8c55141218c6e 0x319a090c6370242) (w 0x30dc1f4882d079e 0xf9c0bc84e487d7 0x13d44a9839a87cf 0x954782497f89ee))) (q (q (w 0x319e5548b949547 0x31d625984a517ed 0x147428b8b011881 0x10fc259851e9603) (w 0x2c0668185171602 0x31060bf8c3f0a3d 0x2c063178b010a25 0x147c580849b136d)) (q (w 0x126c4cd85168937 0x126a28bc62f169a 0x2e9428b89b71626 0x144c24dc49b09ee) (w 0x126e24d897d0c5e 0x2f6a289c0811e59 0x48c596451782ea 0x26de23981b692fb))))) (q (q (q (q (w 0x2c061cc84671729 0x2d54589c69d0a41 0x14544524b2d969a 0x34463c783849a07) (w 0x30da796c1d71ea5 0x18b4291852118a2 0xf8c4588b2d169a 0x2cb64a98b13169a)) (q (w 0x139a5a6c1d31e59 0x3cb61f78acd0bfa 0x1f6a681cd031169 0x126a7a9c7dd0a2a) (w 0x1e1442b4f738a2e 0x33523c2c8650fae 0x3356559824303b6 0x38fa7bcc6d70935))) (q (q (w 0x25644b3813b042e 0x2cb428d849b0232 0x2d5431785109ef7 0x126c4db84a68a23) (w 0xf0408c8b2d0a36 0x378e6f18b2c936f 0x3df60b681710e3d 0x3dea4b5c0ab12d5)) (q (w 0x147c0bf8f7f891a 0x378e59685111bc6 0xe1c5bc896b0575 0x126c141828d0712) (w 0x11245bd81210032 0xf8c596844b0f7a 0x3e061f18a8692d7 0xe145bc83070ded)))) (q (q (q (w 0x18141a382af1352 0x13a4240848b164a 0x4844dc83e30d0e 0x1ddc37e89e71ae2) (w 0x18e429685dd0efe 0x167c7c0853b0ab6 0x10cc3418679131a 0x22b409088b3087e)) (q (w 0x14440bf844916f6 0x26b459683e31bc6 0x1bde1f18de3114e 0x8d465b47778c52) (w 0x111464b864a8eff 0x3ad4553464b965a 0x1f74278843312d6 0x11245bd86f70c96))) (q (q (w 0x229c4568b2d0a22 0x185a325c3e30eee 0x1ddc32588b51342 0x10fc22484450dee) (w 0x185e59683e30a22 0x192e28f84a518cd 0x1a7237bc94d0c2d 0x185c24d8b2d136e)) (q (w 0x185c596864b0c5e 0x2d2c4cd8b2c8c97 0x3dca325c6170c96 0x4843ad883106aa) (w 0xa344928f2e8eef 0x3de403a834516de 0x365c5af81b914f6 0x3f409c8777022a)))))) (q (q (q (q (q (w 0x384c520893f062e 0x146c33c862d0a5a 0x2db456f869d079a 0x13d459a8b711b3a) (w 0x192c5b584f91a06 0x185c24d843309f6 0x265c3258b73165a 0x185c596840b09ea)) (q (w 0x2cd45808b728a37 0x192c28d8617165a 0x2c6c29e889a8eef 0x212c08a8b6d0c5a) (w 0x21c428f847f1b3a 0x647a98b5f0a2a 0x5bc0b0817309ba 0x319c37b814102ea))) (q (q (w 0x131c596849b0242 0x2dc45b5851b0c2e 0x2bfa26ec64b0eee 0x11fc793839b081a) (w 0x340c6338b650a3e 0x192c30b8b2d09ba 0xc456144dd8a36 0x2cb421f8d708a7b)) (q (w 0x35aa26ec4dd0a36 0x10345db451b84ae 0xe6c1e687688c97 0x147c27a8b53165a) (w 0x137630b84dd098a 0x73a30bcacd0371 0x48460e83450476 0x27bc24d423b89ba)))) (q (q (q (w 0x2cd47bf8a6a8def 0xfc43a24769965a 0x15c2978b4b16a6 0x12dc26e81bb036e) (w 0x2d543b4849b0232 0x295c01781d88ed3 0x15c26c8f7b094e 0x4645ae81bb036e)) (q (w 0x1dde5a584b70936 0x114c227869d1ae1 0x3cb40dc4925965a 0x24fe26e849b02e6) (w 0x3b5c70e80750dd5 0x37b408a8b1b0376 0x226c2ad893f103a 0x19e4312862d1eee))) (q (q (w 0x10cc09086830d0e 0x126c5ae84c7165a 0x276a33cc92516e2 0x1a0e26e849b02e6) (w 0x4e409e82e514ad 0x1a0c40e8115036e 0x13d434e8471079a 0x19e46138ba50a3e)) (q (w 0x126c26e8b2d16ba 0x1da43bb80190a2a 0x24fc5af413d8242 0x28240db81150476) (w 0x1ddc09e81751ee6 0x2d2a09ec49b0ed2 0x1094253862f08e6 0x12dc08c8959036e))))) (q (q (q (q (w 0x8ee09e849b165a 0x6450486f71699 0x126c0908b1f0476 0x2cb409e844909ba) (w 0xf8c4cd8d708243 0x2cb409e843f0242 0x4f62d78c0c8243 0x2cb456a86111669)) (q (w 0x8ee09084dd09f2 0x246420680cd0a31 0x147c6e384591382 0x2cb411d8ea316ca) (w 0x48426e851109f2 0x8ee61384bc819b 0x3345a5801d0a3e 0x1374090851109f2))) (q (q (w 0x378c4d688a6819b 0x3102172c12107c6 0x48406682e509f2 0x219a066cb2d09ba) (w 0x21b443287d71582 0x1a3c34588e48243 0x22946db88c285cb 0x3c7446143e391be)) (q (w 0x291c2e488d888e7 0x1a2c34688e28937 0x299403f87be89bb 0x200a288c0cd1726) (w 0x14563fe87f91722 0x144606685111eb1 0x148a33cc07f0f99 0x3b12341c505166a)))) (q (q (q (w 0x2ad4592468786c6 0x53c1a689848def 0x2c9a3b4c3d9019a 0x1b9c13946f78dee) (w 0x22e2373c0cd03da 0x2cca3bbc8970ba6 0x2272492c40b0822 0xc0224dca470936)) (q (w 0x95c782430181ca 0x2c944c58db6927f 0x262e6c6880492d7 0x36da4c6c2e511d5) (w 0x2040074997944a 0x26de2cf8334935b 0x2c0c4dcc31b1ddd 0x2e7a4edcccb0b82))) (q (q (w 0x11542914a4787b2 0x3344df81aa94f7 0x2a9e2d78be4937f 0x2ad6451868f113d) (w 0x2b0646e868f11b1 0x2b36460868f1179 0x201227fc11909fd 0x234257fc8090d1e)) (q (w 0x200258dc8d50d1e 0x38c41974b2d891e 0x12d44d04b4b8cb2 0x137626e898c896b) (w 0x26363e181ed0f69 0x3d5a5aac93b12e1 0x58c0e94b5f86ae 0x8d40e74b6b82ce))))))) (q (q (q (q (q (q (w 0x10442028a1696db 0x8ce1198f3a942f 0x2dbe46881ed10cd 0x200a394c0cd0e51) (w 0xa644184b719b6a 0x8dc714890d057e 0x3340d54b7386b2 0x6be06681ae8357)) (q (w 0x6b224ec0cd0939 0x3340d841ad819a 0x134e06684d28363 0x133a268c0cd09a1) (w 0x33425044cf819a 0x128e06684a28943 0x135224fc0cd093d 0x33420e44d5819a))) (q (q (w 0x107e066841e883b 0x108220dc0cd0835 0x3345324421819a 0x296e0668a5a94cb) (w 0x2f125bcc0cd1755 0x3344834b7b819a 0x242e066890a920f 0x2672368c0cd0da1)) (q (w 0x3345e1499d819a 0x249e06689269757 0xcca344c0cd0d11 0x3345574333819a) (w 0x2036066880c955f 0x34ba128c0cd04a1 0x3346294bb7819a 0x2f160668c7e9787)))) (q (q (q (w 0x35ca5c5c0cd1715 0x3344bc4be5819a 0x20fe066883e92f3 0x2612124c0cd0491) (w 0x3347284985819a 0x314e0668dbc9883 0x15ea633c0cd1cdd 0x334585457b819a)) (q (w 0x28060668a009617 0x342a63fc0cd1ced 0x3344ea4d03819a 0x2fae0668bea93ab) (w 0x1cea134c0cd04d1 0x33440f473b819a 0x251e0668946903f 0x12ea08dc0cd0235))) (q (q (w 0x33432f44bb819a 0x244e06689128cbf 0x3c223cbc0cd0f2d 0x3347324d0b819a) (w 0xc1606683049a5f 0x3be2541c0cd1505 0x3347984d73819a 0x2d606680b49b1b)) (q (w 0x2b72089c0cd0225 0x3344e34add819a 0x2e4e0668b92938f 0x249a066c0cd1e6d) (w 0x101c57e4db58e96 0x36f622485ed037a 0x255a260c4c112ad 0x192462b4de398a2))))) (q (q (q (q (w 0x2c5a324c449097a 0x13040de86491bc6 0x130622486290c4e 0xdcc0f18ca504a1) (w 0x95c2f585590a86 0x19ec33b82a504c6 0x2fac4284543874a 0x2b8a324c283053e)) (q (w 0x150c3248b3f1c4e 0x234c72687271652 0x18ac550862710d2 0x10cc26088a10c76) (w 0x2b8a2a1cc4f17ea 0x2cfc713838715e2 0x1d40408251053e 0x2fd422b87c90a86))) (q (q (w 0x130626088a10cf6 0x12822a1c14f0cdd 0x7b454746498f1a 0x16cc0d485ec962f) (w 0x315e1348e4c97eb 0x2612260c6250981 0x27142514985829e 0x8445cb85f0994b)) (q (w 0xd3443b45f183b6 0xb40ff4de38fc2 0x274c057827e9ca3 0xc6440b4e6583fe) (w 0x3a6413e4e6f863a 0x1e8c7194e7784f6 0x395c3de47a38356 0xdbc346883a9c67)))) (q (q (q (w 0x3a6618e83191caf 0x25e275ac07f035d 0x9c24bcc3d9044a 0x69c2914eef9c56) (w 0x3c260a381ac9df3 0x1c6a78ec42b1141 0x1c6a793c1b702b6 0x1c6a048c0950122)) (q (w 0x2b8a04ac1150222 0x3cbe18d8f2d862e 0x3cc60cd87d5027d 0x3cde09c87d5019d) (w 0x1b4279dc15b0121 0x3d5e0d88f53923e 0x9bc7acc3d51bb9 0x1f241468e2b083a))) (q (q (w 0x2d27b9c8a10b92 0x3dc43e4f778c56 0x18344744f798002 0x1836347868d11ce) (w 0x1cec4ec8ead04e1 0x38ac2eb86d10492 0x3dee44788cb1142 0x10c0508095026d)) (q (w 0x53c7bd8b1f085a 0xd1c174870f10fa 0x21440df8807070a 0xa7c3e48f2f15c6) (w 0xa0c15582a50552 0x2d44348f790bda 0x22fc48088e90d16 0x268447384110fce)))))) (q (q (q (q (q (w 0x2e9464b869d18a2 0x30bc2918521098a 0x4ec08a8dce9eff 0x3e0e04f8cae9f03) (w 0x1cec37e826705f9 0x21442eb8f7b0da2 0x228407f80951f06 0x6ec71f813884cf)) (q (w 0xd340a7825704ce 0xa94345887d070e 0xc7c79788e7168a 0x21a47bc8f81060e) (w 0x6fc40380bf1c26 0x1f9c45f890111d2 0x325c27a8503091a 0x11243e484bf0a3e))) (q (q (w 0x30bc7bf8457166a 0x11e42d48a8284cf 0x13c426884a90cc6 0x223c45f8d811e7e) (w 0x23a43f383071066 0x241c3ca89270e96 0x238418f88e70d1e 0x3dea79fc0ad04ce)) (q (w 0x353c5a188510522 0x3cfc5ae871b0022 0x25dc158841d00a2 0x172449382490e76) (w 0x223c46588a11b8e 0x1a3c1898869015a 0x99c470831f11ce 0x6dc02b814100ea)))) (q (q (q (w 0x4621987c90376 0x10fc38d8ba51ed9 0x91471f8011163e 0xd1c0dd81b700ae) (w 0x1c3c76c887d06ce 0x3cfa008c36903b6 0xc4c43482490562 0x238418f88e70d1e)) (q (w 0x2cc44504f3f84ce 0x3cfc2e585c904a2 0x254c290869d18a2 0x99c47085230e86) (w 0x123479b4f3f815a 0x38fc0088ea31b3a 0xda443e8ed91e7e 0xd9c12d870f04c2))) (q (q (w 0x5040dd81db068e 0x295c09c4011836e 0x165c46d4f3f8a3e 0x23844748a011edb) (w 0x12fc3ea891915c2 0x77c2198e3f1e7e 0x6dc18f80ad03b6 0x6ec12a825f0506)) (q (w 0x15844ca4ae184ce 0x2a0c48584790ac6 0x22fc480872911d2 0x1a7427489a107ee) (w 0x254c29084a9174a 0x21442e58ae10a46 0x50400883870526 0x20cc44788cb036e))))) (q (q (q (q (w 0x1a3c0568307048a 0x99c470831f11ce 0x944507822c8023 0x76c0ef85cb0b92) (w 0x7430e8ad2845b 0x38041c34995981e 0x77c507c3690c3a 0x21f40b88b2295c3)) (q (w 0x21440f581e51686 0x23a437b88db101e 0x1e5417e81e315c2 0x1b4448386fd0eea) (w 0x10cc116899516f6 0x11428f852309d2 0x3fc08c80950262 0x21a4473868f0022))) (q (q (w 0xc1c0568313063e 0x99c470888f1196 0x3242008cb63048a 0x1424029422d82e2) (w 0x384c1b88ba5025a 0x2d4436b82ad1da6 0xc2c36681d4901f 0x3ab405b82fd0386)) (q (w 0x232c42882ad043e 0x1b361588833111e 0x17241ce8a151141 0x1e544e489070942) (w 0xc2c36d824d0cca 0x78c2548ba505fa 0x99414e82811b9e 0xcc419782b10d9a)))) (q (q (q (w 0x20cc46586fd0d4a 0x45407f8f2f0342 0x22c408b8f7910d2 0x99c470868f008a) (w 0x46404a8c0f11d2 0x154c21846cd8aee 0x94445085950502 0x19942e585c90b3a)) (q (w 0x13c4366879b0da2 0x264c45f81dd05d2 0x57402e81730fce 0x203c0a0805700be) (w 0xd1c1c4822d10fa 0xe140888c1d1ef2 0x1a3c08b80111e5e 0x303c474826711c2))) (q (q (w 0x14822cac119012a 0x241c2198795169e 0x236c2e28a010b3e 0xa0c4748c0f0b2a) (w 0x3cbc1c283470712 0x3de404a81190022 0x99c470868f022e 0xa9c7bd88508b2b)) (q (w 0x3b8c5718d3d029e 0xd943f388bf10fa 0x267c5dd801d06b2 0x2384473868f0b2a) (w 0xd1c1c4828304ce 0x4440088f2f070a 0x45e08b8f7910d2 0x290451d80c51f01)))))))) (q (q (q (q (q (q (q (w 0x131428f85231c26 0xe141c48111022e 0x290208bc0111e5e 0x147c2918e131c7e) (w 0x4dc0118c6e8b2b 0x4da366cae305d2 0x1b340ee82131492 0x6dc2ca84c3097e)) (q (w 0xe241c281170376 0x22fa008c0111e5e 0x24642708f7b02ae 0x14842388869087e) (w 0x3cc05a887d1db2 0x2f1c7a781970322 0x239c1be87e70d1e 0x12fc4288137037e))) (q (q (w 0x1f2425b84c5174a 0xa9c70982990426 0x201c13388e103ba 0xd1c1c482830022) (w 0x1e6438d4117870a 0x5f439d80ef043a 0x214427b85cb08da 0x34dc3668ea3007a)) (q (w 0x2e9426184bf0f92 0x51c0df868d096e 0x23a476c813b026e 0xb74174887d0fce) (w 0x2b8c387836306ca 0xe141a3825b022e 0x201c13388e10712 0x6fc3f341178022)))) (q (q (q (w 0xdfc1518d750f92 0x11b60998ba51e5e 0x6fc3e48f371d45 0xe1c13083670fce) (w 0x201c099813508da 0x11b608b8f2f0022 0x1c6c3a58e6700c5 0x3bc4938e3f007a)) (q (w 0x22fc0be85c90272 0x1a74450848d0902 0x1f2422a8e7f1b3a 0xb2476c87e7037e) (w 0x95c1b4836710fa 0x13a4403835504c2 0x25dc4ec8f7288e3 0x280449386d111b6))) (q (q (w 0x13ec0bf88e91202 0x6fc3f385051e9e 0xa8c42887c90b96 0xe1c141825f0526) (w 0x147c291843308e2 0x3cbc473868f08da 0xc4c18d831f062e 0x99c4708117015a)) (q (w 0x3d5a08bc011100e 0x13ec0cc89010282 0x6fc03e87e71e9e 0x97442887c90b96) (w 0x201c1bf82930546 0xc5c05680ff0022 0x4c428f812b1e5e 0xc7c473868f022e))))) (q (q (q (q (w 0x3d5a0ccc26711c2 0x31c45080750b92 0x51c0df87c91cfe 0xd9c43e8ed90fce) (w 0xe1c1aa826106d2 0x4bc473868f0332 0x2b418f8f2f0262 0x44403826711c2)) (q (w 0x22820ccc11701fe 0x3afc03a808f0886 0x51c35186a50362 0x3b6449386d111d2) (w 0xdf42e5836510fa 0xa9c4288ae30e1e 0x6fc3e48d370c1a 0x201c13388e10fce))) (q (q (w 0x96c08b80ff0022 0x460cc8389070a 0x103c79881411ef5 0x14244348521087e) (w 0x2e940968851016a 0xa64109868d098a 0x2b8c47480011c26 0x332c1b5887d1db2)) (q (w 0x96c0088e85178e 0xe241c28283068e 0x99c47081170332 0x45e2618a7a8023) (w 0x6664958c271201 0x2e9212ec00918f5 0x89419941998332 0x129c31983b484cf)))) (q (q (q (w 0x1194720839a876b 0x44a221c9e509be 0x100c21141138c56 0xf241e18b7c8847) (w 0x172c14688f68787 0x1392232c1a11c7a 0x28c0e8446d82ea 0x1fbc20e4471936a)) (q (w 0x165665f843089c3 0x5dc306c0e71af1 0x16bc5538dae8d9b 0x1fc42b4870a8db7) (w 0x1c2e1ca8399089e 0x2b5a3ccc32d160d 0x1e6e33d86770876 0x6b23f7c40507e1))) (q (q (w 0x3392407c72d123e 0x32ba47bc00b000e 0x296a4cac8f7045e 0x1f40f689c98216) (w 0xc0518c789477 0x213211fc23f0486 0x271424f4a499aaa 0x2a9e0a08a18938b)) (q (w 0x306256bc74b1b6d 0xcc2570c6050f16 0x30f2129c253049a 0x142c28f4b2389f2) (w 0x303e07e8138969f 0x2f4260cc4e91b6d 0x28bc39b4bd192ea 0x203c20e4a2f883a)))))) (q (q (q (q (q (w 0x128c5c78420901f 0x1b0436189c312de 0x6b25c7cba10216 0x275442b4c6f80fa) (w 0xcc263cce1f10ee 0x1e8c43a49899312 0x100c60647a39a5e 0x3b7c46b4c0d8b22)) (q (w 0x3246534868898f7 0x32fe0cf8133178d 0x128a14ac22f0529 0xd7c2de4ce58f1a) (w 0x16f604781b086bf 0x391a697c1bf1251 0x30cc1c44d3d86ae 0x30ce11b829f121a))) (q (q (w 0x199410c859d1739 0x2cfc1c4834713fa 0x17946f34b9d870e 0x10741ea8b9d0506) (w 0x1e5461988450102 0x1b44483897713b2 0x35565a28433124e 0x360c459868b124d)) (q (w 0xe144bb830f0632 0x27f40408353083a 0x2d1414f82a9108a 0x17ac10c89fc9af3) (w 0xf646bc8b3f0712 0x19444568b970b9e 0x35526bccb45116a 0x35566c188b30d16)))) (q (q (q (w 0xe244fe83111c4e 0x21142eb8b45167e 0x1d846aa4de79866 0x379c2f28c0d0f16) (w 0x35e461988450bae 0x194444a84e90866 0x115c3de88b5114e 0x6b23c5c9a10d3a)) (q (w 0xaea6aac7fb1c66 0xaac79942bb998a 0x3b847464d798032 0x44a6bccd790556) (w 0x6434d88b50d1a 0x3b3434dcd79115e 0x35e466389fc9af3 0x1a2234dc69b1dc2))) (q (q (w 0x275c00c4ac5958a 0x6ec0db802302be 0xd5c65f4d79822a 0x22bc34780b50032) (w 0x22cc2908c29081e 0x131425f8ba51c8a 0x29fc5bd4cbf830a 0x295c0c1813901fe)) (q (w 0x620c1c385060e 0x217432881830686 0x229c45a84dd15ce 0x2f046278445079a) (w 0x13ec28582a504aa 0x147c4fe8b87192e 0x38f465f8e130a46 0x29646658e8f108a))))) (q (q (q (q (w 0x275448d41839af2 0x22d42838a7494af 0x1a3c4268a570ca2 0x2e9412f82a5115e) (w 0x22cc79f89fd1d5e 0x313c66482830636 0x6442e8387070a 0x27f418d803e94b3)) (q (w 0x229c52c835306aa 0x8c4eb801902ea 0x6ec0db884500ea 0x6fc3fd81151a9e) (w 0x1a6c3de81830fba 0x27f4347847a8307 0xe2223dc8b3016a 0x384a52cc3111a9a))) (q (q (w 0x1fec0df87dd197e 0x29fe34d87bd14b2 0x18ac089c4dd0225 0x1f740df87fb017e) (w 0x1ef453f8b8701a6 0xc3c23d40d38d36 0xe1c1c283150622 0xcf44b240d381a6)) (q (w 0xc5600c81831412 0x6fc3ee8dbb0685 0x1ef475783150ff6 0x34c00c81830d36) (w 0xc5c1c383850422 0x194452b4315870a 0x8b45d68c1d114e 0x28444a8c41115a)))) (q (q (q (w 0x22bc26e81b900ea 0xaa42628ba502e2 0x384c4b2828313d2 0x6fc3fd8a09198a) (w 0xd643ee89fd116a 0xc541ab835306aa 0x217400c80f70642 0x60c34d87bd01a6)) (q (w 0x30bc64b8f1a81a7 0xc562b485ee8307 0x303a07ec48d01f9 0xd0a19ec3970792) (w 0xa4c486447b86ae 0xeca34dc22b06aa 0xd544fe402f805e 0x2ba434443b386a6))) (q (q (w 0x1a344838bcc921b 0x6252bc64f0b3e 0x265c44a4a7f81ee 0x259432a8b1f1756) (w 0x5046be8171114e 0x9f4728827a932f 0xafc1a9833e970f 0x2f361d98384975b)) (q (w 0x2f32410c8210371 0x22d25e6c389054e 0x2c7c4b24c0f86b2 0x6e45ad889502e2) (w 0x2f343de8e330102 0x32fe00c8075108a 0x22c25e6cbcd0031 0x1bac2ad88b30c4a))))))) (q (q (q (q (q (w 0xe126a6c5cb03da 0x3532607c68d181e 0xd226a6cc0f051a 0x193c45388ad07d2) (w 0x22544cf88b50ca2 0x27546a684330876 0x2f343de828d181e 0x217400c853b197e)) (q (w 0x26ba1a4c8451b06 0xd245444bcd82ea 0x3a8c08b89a08693 0x32fe7708812981f) (w 0x353652482591801 0x156c1468d470dd5 0x22cc3de8e330d1e 0x196c2e5831f197e))) (q (q (w 0x217431688ab03da 0x641a488451b06 0x35344094d478342 0xd246a3831f062e) (w 0x351e00c83590cb6 0x17ec45687ef0b31 0x15544cb81151586 0x97c27489651c52)) (q (w 0x2f6c347862d04aa 0x145c4d28a091afe 0x204c4598d4d070e 0x172c6c1831f062e) (w 0xd6432d8349108a 0x17ee6a387fb0032 0x95412f8d851491 0x360c7598d029027)))) (q (q (q (w 0x22d434688450b96 0xc5c74549658bf6 0x1b9434f833e932f 0x2c7c410469f84e2) (w 0x204719889519be 0xa0c3de869f00ea 0x21142e583871dc2 0x641838d8310ba)) (q (w 0x22b234fc349132e 0x87411889650c9e 0x17ec45a80190d3e 0xe1a2fdc349132e) (w 0x22ac3168a491d5e 0xc5c18d85fb03da 0x641a4884510ba 0x17ec1aa89968bf7))) (q (q (w 0x26d21a4c3490032 0x280c54645fb83ee 0x1a7e1c2838713c6 0x2e345808b650735) (w 0x33141d948218f02 0xd24132832113d2 0x365c29048ab8032 0x28041738433189a)) (q (w 0x84414188b51d5e 0xe1c34f8341067e 0x29fc45589a9070a 0x22b4458862d0a5a) (w 0x1a7e00c83490bb2 0x385419f89e90711 0xc845b985c30bfe 0x1a6c11b82650bb2))))) (w 0x17fe00c83490d3e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,516155),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,1982497),(12,117660227911766),(13,139104060145845),(14,139104865894619),(16,130868802688602808906743815),(23,963883583378350223),(28,981886983818403975),(31,828755250840305799),(37,225993278109537287556041821817481411195216556070158342),(39,703177750375228977241928114187),(41,990879339733221515),(50,12215107647),(57,53199082445646305766228104),(72,1089958530797150351),(74,133051578507402),(75,132506722099376),(83,8670987648569691422859),(86,1515583),(89,927837191354318991),(90,16644497536),(95,16174735519),(100,936828446616682631),(102,708171221535739103332985470998),(105,14362001441),(107,19949416080169151672434694),(110,7969948304130679472264),(123,12550848575),(126,995394484165582994),(135,13960339598),(137,138555110064311),(139,1646737),(141,337600322000791245445422905627834130612280),(142,12550856885),(143,118208171581587),(144,41875550224940676663520618621694238746),(146,1058442681200779430),(158,76473450479738995181469900),(161,123615100178952994481725446),(162,1058466323049701515),(168,117570471193471488694116358),(170,102816283861146),(180,707150362641645626),(190,981886983952629915),(191,14228791503),(193,1974429),(204,1135040161568702587),(206,544755279439176704206725947536),(211,1085489020795486384),(212,129206173704365),(213,10551816850933027127318),(214,10551816850933027127310),(215,10551816850933027094542),(216,10551816850382935736334),(218,139104060121269),(222,8486466158589753508040),(230,986380138286637190),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,14905419600110310195234),(235,95117554827398),(236,99515601338502),(240,23757373539),(252,100067437764751),(253,1035927981531660455),(254,8486434611399444652182),(255,1035927981128999046),(275,10994736874783114616842),(276,10994736881380184383498),(278,1058448728715944075),(281,71030775169441384855855179),(285,9187568549024495247574),(286,837765199746654346),(287,70730646913613845308473515),(288,1053937981860438154),(289,1053944578930204810),(292,38690127728651067040612378),(295,9335137971074227364009),(296,11677450286),(297,11585104777371481120794),(302,96768768565387),(307,316949526353321210379183185946),(308,34088149114895),(309,10671538191),(327,153824246902122092289668271055942659096593),(330,1058442131310518414),(346,1378131176279400466),(347,1378133375302656018),(348,1080990366889271354),(349,103916399624367),(352,119309226336310),(353,1094478076094898346),(355,837769598330101906),(356,1089973376620331187),(357,1089971177462849682),(360,2028466291749515992488444611100712),(363,623996742093032377854448730280),(370,138554572284025),(374,102816283877533),(376,100949254004974105169363023),(379,279806791001833873330267201553),(381,9003105606939358675099),(384,102266997989527),(385,1035926882221416550),(386,132503433478190),(394,1085494517749383337),(401,86441553765684210439553055),(406,1085495617529675945),(407,11585104750433446281242),(408,11585104750433446215706),(409,38690127728650516680753178),(410,109411771653779054783848495),(414,63173790476715710519328904),(420,963870387493281878),(430,1139513522210095258),(431,1139531665762640045),(438,1139514620849135674),(439,1080962878159519856),(441,108202698242195238399959087),(442,8633923006042299809964),(443,1139543212648267963),(448,828759099734990987),(449,122406174417886809864421391),(457,1116996623987441784),(464,12550865077),(465,465523393786755840861655188370248951742470),(470,936862535436583047),(473,963874236656844886),(474,65289927305010855409795206),(479,7600878310819040469046),(481,1058466323519627465),(489,1049431081818857606),(494,12175328513094859710474),(497,856730678146176996341057290266),(499,990912328303599755),(501,5111781311225973615914001228234959),(505,70729687633364822512582806),(506,128657693171867),(525,12322920481182758551622),(526,12322920481182758551566),(527,12322920481182758518798),(528,12322920480632667160590),(529,981899631356141706),(545,76473229078273865528459464),(552,16711909521),(560,1522263958689046546),(561,1522266157712302098),(562,11142342353119804121105),(566,990912328102273183),(568,62568515887658852229988495),(569,9298140883638609731611),(573,102815746990234),(578,121510330286216),(583,13208413754460270772294),(585,95207631224151948569313340),(586,1040440927074992270),(589,131957100494959),(590,1540279456911474758),(591,1540279456911474710),(592,1540279456911376406),(593,1540278906820018198),(597,122408203798455938494070850),(600,136903762043084),(601,14564384972),(602,139103053750487),(605,316949526759176625790363615288),(606,16711885004),(608,16712081537),(615,12765696388745191374922),(616,12765696388745191374874),(617,12765696388745191309338),(618,12765696388194831515674),(622,138555110064257),(624,12802535827099206893582),(631,128106460790951),(633,247616118703174372530829410332),(638,9335147000265996673211),(639,8043748792322502131858),(647,500916415749506919409726149589796422803490),(648,2431061650217652661653033351068306131604725782),(649,37783101309046414865981457),(650,4746623651377128762795542876504094),(651,120409141239967),(652,139104597401805),(653,569509546642366776855586250911),(659,23757406307),(660,130307833077937),(662,15705358563),(663,1859799),(664,16242262243),(665,29922832695026112912244742),(666,1693423836756484184),(670,113810661957767),(673,264946673683342639256731623438),(677,1049465718582927530),(678,1507389),(681,133056142303399),(682,139104597409979),(687,16711811229),(693,136905372541104),(698,1117024664621293736),(701,63145347830456800377835441619514777626),(714,8634058125027579117706),(721,10671472667),(722,1010268484455713387924565647405),(724,2535600816102142132265419658395682),(725,13429734148749316948012),(726,16174743697),(733,9335169527061702738093),(734,86441110967258649601458198),(736,11745468573),(737,9298240006267967209642),(760,623994626214584623076549796009),(765,1040445325121503367),(767,1094492369409941590),(768,2028466291749516073564784185065478),(769,623995230898868868974619549850),(774,70730241049186287272222858),(779,1058470167917576331),(782,1139547061408850093),(784,134706416558269),(800,2203913),(804,1932092624492609558),(805,9335174031209676808397),(814,139104597409992),(815,2596457951153752811172501603975230),(820,102266796490815),(823,32340979549718945017839630),(828,9297807599670978142223),(831,1802447),(833,132505983975581),(835,16711590045),(836,1909596618937450558),(840,14351864145614343323654),(841,8486466158036507517062),(842,14315123789751604543522),(843,14942159955973048975366),(844,15089733908562725388294),(845,12550791341),(846,14832853192),(847,1053959972763607126),(848,8671005660219421343883),(849,3514655),(850,3547451),(851,2744635),(852,14647165183078376472610),(854,8043744286519219970071),(856,73148682903179255057121453),(857,3514641),(858,3252501),(859,247613398103517356856889745426),(860,1116991675178483832),(861,3416349),(862,3514653),(866,12617908281),(867,131957100691567),(870,70730241049204429214081162),(871,3350817),(872,1945625415956414526),(873,3187043),(874,11031603344631304355874),(875,96217939001483),(876,14647165200672710262850),(877,1139543212648005808),(879,3350827),(880,133056612122735),(883,2596450519886259794987226644168718),(885,21269940117222110271070761202089246734),(886,3186995),(887,8671005661869159088335),(888,1040445325188653191),(889,138554170359931),(890,499769),(891,114861530230040104836759632),(892,623994626214584604382704558251),(894,3547447),(896,272378244514438202784450207766),(897,1049465171377447046),(901,9335169526511544410281),(902,80273610948675),(903,133053592068264),(904,9298194954321929101383),(905,14942313105852063088706),(906,932341339932188702),(907,1035908187906162790),(908,15052993570294320398402),(909,133050705985670),(911,1080944184179867760),(912,262466865186225991416331452422),(913,3023183),(916,316949526353253673979106279450),(917,11585118278274758623261),(921,3187027),(923,86441110967250403264249873),(924,2231263150686837168278198202613777),(925,38690127728651067040546842),(927,10670530575),(929,1745104),(930,9298240006267967611082),(931,8634058125577939419334),(933,3514715),(935,76171292834334579537576138),(936,6899798441129537486876),(937,1116972981198831736),(938,1053922586415644778),(941,837771247731761298),(942,1802321),(943,9298244509318241714380),(944,2040035),(947,3416427),(948,309517351981630540618521722909),(950,10671570959),(951,277331515939597768003812868140),(953,139100771786924),(955,1035947774887977050),(956,120960977551443),(957,10551929453568162258970),(958,1053944579265749130),(959,69520134529876093897367686),(960,14765645969),(961,1058466322915647630),(962,6369256027706776000641441565368346),(964,87421711663243),(965,596753899983234829896209883222),(966,3514711),(967,136355885326525),(968,846779546028187787),(969,27808651491856696322809878),(971,2231218575172983211916749644677134),(972,9335137998014074421417),(973,319422685204933056862561189905),(974,9335151511563212128460),(975,14020088512500382261301),(976,103916264439862),(977,708167595791297905581151739926),(978,1090000867430719627),(979,1802329),(980,316949526353235657380768178207),(984,9335147007963584700620),(985,2039984),(1001,27112849507),(1002,14832836817),(1015,995415378242396298),(1016,1085496718383546573),(1030,38690238400125353480118301),(1031,2231263150686984742230787879026702),(1033,626472922447491476327232839853),(1035,810744701695393960),(1036,16617114724944771795730637837180223498),(1038,927821796849270862),(1039,188022327369750),(1040,1094503367077224593),(1042,8043618165941666365563),(1044,11611119761),(1046,623996742093032377856596467912),(1048,98968060395688),(1050,104576695564619044209549341),(1051,13758603409),(1053,1135006073687965820),(1055,12483674158),(1057,9335169527061300281544),(1059,6715263404610951700495),(1060,13577366650333038239821),(1061,8929215044004330766538),(1062,8929070911221921120426),(1063,9335151511563211866284),(1065,136903761993935),(1066,16980582608),(1108,1094506661450473502),(1142,131956832059503),(1143,1612349146718330915),(1144,7464508634271310528418447090122827),(1145,113813011112078),(1146,131956831797359),(1147,810744151738220686),(1148,3383655),(1149,932341341543014539),(1150,2231322579062277784227965575675918),(1151,3449209),(1152,138554707230843),(1153,1053937981860438159),(1154,8486484160886587252763),(1155,1860057023036375102),(1156,129207784546474),(1157,316949526759190140437536423992),(1158,1634877041667850302),(1159,3383611),(1160,3481959),(1161,2596450520792991237847125812699153),(1162,1058466873409683663),(1163,8486322025257252348046),(1164,119311240405195),(1165,133605024907350),(1166,102266796662930),(1167,3547423),(1168,1058448728514674830),(1169,747749032988717620942231429162),(1170,9150670554528803823816),(1171,1927611017446932542),(1172,2596450520792068715970015009128465),(1173,138554707361915),(1174,8670739917045080899614),(1175,10671472775),(1176,128657491705979),(1177,108202661326189092844003375),(1178,10551947470165694996494),(1179,11142315338119512449038),(1180,6125867112462660816647847711850510),(1181,1094477525801844870),(1182,8486484144393913065499),(1183,851282595832750239),(1184,1035947773545898086),(1185,1058442130840731787),(1186,1062978716085379211),(1187,2231218575475399152275542543384590),(1188,14497259677),(1189,1139543212648366288),(1190,14765744282),(1191,8633918497494601556122),(1192,16711319688),(1193,1704137),(1194,16174743727),(1195,16175005903),(1196,14429708430),(1197,14429708442),(1198,87421509877814),(1199,963867638781313110),(1200,132505715474608),(1201,113811198828698),(1203,118208171507848),(1204,6715330993791345016878),(1205,309519165923766794971609792538),(1206,55011991514685236757053486),(1207,3481935),(1208,8633918497494601515146),(1209,136905574121656),(1210,16175005897),(1211,3514703),(1212,2170443156859309931684232843091982),(1213,3449143),(1214,118208171483271),(1215,14832853200),(1216,3383643),(1217,138553096355963),(1218,27808651491857247890653213),(1219,3416379),(1220,10588980570453130428442),(1221,8855491084563197567006),(1222,8486322008206566809616),(1223,1134987379708313724),(1224,837749804301860922),(1225,1135009373028253852),(1226,8892389088408227872910),(1228,16980312271),(1229,121510733422799),(1230,1891582220427968574),(1231,2072783),(1232,16980353224),(1233,138554573168849),(1234,16980345005),(1235,2292184655900149302366533903925265),(1236,963873686364217430),(1237,1094487969752801310),(1238,44131105699797614385815567),(1239,16980336794),(1240,3481903),(1241,1053958323832209555),(1242,932341341542989959),(1243,896306371543924372040243961903),(1244,1433769),(1245,1139543212648169648),(1246,10588710351726105116694),(1247,153521491862174761384094679062),(1248,1139531116812337362),(1249,3449175),(1250,1292581477406097430),(1251,217903743633626957657296551958),(1252,2231280474593020521624332713320462),(1253,26296202859679909463449614),(1254,626472622208433566263493066932),(1255,927828394320977935),(1256,819735405792378934),(1257,96768768655499),(1258,38690127697123120131727374),(1259,12282224776),(1260,3547439),(1261,15235145885),(1262,2810191),(1263,626471413208682846405227020459),(1264,8855473062466562695215),(1265,16979976365),(1266,139103053766856),(1267,3416445),(1269,71032730812578761746538634),(1270,120410416078987),(1271,113812004135051),(1272,100063880265782),(1273,103916399698044),(1274,1135006074023149614),(1275,932341891634380959),(1276,139100771729562),(1277,2028466291749552967052931537059858),(1278,963869287847886934),(1279,14315123807345938333762),(1280,4612194984014522073136),(1281,1139542659670909103),(1282,2028466291749516060052333485178886),(1283,10671571091),(1284,12550660243),(1285,12550840490),(1286,986391133402873998),(1287,9335169527061635563693),(1288,842260551895662682),(1289,128658297176175),(1290,13893214406),(1291,1058467422225785007),(1292,932341340804694166),(1293,132503769120943),(1294,38690127589032329954451478),(1295,1085466478122467475),(1296,73450951463264431780536494),(1297,12507189738243388162054),(1298,3416411),(1299,1134993976173994014),(1300,15532653963203970646054),(1301,1135022013384884302),(1302,139104395960529),(1303,18278507730427779008354614304986767374),(1304,8486488679886492393677),(1305,2941271),(1306,113813212225695),(1307,16174653597),(1308,16980517037),(1309,2231320098345942469635742246363153),(1310,954877484105007302),(1311,1482931),(1312,121510531891336),(1313,990912328639307915),(1314,2028466291749516073565333873770506),(1315,109412398870107956041179215),(1316,8929070911222122463402),(1317,1080992564033478686),(1318,1040432130981970062),(1319,1035941174596984862),(1320,1053955573106466846),(1321,108203325476542386792874022),(1322,1058470170803527855),(1323,37783212016549500539093052),(1324,12282306719),(1325,272361317486784133336708333582),(1326,9150670557827942449320),(1327,126457662529583),(1328,8486340030308973068315),(1329,1058466322848104590),(1330,316949526353118533551269265422),(1331,132505715417264),(1332,3481969),(1333,16175038679),(1334,11812577451),(1335,792729753094414482),(1336,1135039063399211180),(1337,1040445877024571527),(1338,139104060407995),(1339,9298244509318241452204),(1340,76171219020309195453202601),(1341,14497161361),(1342,8486484158686758821927),(1343,117659958689855),(1344,9298010295746184970396),(1345,316949526759163115541237317688),(1346,16107044950),(1347,835670),(1348,14362132566),(1349,102816753819802),(1351,272363433217689461274695614478),(1352,11811659833),(1353,2028404384168011861222355525255174),(1354,747749033136291575730863915022),(1355,1441855),(1356,6899911031670782967944),(1357,851279846583746704),(1358,16175038609),(1359,2039894),(1360,983126),(1361,837766849148313759),(1362,704566),(1363,932341340804661275),(1364,990912328639324365),(1365,132506722107567),(1366,936862532081139847),(1367,316949526353118533551269298198),(1368,1135007169910759478),(1369,8633913992245169733770),(1370,1117024662808698958),(1371,9150639005139001606187),(1372,132505379938511),(1373,98967590625448),(1374,108202919603130169624551471),(1375,16242229475),(1376,1117024664687747178),(1377,113810125013127),(1378,316949526353325740368700358698),(1379,129207784136843),(1380,9335137998015349260457),(1381,1058466322848465038),(1382,1117024663614005338),(1383,65893098771575330949005467),(1384,76473450479738993235148974),(1385,133056612221051),(1386,1139544862318485724),(1387,15827788350986566361114),(1388,8670987648019868516461),(1389,466993),(1390,21270122686145945190466385291262689327),(1391,1053962723153666195),(1392,74962403921718345767469234),(1393,133052987965608),(1394,990912328639144083),(1395,131955220668463),(1396,3481963),(1397,32644945066126123295170586),(1398,139104060407989),(1399,1139531663749259406),(1400,103915594293390),(1401,96218677321870),(1402,69521130771167260804972683),(1403,96217938968721),(1404,8633913992245169840270),(1405,8855419025868774957083),(1406,4746653365566915466453483746058440),(1407,1117024659587473438),(1409,124806650757288),(1410,1085481323139809415),(1411,1139543212648366292),(1412,10671538203),(1413,4722848401019082522671),(1414,1085497268072218825),(1415,9150670557278186635437),(1416,30226318708694410943070226),(1417,14698545352),(1418,14698610895),(1419,272377940512005791109817221134),(1420,8620605974427450418953501048176688),(1421,1117024664419311718),(1422,1058466323049865370),(1423,13892837511),(1424,139104597278907),(1425,626470808524551736640463814860),(1426,14020088508102268911676),(1427,13577366650333239574576),(1428,3449191),(1429,133052451061917),(1430,886434587192676242981432901662),(1431,121510599164104),(1432,936862535503962271),(1433,9150670557827942711496),(1434,16174973137),(1435,111225898279992691517685777),(1436,124523824041339880718663760),(1437,932356186829086879),(1438,132505044336838),(1439,1482928),(1440,1080965077316993168),(1441,2028404386284037923462673126735878),(1442,16174768301),(1443,986403230916870298),(1444,14497259731),(1445,94906506713487256108621874),(1446,9298240006262598221958),(1447,16980312221),(1448,87421510361227),(1449,1769677),(1450,73450877460084016599351430),(1451,828759649557856404),(1452,87421577486478),(1453,10671513742),(1454,14698143891),(1455,12550660253),(1456,102815948423322),(1457,1507501),(1458,1802441),(1459,16980336841),(1460,139104060383445),(1461,1022419930287661190),(1462,842269349062525062),(1463,8855473083357954695207),(1464,8634058098081557733406),(1466,65893357062023359596052636),(1467,12617969311018801094687),(1468,10551803340134145040406),(1469,316949526353118546747019640854),(1470,1058466322915647686),(1471,139104597270716),(1472,6715263390866586460175),(1473,6715398548333900587023),(1474,304559849242337851056201089046),(1475,8486322025807343861928),(1476,120410617782426),(1477,4612194984016132833342),(1478,14765629585),(1479,36558212004161491914938663126840893454),(1480,38689574245281106435366974),(1481,316945898874683429706256343062),(1482,8634067138824709456076),(1483,1135037413930541228),(1484,986391685037965471),(1485,8670992143371883397274),(1486,63143218390389519911965298827442487382),(1487,13356005721448725102666),(1488,10551929453568162258958),(1489,72542375296441073282678928),(1490,1777868),(1491,9298244509318241820880),(1492,134702725243050),(1493,1873567821918486590),(1494,133603213615274),(1495,900821639964467334),(1496,1139543212648267957),(1497,12349415569),(1498,9335169527061367455956),(1499,6774919088359350094993516634128398),(1500,26599578080272879938953242),(1501,16980050077),(1502,12282306705),(1503,16174735529),(1504,1540279),(1505,316945898911707530491018469405),(1506,12765561280206010277917),(1507,12550865053),(1508,8117544760973053870220),(1509,7600842272124739649670),(1510,139102919286943),(1511,810742502202261534),(1512,16980517080),(1513,1062978719844114637),(1514,9335169527061367455961),(1515,16979984541),(1516,16174776465),(1517,103366643671194),(1518,93694038682141518159069203),(1519,132506990485703),(1520,8671005660219488985293),(1521,8671005660219757420744),(1522,6774904225824438300009259652792334),(1523,1441849),(1524,15637807273),(1525,255041945181199821217651351566),(1526,16174776489),(1527,1704025),(1528,10671472663),(1529,132506722107537),(1530,1085496716772851885),(1531,129207314825421),(1532,1094504467595583690),(1533,12765561280205473407007),(1534,1085496717980950733),(1535,9150670557827942744264),(1536,9335169527061367193780),(1537,11437373169657520209951),(1538,12215238719),(1539,102266258841655),(1540,109412288176132714901774413),(1541,1139544312226996437),(1542,8707921672962785812686),(1543,2072721),(1544,136355885252787),(1545,76473192009122789901680778),(1546,139104530301141),(1547,139100771664026),(1548,12766142253354638237722),(1549,73450951463264434129682638),(1550,1089975025887764626),(1551,8929066404872709161106),(1552,9335137988668561154249),(1553,10604036126),(1554,1089984369185923153),(1555,1090000317138518221),(1556,16175038676),(1557,16980336856),(1558,16174940305),(1559,1974473),(1560,9335151511563211866289),(1561,132506923262127),(1562,16980336848),(1563,8486479672687237652682),(1564,1135039612953878729),(1565,139104396075209),(1566,599233709292125307270466224332),(1567,1058466323519676623),(1568,37783101309046415067316241),(1569,71032730817082911062605962),(1570,1135039612953878697),(1571,1103511116020621519),(1572,16175136941),(1573,114363102224523),(1574,9003105586046356021395),(1575,2039996),(1576,121510599155912),(1577,1909594969066029115),(1578,1094495119531794579),(1579,826975079292582900564385734695),(1580,1058460275534569670),(1581,1139543212648243404),(1582,7600896314770914394139),(1583,113812742332555),(1584,86441553801713007995387935),(1585,851282596369686674),(1586,15906242733),(1587,4612194984015730008106),(1588,132506990731433),(1589,1094477525197996179),(1590,2535600817311215543840439949131810),(1591,86440483710397902728937489),(1592,9335169527061703000269),(1593,626472622208523650349258932396),(1594,129207314882775),(1595,1704140),(1596,50183103494236468530076297548616032270),(1597,1135033564565299302),(1598,972881435710365846),(1599,1427417852168333696718894947099518822244433951),(1600,761937),(1601,6715331000391569465398),(1602,6715330993793694294070),(1603,1058448728716075162),(1604,1094503917571096746),(1605,96218408689806),(1606,114852675792881974466011165),(1607,797232252337733780),(1608,1661898639432073278),(1609,837769594638655542),(1610,123615100291544634567647238),(1611,14832697501),(1612,102816485294234),(1613,792729753027223687),(1614,139104060350652),(1615,15503638582),(1616,12214648886),(1617,72846451542859436610936974),(1618,1292580927314640918),(1619,1135028616763613340),(1620,819754099772031030),(1621,1058449279075868826),(1622,819750797277257782),(1623,1085463729074946190),(1624,132506990739631),(1625,932356186829086859),(1626,132505044336782),(1627,8486322025257252274310),(1628,139102986346675),(1629,963869288116355158),(1630,896312544523829383),(1631,102816753524860),(1632,6899902026121131114550),(1633,8670987648019868237962),(1634,1441961),(1635,1384593),(1636,1540277),(1637,1482909),(1638,109420847456375717147140143),(1639,12349513885),(1640,851280396406726710),(1641,8597119600884155211944),(1642,579416089308092343225110610058),(1643,139102986313901),(1644,1049465169229701254),(1645,1040428282691272873),(1646,851283146125410358),(1647,103366643761299),(1648,66498447057536491931697290),(1649,6369300612288459218998474782474287),(1650,1932092074401251350),(1651,12416548918),(1652,86447125308449252069998639),(1653,136355885244596),(1654,1103514961828012178),(1655,8855274911783164182555),(1656,138553096478876),(1657,9150670557827942441133),(1658,130870278536229392593797134),(1659,98416425255046),(1660,70730204160225930347012234),(1661,788210208669253766),(1662,1135039063399309484),(1663,12617916585),(1664,8855283929428987838608),(1665,316949526353118542348436193318),(1666,8855274904080005603375),(1667,129206173646957),(1668,129204025663563),(1669,2765619113909119138998168818526523057150558264),(1670,87421308977206),(1671,129206173147179),(1672,136355885326520),(1673,113810125070475),(1674,9298244509316563935374),(1675,11585118260682304167978),(1676,121510062317725),(1677,121510532079773),(1678,1085496717980590253),(1679,111225787599531549741875280),(1680,119310971920584),(1681,98416962224275),(1682,91819892392071),(1683,995414828620832910),(1684,121509995208846),(1685,13892837521),(1686,1507377),(1687,2596450520792068715969465119096849),(1688,14832836765),(1689,12359813982525927768102),(1690,11585325460900115079194),(1691,133052786663440),(1692,16980582641),(1693,98967926202503),(1694,102816082534545),(1695,810746351097077906),(1696,2535581007247460636867287574519822),(1697,6863008549519725232191),(1698,837768498281513018),(1700,986391134678106271),(1701,76473450479738993033724076),(1703,11745353863),(1704,981886985562701887),(1705,98967926202510),(1706,5801299032739074808421307413430298),(1707,101716571013289),(1708,76473487157030168680571050),(1709,10603716638),(1710,995415378779332754),(1711,842269349196808334),(1712,70729023469513376347185294),(1713,132506722140336),(1714,936862533691826311),(1715,1139543212648366256),(1716,1035929631335964806),(1717,69520060742900351029821599),(1718,30831298194872739230449698),(1719,12322906976431257542726),(1720,1802444),(1721,280423578098762286547214384311281157136406),(1722,112712559599764),(1723,788217355763310608),(1725,1121524962492252266),(1726,986391685037899935),(1727,103366643671179),(1728,1135026967362044060),(1729,963870387493060671),(1730,1139547611231781052),(1731,7600878270131204579382),(1732,14497022088),(1733,16711549097),(1734,188030850195478),(1735,623994626140594960057253593254),(1736,8043708243427744768027),(1737,16980074672),(1738,995413179554291858),(1740,138554706452539),(1741,6457072074813548388382),(1742,14228791441),(1743,96768768532615),(1744,111225898279992691584794671),(1745,995405479415865374),(1746,8633913992795529773222),(1747,1053944579802652841),(1748,13577348635934797389872),(1749,121510599188622),(1750,139100771778736),(1751,139104060244156),(1752,1121528814205984944),(1753,132505916866772),(1754,1562819447629922366),(1755,12765628834750780792858),(1756,1080994218401956011),(1758,596757829582484924594896044208),(1759,113813010899089),(1760,1135009371282956318),(1761,15503441950),(1762,12282355881),(1763,1080981022584717456),(1764,139100570378413),(1765,9150566931049000927325),(1766,128104850071694),(1767,7969822194542872494214),(1768,1089990967061094493),(1769,972869888153559174),(1770,8634058125027780444298),(1771,6936818041062713122950),(1772,16711639197),(1773,1085467577835462710),(1774,129758144315435),(1775,819754100107386934),(1776,14698127514),(1777,8486340029207381065789),(1778,14430109900),(1780,900812294585450633),(1781,7822360836893427728552),(1782,10671497351),(1783,1117027411990913211),(1784,1058466322848276625),(1785,16980050101),(1786,120408268595339),(1787,1117025763930808425),(1788,9150639029324163661929),(1789,136901815558313),(1790,1058449279075877039),(1791,936862533154881671),(1793,9298240006267967250602),(1794,8855148803289835233310),(1795,108203325476542386793103398),(1796,1058472918575866025),(1797,981871590655615111),(1798,8080516174183870578843),(1799,8486430102296889712670),(1800,34712091304463106909074894199083984928931418800162),(1801,1769641),(1802,8375664084311025746090),(1803,1053941280395296874),(1804,810742502202146832),(1805,927840490828922958),(1806,8486430115490425069607),(1808,981870484633411611),(1809,1135039059975954544),(1810,11437373169657520111647),(1811,16712081577),(1812,139100771729578),(1813,1089984369185382415),(1814,8633913996085943459883),(1815,70729023428980979902242951),(1816,711654509138894875),(1817,7895918111459421577231),(1818,6863008500583537827867),(1819,1035926881885814886),(1820,37783396502000237560561704),(1821,23878056036510077672480790),(1823,114910240563337),(1824,1139539913509281994),(1825,109412398870107956040917039),(1827,12617900177),(1828,113261912113215),(1829,12617883793),(1830,12322888959833724805134),(1831,113812943659143),(1833,1139543212648169617),(1834,792729753027199111),(1835,9298239976027773534337),(1836,8744598960837414461610),(1837,13959405657),(1838,1058470171944280203),(1839,27112816739),(1840,130304208887976),(1841,123617129618052973334986786),(1842,4665464295148688608783003817214086),(1844,4237642504635109554163058745624980222785298480),(1845,96217939001489),(1846,1058442681200550027),(1847,1121498023853416620),(1848,932341891634380939),(1849,87421711687819),(1850,604188190085763263703031169171),(1851,8597218666330316988586),(1852,132506990280849),(1853,1085496716705767594),(1854,1135039063197180016),(1855,14497210513),(1856,118761282838673),(1857,14496800913),(1858,1286289),(1859,87421711704206),(1860,11437733460926244732950),(1864,1094478076094881946),(1865,1035948325181448397),(1866,126458535788751),(1867,9335137990317962666160),(1868,9298280541410641150081),(1869,1135039062123438192),(1870,96768768688143),(1871,810742502202245148),(1872,117110606110860),(1873,1802385),(1874,2072757),(1875,9298244509318241558704),(1876,11437787504121773080598),(1877,767579650770305587601245257750),(1878,247607957310063223079140941863),(1879,98967926169768),(1880,128105185681579),(1882,86441110967250403264217105),(1883,133056611958907),(1884,842272098311536794),(1885,139103456174248),(1886,1139544862251368629),(1888,138554170097787),(1889,9298140900131283918875),(1890,16711647413),(1891,1053944579600900150),(1892,8855491099955487432747),(1893,108211921645767737538560038),(1894,1532085),(1895,10671595667),(1896,1135035759562022942),(1897,1080963428250927248),(1898,7600896314764337471503),(1899,8855364976073895190575),(1900,138554706968699),(1901,12550799517),(1902,1135026962529476624),(1904,12550774929),(1905,133055538217083),(1906,981886985562972214),(1907,981883686357368922),(1908,8855473044873370263623),(1909,9150566947541339070491),(1910,1139513522142937256),(1911,6125886925546811459961799005560870),(1912,16979959953),(1913,16711491729),(1914,6125881977415719326687508350492710),(1915,16175038681),(1916,132505983910064),(1917,9298212957725321977899),(1918,12281905238),(1919,981897980947685454),(1920,71335294263840300300902575),(1921,8855504605810728960144),(1922,837765199746654367),(1923,120407194738827),(1924,86440483764441098257408014),(1925,1053939631262097546),(1926,16980041909),(1927,16979828785),(1928,2596428235152164041323519588573198),(1929,76170813065839330475040839),(1930,1135035758622498832),(1931,981886983012835344),(1932,594281947880267333963476230187),(1933,1974492),(1934,8929160991461879169102),(1935,8043618171438351753274),(1936,12323366350190788861966),(1937,73148129640485127041220817),(1938,111225787635561995961163824),(1939,8928940290337905131654),(1940,1794193),(1941,100949475365900790123339790),(1942,133053323509928),(1943,16241860780),(1946,76171182140359338062487722),(1947,66799645463243525362647176),(1948,1080982671650783376),(1949,8928940290338240733327),(1950,133056612319343),(1951,972876485961629832),(1952,8855473082262470590575),(1953,18777576701134023085108243480986230801),(1954,12550856861),(1955,14832836811),(1956,12282405021),(1957,1085484072322023622),(1958,91277847339953085911261201),(1960,16980459677),(1961,1292603469987692606),(1962,8855473063568490938479),(1963,316949526353118533001177907214),(1964,129758143275051),(1965,1080983769819603056),(1966,9150427321111833264248),(1967,626472622208528154501192302766),(1968,9150670557278186627245),(1969,1035941176476033082),(1970,1053968767246000158),(1971,1135020364050055227),(1972,76169927532036406706036751),(1973,856725236946700783730016108570),(1974,1090000865753120874),(1975,120960776265929),(1976,7637740263871517638790),(1978,8929291605748087439565),(1979,1499264),(1980,16241836095),(1982,8855279415932480438384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574514 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xecc2e18e09157d 0x22ae34d823706b2 0x17fc45589a9067d 0xd242ec869f046e) (w 0x37ec55d43498032 0x8ac42782e118e6 0x77c30c884e8bff 0x17bc21285568c33)) (q (w 0x6d4600442584fe 0x155c1e0802e836b 0x15a40f9831504fe 0x17ac72c8a76862b) (w 0x22ae4bb89268d3f 0x34c0a081751aa9 0x155c0fc842e915b 0x27f41d98ec492cb))) (q (q (w 0x1a2c4598b451c4e 0xd645f689fc932f 0x26a61a488af0032 0xd244578b450031) (w 0x2b846268d9493d3 0x2c8402e85af0482 0x184c714835d0aaa 0xd644f489a9057e)) (q (w 0x22c41a488af1a72 0xf64562435d8032 0x50a4d4c5cf0caa 0x50e0d681af020e) (w 0x120426c80eb08dd 0xecc1548be888df 0x27a600c8349115e 0x1a8c4564a8d870e)))) (q (q (q (w 0x9b432886e9114e 0x246c2ea81ed1a06 0xafc19f8341043a 0xa94155891b93fa) (w 0x22d44cb88b110ba 0x641a488af06ba 0x8541418a7f13d2 0xa7c12849e9951a)) (q (w 0x22bc53f8a8d13d2 0xd244af49e98692 0xaac1d9891a92bf 0x22c442e82a9054a) (w 0x22bc1ae88b5132e 0x360c14180190692 0x248a1d9c95f108a 0x16cc65d491b8baa))) (q (q (w 0xbe2491c467172a 0x194436886fd17ce 0x265c2f58923114e 0xabc0f685d506f2) (w 0x114c3c5844f166a 0x22c41a488af0892 0x27a41ae88b50032 0x22bc2f7885d0766)) (q (w 0x248e1d989e90692 0x9cc03a81b91c65 0x2e724afc345043a 0x2d1448384f10f2a) (w 0x229c17686510fba 0x257c0a088ad1aaa 0x265c06989d9123e 0x137c1ea841c85db))))) (q (q (q (q (w 0x1e2c44a84670102 0x25c6b1843308a6 0x1b4432888a70bde 0x265c05b82ed0e5a) (w 0x1ef422b8bf285db 0x248c45a82ed85da 0xd24457835d1162 0xde41d989e90032)) (q (w 0x137e42e81ed0baa 0x7b426f82bf05d9 0x22c41a488af0baa 0x27a41ae88b50032) (w 0x2a2442e83790766 0x30cc37c869e85db 0x22bc1d9835d13d2 0x6417688450692))) (q (q (w 0xbb651388088033 0x219c1c38cc91bb5 0x32a21a4c86b0d1e 0xd946ed8369198a) (w 0x1a2c436868f10ce 0x2cf21a4c34910d6 0x1a7428f435d99a6 0x407b88568767)) (q (w 0x6f42028afc89bf 0x1be620284288d3f 0x9c41398f191a09 0xce439d88568f17) (w 0x1ef60a08347043a 0xbc23eec07f145d 0x1c62422c6551156 0x3aba38cc437086a)))) (q (q (q (w 0x21761c383850422 0x22560558cc10371 0x22b631685310aad 0x155c2f38dcd0ae9) (w 0x2ac49745758c4e 0x2ac24a8cb69247 0x335402e86d6892b 0x248c44a80ab092a)) (q (w 0x76c64f81fe92bf 0x10c403082431566 0x248c44a80ab12be 0x257e64f8cb6912b) (w 0x225649180ab112a 0x257e49180ab12bd 0x8e44e880ab16b1 0x6e4491889512be))) (q (q (w 0x327c48b48958156 0x27440dc81bb00ba 0x3952491c11516b6 0x248c0dd495f8536) (w 0x1fbc2f285969247 0x147c291886710ca 0x216c1608c850b9e 0xc646f9886c932f)) (q (w 0x17824f4c3490d1a 0x1dd45f2841d1a12 0x27a4493890712ee 0xefc1498ca910ce) (w 0x9d44cb8299053e 0x1d444a885b0506 0x5b40b78ee510be 0x137c052809f13a2)))))) (q (q (q (q (q (w 0x327c6b543bf9246 0x1ef61c383890f7a 0x216c3de85d31941 0x5b40b78ee5112a) (w 0x248c052809f13a2 0x146c73747bd877e 0xd241c383890c4e 0x249a1a4c3bf0f7a)) (q (w 0xefe2e983a50c92 0x27c1a48d0d036d 0x103c0cd43499246 0x1a7228dcce10a42) (w 0x281424e464988a6 0x225626284dc8f7b 0x148c29084c31341 0x10cc29188950866))) (q (q (w 0x265e4a989a09247 0x27a60b181670e3d 0x161a4fec5c5124d 0x2ee44344587921a) (w 0x2764368490d900e 0x28be7668b74944f 0x21a440380111741 0x22f40ab887a94ff)) (q (w 0xd043c784e29513 0x18942fb85f5151b 0x98c3358b968bef 0x2b1603a89d48cd7) (w 0x2bf634685c7124d 0x3b4a580c29b19b5 0x398259ecb3f1406 0x2cf40da8a490422)))) (q (q (q (w 0x2dce1ac8387070a 0x1284251847708c5 0x3b6427c8ee2973b 0x3adc1128d0297d3) (w 0x239a5f6c87d11b6 0x1a3434588e10982 0x300661d89a097e7 0x2ae44f28c4715a9)) (q (w 0xdec6ad4c47888e 0x29e1f480a6989b 0x2b8a639c4b71855 0x2b8a642c2a50552) (w 0xe1c1c2821105ce 0x32ee69b827c85cf 0xd0c5dd8a8b10b9 0x29fa5ddc15f06c2))) (q (q (w 0x1f44a34cd38156 0x33562858520928f 0x24021bbcc0106ed 0x2e8c5b94c01981e) (w 0xd641c3838510aa 0x9941bb8c010b6e 0x2dce771890115a6 0x24045b9899714e9)) (q (w 0x204c0da4b739dc6 0xe1c1c282e71eee 0x3b8c1ac86750aaa 0x34041c341b59202) (w 0x2c822aac5031b3a 0x6d42db855505ce 0x9941ac837716e6 0x6d64808ad31dc6))))) (q (q (q (q (w 0xa7c14e8b3d1a7d 0xd647148dfd19be 0x82c4904377846e 0x21422aac23704fa) (w 0x2b4c77181b506ee 0x34434c41b59202 0x4ec1e88b2e86ef 0x16c21143d1826e)) (q (w 0x12fc26188428847 0x204e52483848b6f 0x2e82480c08f0841 0x69a597c10b194a) (w 0x2cdc3d64b3d8faa 0x27846204b73900a 0x233c46b88d10f86 0x202c4c585de9747))) (q (q (w 0x214c42a498b900a 0x141c1af48539332 0x30061df88d286bf 0x32967608a13124d) (w 0x235a49acf531269 0x107a670c8770ca6 0x2a2c55d4d018876 0xa741c44a8b841a)) (q (w 0x155c2c588ac9a8f 0x31a40f9856919b6 0x6846268f56915b 0x33ec02e84949a9b) (w 0x258c0dd80e30066 0x356c59d80ab05de 0x2cee17780f6892b 0xfb467dc53d1321)))) (q (q (q (w 0xc44c84d558002 0x44b181bb00be 0xd8c0ce4d798156 0xf844b18181199e) (w 0xa04030877d07d2 0x2ac6a982931af2 0x2d644b1419d853a 0x2d6c0ce477d8156)) (q (w 0x1a1c43f419d8156 0x15642ab88770ab6 0xcc6b284330bc6 0x1d240dd858f14d2) (w 0x26446aa84d30502 0x17c1fa88750302 0x1df44b1814109b6 0x354c43d819d09d2))) (q (q (w 0x1a0433d8283053e 0x41ea80ab0d0a 0x9fc0008cfa833b 0x2ac0ce827d00c2) (w 0x2ac24a8b3b16b6 0x30141778e491ab6 0x3ddc602419d85de 0x67426f44958cf6)) (q (w 0x1a1e33d8f76833b 0xc349419d833a 0x17452686929677 0x293631888a08d27) (w 0x684032c68700c9 0x14a46d7419d833a 0x36e2294c8f3085a 0x14a41fa8a75080e))))))) (q (q (q (q (q (q (w 0x9fc6a982e10682 0xd6434d8237109e 0x101e3078c3087eb 0x14a61b7868f0d71) (w 0x13745de8f0d1de2 0x1a1e4cf84dc8c1f 0x2ad2427c68f11cd 0x1a1e3158f770d0e)) (q (w 0x1ae4479c68b1075 0x2fce5f988e896b3 0xa946788f4916b1 0x30dc1f581a718a2) (w 0x3ddc22489570a42 0x1a1c31b862b0c6a 0x251a0d3c687177e 0x30844d043eb828e))) (q (q (w 0x11244cc8c350a42 0x69e34381a7128f 0x2932343c68b1145 0x23cc1c941a7834e) (w 0x116c5c248f386a6 0x12f47b78b229333 0x24ac526c39b09f2 0x2a45824b2395a6)) (q (w 0xbac1a081770e36 0x2e1630f8c110736 0x31c45ca84831879 0x24ac27c8ad2980b) (w 0x120c2528db29823 0x30446388b95180a 0x2ea2252c92b15a6 0x187c55c8b851896)))) (q (q (q (w 0x2bbc4af88f68c3f 0x2b94521871b0152 0x31c430f861b0906 0x122c280861e8907) (w 0x24ac56984a50906 0x2c844958d391d6e 0x2b4c27c8eb71256 0x19d405a44839256)) (q (w 0x129631588e70c76 0x1846098cb90595 0x140627184e51366 0x5e419c85bb0481) (w 0x77c6ac42418a02 0xdd4170884c8a03 0x358a2ddc5010ce2 0x9042dd432d865a))) (q (q (w 0x3adc56984f906b2 0x34e425284831256 0x5e438d42419256 0x36e4333833e8907) (w 0xe543ce8bb519da 0x14042df44a5872e 0x13e425245bb9b72 0x145698a9f094b)) (q (w 0xbbc4958eb70482 0x12441cb8a4c8b7f 0x24ac1ca8ad30b7e 0x24ac56982ef094a) (w 0x129600282411d6e 0xe5433a8b230169 0x18dc2528869072e 0x6e2252c4a510d2))))) (q (q (q (q (w 0x16ec53a45bf814a 0x2b4c25289e50482 0x29d22ddceb71256 0x24ac56984a513ca) (w 0x27942dd8f751d6e 0x12964958ad3094a 0x12944958c7315a5 0x129433a8f76894b)) (q (w 0x120e0bb8482894b 0x9942ddcf0b070d 0x120c4958359182e 0x186e5698eb7094a) (w 0x186c03084f909c9 0x1294241892b182e 0xd02030cad31d6e 0x9441ac8c170bfe))) (q (q (w 0x1a04252848300c2 0x90475b892b15a6 0x90615085ee80c3 0xa8633e83a5171d) (w 0x182252c4d7094d 0x12bc57044d78c62 0x3b04030861108ce 0x33ac32e44af9262)) (q (w 0x27041cd840d15da 0x13e428f8b65095e 0x12f2257cec11262 0x13e428f84af0c96) (w 0x30d44988ec100c2 0x280a257cec11262 0x174785885d053e 0xd6471483870682)))) (q (q (q (w 0xc5c42e45ff895e 0x385a308c385067e 0x9944fa82990c9e 0xd4c18d8e168c37) (w 0x193c4f9461f86aa 0x186c1c4861f8c3e 0x12ba325c35506a6 0x5d44a7461f8c3e)) (q (w 0x1f140df8ed10cbb 0x1bcc3f18e17054e 0x202a333c4af0bfe 0xa9c3e681bf0cba) (w 0x199c32787eb1076 0xd5c325861f0712 0x17fc379835306aa 0x12be2578611095e))) (q (q (w 0x187e3aa864f131d 0x1d42325c3990fe1 0xe643d8465d82e2 0x1d461bc891a8ccf) (w 0x3c223cec5d71201 0x172468047b18002 0x1c062ea87008fe3 0x1da2480c5c714a5)) (q (w 0x24366476989e2 0x23ce1ac88f28d9b 0x2eda48dcaf50379 0x35040ce492b91da) (w 0x257e1f28e40929f 0x2e4a1bec37d0f2d 0x175437347978002 0x26ce1bd89be8dcf)))))) (q (q (q (q (q (w 0x17c2492c3951249 0x44bc45f18432 0xcf61e6833c92f3 0x1a4a2dbc4c50b6d) (w 0x1a3432f469380ae 0x26fe3478adc8cbf 0x1baa28acd5b0a29 0x4641da46eb8b96)) (q (w 0x50e1bd8142876b 0x211218ac29b0629 0x292c4c5437b8b9e 0x46e172811a908b) (w 0x10b2172cf551a15 0x32ba4c5c44b0136 0x251611785b3128a 0x13724f2c23704f9))) (q (q (w 0x1a3c25d4a439d32 0x1b9e1bc86e68977 0x295a525c5d5162d 0xc3494a4d8b8a) (w 0x197e2e2865e8d27 0x46a4dfc5cb137d 0x18bc00c411b8c76 0x135c030877b14a7)) (q (w 0x344428f4a57895e 0xe142438dee94eb 0x217419f448794ea 0x18940304a7586aa) (w 0x29d60ef8a7495a7 0x2b7618d8317000d 0x1e9c5bb4a7594ea 0x2b8226cc45b09b2)))) (q (q (q (w 0x2b4c53a84d9090e 0x18452b86c11386 0x5e40bb861f0282 0x5e62488ec10de6) (w 0x2b82243cab110c9 0x1bcc7608061151a 0x29041e6869c89b3 0xd0428f852313e6)) (q (w 0x295e5bb84a913e7 0x229475a80c90f99 0x187c201840907be 0x2e9434e83e709ca) (w 0x42c34089f30986 0x247c5d0807508d6 0x136422d8a570e82 0x18476081790922))) (q (q (w 0x1bcc25784d7090e 0x3b0426289f28193 0x135c24381790de6 0x331c00540c98192) (w 0xd044b8835506a6 0x135c24381791d82 0xd4c75c43df84ca 0x39f44678341188a)) (q (w 0x19f41be846503da 0x1b0c4d881791d82 0xf7c3e2807d035e 0x121c08580c90c9e) (w 0xdf6257868109ae 0x3b041be821d0689 0xdf626b848702f2 0x326a1efc5f70c09))))) (q (q (q (q (w 0x1fc59743e78c36 0x2a472a4409874a 0x10241f387c489b3 0x11ac30f84d9113a) (w 0x14b446783df08b6 0x8d437984af00c2 0x186c064864f1576 0xd141a0825706a6)) (q (w 0x3b0426b848702f2 0x18b4340837d04a2 0x18426b8a5300c2 0x8d42df861e8193) (w 0x5e676086f302ea 0x95c0bc89030371 0x3b440ba83451732 0x5e676086f30192))) (q (q (w 0x31544b88b8907e5 0x5e4004846b0222 0x3b44379817500c2 0x23aa064cec10192) (w 0x21ba0bcc8dd0c9e 0x3221bec88b0cae 0x332c42e40c98bfe 0xfce0408e4c87cf)) (q (w 0xe1c18782a516b1 0x2972187c4dd070a 0x18c45f9440984b2 0x135e05a84f9095f) (w 0x139605a84dd1e36 0x1f1a2dfc1751299 0x2e522fbc7cb0d1e 0x30a4227847f18b6)))) (q (q (q (w 0x18c44e6447f986a 0x2d9423f860f1b8e 0x105461a851f1e1a 0x135c27280b5034e) (w 0x230434588c289af 0x1f3434587ca89cb 0x17dc51c83048bff 0x2bc418246578bfe)) (q (w 0x94432b8e470c1e 0x1d40d3808f00fe 0x1540c046578cf6 0x2f3c1b581b916b6) (w 0x2cfc1308b5911e6 0x115c1558bd90196 0x98626b860f177a 0x2042ff8f0d1c31))) (q (q (w 0x195c13081a7060a 0x942481cbbf00ea 0xc3c0408257195e 0x2efc4818a390bfe) (w 0x195c130867b034e 0x278c294430f80ea 0x20478682511b8a 0x98418785f709ba)) (q (w 0x1d40d3867b0cae 0x386403f8bce84c3 0x20047078900861f 0x195e3fd8809100a) (w 0x240e1498af1070d 0x17b2130c2610169 0x25c6152838704c6 0x273643f868b1101)))))))) (q (q (q (q (q (q (q (w 0x1fa2270c4e109a5 0x13940a784730d16 0x2d14189899288e7 0x27ce0ef8a371472) (w 0x385a257c4af0169 0x2b441418d450a86 0xe141c4834706b2 0x30622a1cb0304ca)) (q (w 0x10cc3718521144a 0x150a52bc979126e 0x3c347738e9f0626 0x2efc13084d7095e) (w 0x2d62257c9f3060a 0x69c05a8a571e1e 0x3d24773830504c2 0x27cc5df84d7095e))) (q (q (w 0x352c5ac80b484c3 0x3d24581830504ca 0xc165df89f3095e 0x9840ab80bf179d) (w 0x3b9c6a283051c2e 0x2efc26b84af1e92 0x2fe2578f4513e6 0x98605f85290169)) (q (w 0x1f7a182c3551781 0xd6408944af837e 0xc141308311070a 0x22e2089c0bf023a) (w 0x229c3df88bd1e56 0x1fa434787e4823b 0x8444d2852884c3 0xdac2858387070a)))) (q (q (q (w 0x2fc05a84dd1e1a 0x21ec347887e860b 0x1e6c1d28efc8a87 0x17dc3478a5915fe) (w 0x2c6c1828261029e 0x69c30785430c6a 0x2fc26b8acd0226 0x18dc457479b816a)) (q (w 0x2bfc0df8739074a 0x53c2fb867b0cee 0x18d458d830504c2 0x69c30789230a86) (w 0x2fc26b8acd0226 0x84c4eb879b016a 0x2d8a089c3110712 0x3c3408985290626))) (q (q (w 0x18ac05f80b509ba 0x2fe33c880a816b 0x1282089c0810f8d 0x2041d28f2b13ba) (w 0xc163db887710e6 0x3932188c8ab1e55 0x2d1a189c3a51a66 0x9f226bc05700b6)) (q (w 0x3ac42f4460f9c06 0x24242d88c0d0bda 0x18de328886c8c57 0xf8e4058ec307c5) (w 0x1fe444b815710e1 0x1ce61178b868cf3 0x2be0028009015d 0x1e6e5b0835510b9))))) (q (q (q (q (w 0xbf4439c2cf01ad 0x11dc58848a785fe 0x38c432c873a9213 0x24d632c893493af) (w 0x6b2315c62b0279 0x2d433449dd8d46 0x17b410a85e893e7 0x2014047889e842b)) (q (w 0x7b431b8a7c94b3 0x19444054a7598f6 0x39d41a24a8d8ffa 0x1272162c177058a) (w 0x18bc0da4ab1874a 0x11c6238828095a3 0x166e2c88e610b35 0x112c4c58d211cfd))) (q (q (w 0x1744133498b99e2 0x23942e388d684cf 0x2b966e888e895a7 0x2002576cee9113d) (w 0x6d2577c8630216 0x110a11dc0610476 0x12c425c8abf07ca 0x2d443444438c66)) (q (w 0x6d4221823a8963 0x147a11dced900c2 0x37211dc23b17d2 0x324c43640418082) (w 0x12e605a80188887 0x23f211dc6250475 0x21c247ec67d0d02 0x1a044d34af59ece)))) (q (q (q (w 0x29ec3e649a78cfa 0x1edc32987cc962f 0x1f6432987ea9643 0x2ddc6c38aee9647) (w 0x1274707849f093a 0x1c006882495df 0x5cc0ec48258016 0x7660dd81b9022a)) (q (w 0x3142597c16b1bc1 0x36fc73f8ea3022e 0x2c4e08b8b12968f 0x20dc6f284b31d01) (w 0xbb626082ec8967 0x323241bc625100d 0x1fd41a689d71a1e 0x2041ea82511946))) (q (q (w 0x106c3d6880300ea 0x10cc22b837b1c9a 0xe6a5c2c7cf1ab6 0x2e4e4928b8f8e86) (w 0x1a244b78e0f170a 0x368c6ad89070f2a 0x1fe4527862f0ff6 0x200440382ed106e)) (q (w 0x1ff44d0880b1b86 0xbb62748c970d3a 0x370c17684491725 0x18bc40342ed906e) (w 0x1c546ff8470906f 0x24b46438c6b1276 0x24b63fa8d5b04a2 0x2e1648086251011)))))) (q (q (q (q (q (w 0x2e141d48499114d 0x18c43f9892d03da 0x134c0a08e31029a 0x6f448d83d5099e) (w 0x1a743fe84e90fee 0x2bf43a58c970f9e 0x1b4437e8dc31002 0x368c45486891222)) (q (w 0x268440588050d1a 0x1fec40382ed1ab6 0x7b45c244cf906e 0x229c31887f2914f) (w 0x1a244888dc31002 0x20143468da31152 0xbb46ad89a11016 0xddc6cd48a7900e))) (q (q (w 0x10843d6871907b6 0x1d423a8311083e 0x356c50b89210736 0xdde3ff87ed0fee) (w 0x94c26980511685 0x38c44eb8b4b191a 0x7bc1bb87f5069a 0x1fcc5c281e303d2)) (q (w 0x383c45382510c62 0x20dc3fd84cf0ff2 0x1ff427487ff0fee 0x25dc64b87cf0d3a) (w 0x370c4008afd0e96 0x1b4435289070f2a 0x368c45486891222 0x268440588050d1a)))) (q (q (q (w 0xdde40382ed1ab6 0x7bc22f814d0a65 0x383c7b5848f03d2 0x202432b87fb0a2a) (w 0x1fcc312862f0d3e 0x2c9405a834f06a2 0x1ff427483771006 0x1d2c64b87cf0d3a)) (q (w 0x1e546e1880115fa 0x22a43448911120e 0x202c402868d1b46 0x201c1768d5b1342) (w 0xd1c2568e1083d3 0x1eb414883871672 0x17743ca87ed0fee 0x241c3ba85e30506))) (q (q (w 0xd3e6ad88050d1a 0x39fc3fc8c570cad 0x2bf44bb87fb069e 0x156c2f186891222) (w 0x241c3ba88011012 0x18bc6ad88050d1a 0x10cc3ea86251152 0x370c40382ed03d2)) (q (w 0x13a44d08da31016 0x39343918da083d3 0x14943a242ed8ab6 0x244420d853f07aa) (w 0xa7c4dd434f92de 0x297c5098251166a 0xd464a386850a06 0xd461a8899f11d9))))) (q (q (q (q (w 0x38641bbc1bf1d3d 0x2e9402089a0895b 0x140c28581dd0636 0x42c38040418a0e) (w 0x18bc50741dd874a 0xa345f544cf83be 0x179c2b845158102 0xbdc43243cb8796)) (q (w 0xbde43387d70f6a 0x3db2299c0030b29 0x3bba318c3d507b2 0x414181ed0546) (w 0x1a7c14982508d3f 0x18c4269874d13b2 0x412a825f082a 0x214c450469f829e))) (q (q (w 0x1c0612d825f1b0a 0x13a4380869f0961 0x1f9c27c88bf036a 0x234c66b83510a16) (w 0xd4612d825f1b0a 0xd4443e80b50a01 0x96c12f8d8504aa 0xa9426742558c4e)) (q (w 0x36d46db425584aa 0xd461ec841c84bf 0x386a34fc59f1a3d 0x38c43ec4701861e) (w 0x28e42fb47238292 0x1c8c43a474d9de2 0x6fc3f147ed9c42 0xf3409f47fb8f8a)))) (q (q (q (w 0x216c39b87b48fff 0x2abc493810b0d46 0x214e112873a906f 0x1e62453c2a91989) (w 0x217a3ccc5af182a 0x382c60f491b9c6a 0x383c596492d800a 0x6c24ddc8051012)) (q (w 0x270c34484a3099a 0x1cb4393896f123e 0x283e67f8cc4899b 0x2f6a50bc0b501ed) (w 0xada596cb25068e 0xbf417f866305aa 0x1a4436c801f08f2 0x10f439787310dda))) (q (q (w 0x148428683f7165a 0x108421983bb0e86 0x6e407f807506a2 0x1ebc3e087b9036e) (w 0x1ed41ec84c70cb6 0x25dc5c88321016a 0x2eac4f386d10dfa 0x249c3a58db70282)) (q (w 0x217200fc5cf0c9e 0xade1a08343057e 0x1eb40a6814b003d 0x249c3a588351b6e) (w 0x13c40c2864f0b9e 0x53650b868d003f 0x1f1c00f84c10bfd 0x7e50b865b029a))))))) (q (q (q (q (q (q (w 0x39dc40685650bfd 0x10cc2f685ef0b3a 0x25bc13e807506a2 0x9443e38749053e) (w 0x874112896b1b6e 0x43b4834d029e 0x196c05a801f0f6e 0x7e27883d90b9e)) (q (w 0x53611180870dcd 0x32216ac10517b9 0x15021a0c061057e 0x14ca101c2090406) (w 0x2ac1408cb7006a 0x10f611287508777 0xf0e61f83c30735 0x1482249c4930661))) (q (q (w 0x25dc2104533992e 0x9cc2be89328acb 0x25bc4ec8b290d12 0x7b42e8872d0e4e) (w 0x15fc59489328afb 0x15f421086e7133a 0x8a22bec3a50ba2 0x24ec643457f8dba)) (q (w 0x16bc5e9813c8db3 0x2a0c24b82fc827b 0x150429387591cc6 0x1b4437e86891222) (w 0x1b76478841c892f 0x1cea396c3531d21 0x1aa397c2491d5a 0x86c1e9406b8c82)))) (q (q (q (w 0xf4e07981388437 0x255a320c15709a9 0x15be2b78573079e 0x239c4748f2511b5) (w 0x1f4402473191a6 0x1e3424f47498f8e 0x23c60158aac901b 0x8566058ab90429)) (q (w 0x25ae1f68c4b0b2d 0x2ab607380e31639 0x1dfe00180a30efd 0xeca596c3a51201) (w 0x193c4fe43b3822e 0x1f7e32c87de9697 0x397a2c9cf350b25 0x89449b87510706))) (q (q (w 0xe0c37381e0926f 0xa2c34a81d50da6 0x8947218937050e 0x32542d2869483ab) (w 0x345c17a81b102a2 0x2ba4352891f18fe 0x9cc0f581e50d12 0xde432786d113b2)) (q (w 0x2e2c40241518ba2 0x2c2426a45a59016 0x17b4780823c8d2b 0x39ec1f085b117ea) (w 0x2043e249378882 0x7c3d54b09913a 0x2944c8401f8f7e 0x16625c2c1b90dae))))) (q (q (q (q (w 0x301c26f45998b3a 0x2e562e08d449727 0x2afa091c1230375 0xa7c6a9860f175a) (w 0x21f2307c23713ca 0x27960008a170c5a 0x245c11c8d4f039d 0x2d40dd8b5b13ca)) (q (w 0x3c424f2c065092a 0xa0c14f887b0ab6 0x18bc00c8a971733 0x1894316887f10ee) (w 0x1edc05a819d0cf6 0x1d404c887d0002 0x1940008a1713ca 0x168c26949e5892a))) (q (q (w 0x1dd44c08ccf1e3e 0x10ec4a78b2700ea 0xa4c14e8d450f6e 0x131c1c482830532) (w 0xf6424a80650ca2 0x67400089e510f2 0x168c4aa887a8b47 0x12560568001092a)) (q (w 0xe1a07bc0b501ee 0x86440b42bb8576 0x168e1c48b3f168a 0x1ae2204c4091ced) (w 0x8661c48b3f0432 0x6a42cb84d70479 0xfa456585e5088e 0x28c3a941a996fa)))) (q (q (q (w 0x18fc69685de8147 0x1a24534859f060e 0x2934347864f0b8a 0xc5c1aa86b0847b) (w 0x3792223c0b51e5e 0x2ff40da8a6b0c92 0x135e03081b50a5e 0x18fe05a8009183d)) (q (w 0x6d45f98ae504bd 0x3244287425f917e 0x289c137450f8b96 0x1ac64508e2b0bae) (w 0x2c3421485890aad 0x39ec1cd85670756 0x2e9c2a48a3c8acf 0x1d0c29085671872))) (q (q (w 0x7e44ea88d30892 0x255c2908d2700ea 0xa0c5f981b50892 0x204c43e41f990d2) (w 0x2144571833506c6 0x309469b82a70546 0x29a414185e11882 0x193c2e2868915d2)) (q (w 0x167c4d4821d082a 0x46a2a4c0b51ef2 0x9444738cdb0f4e 0x2b8c2748335063a) (w 0xd5c1b38b2510fa 0xe241c38307068e 0x26a410e8549167e 0x279c3448ae90b3e)))))) (q (q (q (q (q (w 0x171405a8f791756 0x2fcc474864f11c2 0x28042b0828e8a93 0x10cc25486470c16) (w 0x148428f88e70f92 0x13ac100831d0f02 0x293457184e909da 0xc1c1a38367164a)) (q (w 0x20cc59f8389070e 0x2eac4f388cb111e 0x2d47bc899d11fe 0x1714474864f17e6) (w 0x1cc41d58964851f 0x1564290855f192e 0xa0c2f085df0866 0x14c42a488a1051e))) (q (q (w 0x1a24534859f0aee 0x17145f980b51ef2 0xa3e474864f11c2 0x30242c282211c71) (w 0x156c2b084f307f2 0x2b8c23e831d11ce 0xd5c1b38a4d10fa 0x2cfc1c48387068e)) (q (w 0x2e2c37b8283040e 0x13ec29084331402 0x2ba44f3828f117e 0x3de43448bab14d2) (w 0x614465888f016a 0x167c2e2864f17e6 0x1f9c0c2c8e911c2 0x3dc493874b106a)))) (q (q (q (w 0x23a432785c517e6 0x47c38d420791c2 0x2c4208fc97d1ce6 0x2e4432f814b08f2) (w 0x47c3f38ae504be 0x193c5f988cb0922 0x23a407b84c70b8a 0x13ac22e8b90823f)) (q (w 0x396c6db428f81ee 0x6e407f81411802 0xe9421080750376 0x1c4c3ab81e10a76) (w 0x201c08f88b1051e 0x10d421b8207184a 0x223c20a83d9148e 0x25dc2ec84331196))) (q (q (w 0x1a2457489270e96 0x193c2e28bf301ee 0x191c473411f91d2 0x164c7018dfc83c3) (w 0xf5458c4207846e 0x309439b87dd0d86 0x1f9c2fd81bf1142 0x35f40b58483100e)) (q (w 0x504340867d036a 0x1f9a147c2370686 0x201c0328d2f178e 0x7dc4508281014a) (w 0xc76474868d0bf6 0x29c42a98d2f1e39 0x1e944a1880700ca 0x1f9c0b8805700be))))) (q (q (q (q (w 0xa3c18e8b6b03a6 0xa0c14e8d370282 0x1c3c6fe8cdf0686 0x1a3434d8e091c2a) (w 0x2afc11b88e111d2 0x2d47bc4065840e 0x29404f871a851f 0xb2c16d8384863b)) (q (w 0x267c47443ab983a 0x10d6797838887f3 0x10de1ab83e708f5 0x331223ec1bf0fce) (w 0x1e6c5718f2f16ae 0x3a407082bd01ca 0x13ae2ea8a86857b 0xaf605a82bd0755))) (q (q (w 0x1c3c70984b70331 0x740308447070a 0x172c34786d1036a 0x214448f88e7051e) (w 0xeae3b983848333 0x6644708c850711 0x6661aa83531e5e 0x1842276ccc910b9)) (q (w 0x1c3a0ccc2bd0332 0x3b8479783851766 0x15260df8c6e89e7 0xa3c2a484f30f91) (w 0x21322a4c19910a2 0x1f9c1ab8ccb07ce 0x381a2a4c0b50a92 0x1b9447085271652)))) (q (q (q (w 0x1b9c13984d70c9e 0x22c42758a8703da 0x2d4434828f14fe 0x1f4473868b0342) (w 0x50c10e87590f92 0x5543f38199068a 0x13cc3e4807d08fa 0x21a4428888f1066)) (q (w 0x5044fc88e9016a 0x6da0a1c2bd0a92 0x6d41168175012a 0x16431f419980c2) (w 0x8b60db81b9012a 0x8c0af84471531 0x5c438d80950376 0x50c4038a09045a))) (q (q (w 0xaf42dd833e888f 0x1c3c797803e88fb 0x111c23e803f86aa 0x8b40af81710e36) (w 0x50e0a188071412 0x5c43468ac50371 0x189c38d88e111a6 0x1c3c01f88e91c4e)) (q (w 0x28240cc828306b2 0x21a442887b3070a 0xc7c6ec82bd016a 0x2724458403f8286) (w 0x234c47a862903da 0xa0c3878e270c4e 0x2d443487b3070a 0x37643f381bf063e))))))))) (q (q (q (q (q (q (q (q (w 0x1f2401f880700fa 0xfe428814309e6 0x18446d85d10da1 0x267c5f94143851e) (w 0x16742748bd48333 0xe1c1a38aeb130a 0x142c1738670845b 0x295a15ec36b146e)) (q (w 0x228414182ab1c56 0xf641128bd1045a 0x53c0cc88a10982 0x21f45f982bd0fce) (w 0x3aec64e422d917e 0x2afc2a38c69160e 0x8b446d85af1ebe 0xfc5f988510982))) (q (q (w 0xaf62628e12845b 0x313c1b2836915c6 0x2384223c68f11ce 0x3332116cbf3045a) (w 0x2d0c34b82530eae 0x6e40a083330566 0x1d403e8077100e 0x10f413781eb03ca)) (q (w 0x232c44788331a06 0x276411280b510d2 0x2ba42bb81430d4a 0xcce14785d10d12) (w 0x2d0c0f5807904e5 0xd1c585885302b2 0xa0c1448285070e 0xa3c465888f0666)))) (q (q (q (w 0x8942e880b510d2 0x5662bb814313b2 0x2b8c22b85f11539 0x1f9c1b58829030a) (w 0xe241a38853029e 0x17442bb8387167e 0x201a0c2c1590f92 0xcce0a081570372)) (q (w 0x214c23ec3471991 0x9bc57180750666 0x61414182a70546 0x89445f81590f92) (w 0x15dc0a189d910fa 0x50e0da828f0ba2 0x2cf41a68d3503f1 0x251c4ab852111d2))) (q (q (w 0x175c47088a10892 0x1afc49a89870b96 0xa3c3f38ce9037e 0x22fc0ab81b5016a) (w 0x5663e4880700fa 0x6162e5818311c1 0x5640c280111269 0x22fc147880700fa)) (q (w 0x31b432241598f92 0xbcc1cf88e911ce 0x12a42db84c503ca 0x3cfc13887f10bc2) (w 0x8c14688a1184a 0x332c38d88e11586 0x6ec0ad815d0306 0x223c41980ff036e))))) (q (q (q (q (w 0x1f2405a8869051e 0x1cbc37a8b7a8047 0x276413782711d5a 0x1cbc17e41858da2) (w 0xe1c1c48347060e 0x1bf40c2828309af 0x87466141858da2 0x2b0c543852f0dce)) (q (w 0x22c40ad815d0e36 0x61407f8023036e 0x2d443488cb111e 0x2764493897702b2) (w 0x29a44ce88ff0da2 0x8e0da828f0d12 0x13541ff85611409 0x17846d088e709a6))) (q (q (w 0x238425e83d5051a 0x112421f84310a3e 0xcc4588c970866 0x1c6c0918e4f11e2) (w 0x1dc5ad81bb0f12 0x8c03a8e2b00f2 0x1f2445f88cb1066 0x21f40a188db02b2)) (q (w 0x1a2453489270e96 0x252011c1b5051e 0x48e0a081b71a26 0x178420e859d0c61) (w 0x60c470828d184a 0x2c402c88a10f92 0x6dc03a802b0246 0x29a401181410666)))) (q (q (q (w 0xa3c493868912ee 0x8b40ac88bf036a 0x8e428803f10fa 0x16678281f912c1) (w 0x28dc4a3844912ae 0x172c2eb88e11142 0x8b40ac80b50046 0x8e428803f10fa)) (q (w 0x11244ab897100b1 0x175c47088a1128e 0x8b40ac80b50b96 0x166428803f10fa) (w 0x48e05a894703f1 0xbf413880170e41 0x1cbc159805107f6 0x2f0c64683070e76))) (q (q (w 0x2b944c9834d0e56 0x232c447883311d2 0x53c0a180b510d2 0x276445f887d0fce) (w 0x279c36886a50dfa 0x267c0da828f1756 0x214414181231da6 0x8b402c803f0046)) (q (w 0x25c41b84123882a 0xa3447089470892 0x3fc0dd807504e2 0xd1c183872f05fa) (w 0x223c1c38b3f0712 0x53c05a88691196 0x276445f887d0fce 0x6d414786d10dfa)))))) (q (q (q (q (q (w 0x7e4551812283f3 0x21f411681590f92 0x1640118851007e 0x6dc01c8bca8247) (w 0x48c715818501fe 0x8c3f3814f00b2 0xa3c465888f02b2 0x6d443e80b510d2)) (q (w 0x214401f822d117e 0x7941668a928047 0x2b8c111821f03d6 0xa9c151826f04e2) (w 0x232c44788330506 0x16605a8869051e 0x1ccc348810d08c1 0x11e41eb80690d5e))) (q (q (w 0x1ca45e1818f0cc6 0x3cbc1b488e915ca 0xd1c39d8223043e 0x34402c83870712) (w 0x6ec02b818100ea 0x223c41980ff036e 0x1af405b80b510d2 0x279c36889d9124e)) (q (w 0x6d414785d71756 0x22fc43e87e7029e 0x1bf426b40598022 0x1d842cc40698da2) (w 0xc2c10488e70bbe 0x1cbc10f8b4305fa 0x1b4437e873b0492 0x1a4141868914d2)))) (q (q (q (w 0x232c14780b510d2 0x2384571847d111e 0x1a415582a70546 0x2d6c0c0805d00be) (w 0x1d404680870372 0x232c4478059030a 0x6d405a8869051e 0x53c2eb814311b6)) (q (w 0x16645f887d0fce 0x201c043c0110645 0x1a8c45f887d00b2 0xa3c0da85d7124e) (w 0x6dc79d81ba80b3 0x21e07f8087100e 0x223c03482a71655 0x20a405a88691196))) (q (q (w 0x175c49386a3010e 0x3b3c0484069851e 0x1a40ab8333100e 0x22fc0da887d00b2) (w 0x23841558b3c80b3 0x26c40389350b96 0x1e040088d2700ea 0x164450844b1cfe)) (q (w 0x21f4428828f0046 0x8e11688bf007e 0x166617869d1e35 0x147c6e384b71e45) (w 0x1a602c85211d46 0x236c3588f590839 0x144c4d1828d12de 0x1f247158c2518a6))))) (q (q (q (q (w 0x45c4748bf30a46 0x13dc34e84f9174a 0x175c20a828f00d2 0x72034c05911c2) (w 0x21f40348ed90476 0x1a6011803f10a2 0x8a043c0a71885 0x1a4450844b1626)) (q (w 0x6ec07f82fe811b 0x1e403b88071686 0x894373807500fa 0x236c4bd8289050a) (w 0x7b4043899d17da 0x223c4698abf0baa 0x21a4428828f1196 0x228401f887d016a))) (q (q (w 0x2343e4802300d2 0x2d744f6871a8123 0x8940a840a7963e 0x48e465888f1066) (w 0x238462481a90869 0x153c0858a650b96 0x236c0438a870a8e 0x29c403807d0246)) (q (w 0x2d44348851051e 0x8c008803f10fa 0x24429d808d0f92 0x22841fc80691142) (w 0x267c76c402380d2 0x1a4450803f0046 0x8e03488a10332 0x148201fc96112ad)))) (q (q (q (w 0x25479340699df2 0xe144f18f2c811b 0x2461a380231372 0x29cc218858f0ae9) (w 0x1bc41d881f70bf6 0x57436b40a78152 0x8c6a7808d0247 0x8c11a863e811b)) (q (w 0x7cc14d84248287 0x179c47041518ad2 0x3cf42e288f10aae 0xcc46d85310dc2) (w 0x5660118d9f0062 0x666018802b1241 0x1c6c67b80e3190d 0x50c0d4c0230332))) (q (q (w 0x24842a88abe83f3 0x6a40fc8057158e 0x1a6c51741a98046 0x82c0b381710906) (w 0x97411a80570502 0x2fca0a1c1430046 0x5543f341f993f2 0x1a8c0d581558292)) (q (w 0x201a104c28f124e 0x22fc104820b812a 0x3fc00886e10d9a 0x38c0fc81a900c2) (w 0x8260a18cf70e36 0x2c941e2875f11c1 0x266c34e88e9085e 0x138c5c484e909f2))))))) (q (q (q (q (q (q (w 0x6ac03a8155117e 0x1e5404a880714ca 0xa3c49389070d46 0x236c03080ff0022) (w 0x375c1a380e70352 0x33dc38d80e303f2 0x39e01182090286 0x171447081510e1d)) (q (w 0x375c10480e71e7a 0x8c0a1871b01c6 0x39e0d488db0a62 0x50e07381a902b1) (w 0xe1c173829f1861 0x8c5f9835913c6 0x556001809482a3 0x34dc69e8ee100e5))) (q (q (w 0x23a2039c0230f92 0xfd414188e1164e 0x26d46cf84330892 0x1a8c75a88a111e2) (w 0xa3c48389270eea 0x236c03080ff0046 0x50c0aa88070062 0xac03980110352)) (q (w 0x1ce0738003004a 0xa7c30c884f11c1 0xac0118d9f1aa6 0x39c0398bf306b2) (w 0xac55940738352 0x39e01180030062 0x39ac0b7805d0e35 0x161420b8a65100e)))) (q (q (q (w 0x44011828f043a 0x1c6c071860c8287 0x24c0a18cba82ab 0x3fc0118c250876) (w 0x21f46298ae91b32 0x2284474859f00e6 0xd341c087e68127 0x21a417e8307047a)) (q (w 0x274c31a81f303c6 0x2c9c34f82831bee 0x29a44738023051e 0x22fa0a1c8db18a6) (w 0x3fc0a18093023e 0xa3c6cc86d10dfa 0x23a407388a111b6 0xd42049c07310fa))) (q (q (w 0x201c08f81b900ea 0x314c4b788bf0f2e 0x1c6c071815511d2 0x4445080e70126) (w 0x236c039887d01fe 0x36a42b18d6c8127 0x88413e82830bbe 0xf542c28b9f043a)) (q (w 0x29a44658833085a 0x167c3cf8c5315d2 0xa3c6cc89070f2a 0x201a073c02311d2) (w 0xa3c03a80ab14ca 0x9146b6411f8046 0x9f410e82430b06 0x50c14185630ab6))))) (q (q (q (q (w 0x39c2198b270d3e 0x167c3cf8093023e 0x8c465883311b6 0x29a447380ff0022) (w 0x1e544748c5315d2 0x366436886fd120e 0x24e147807310fa 0x21a4073cbe705f9)) (q (w 0x37dc13f81f503c6 0xa3c2f085dd0506 0x82a0a1c02301fe 0x1c6c55688bf0f2e) (w 0x3fc6cf827d0472 0x11d40bf41558046 0x10cc0a185e30b52 0x1bf4473888f1066))) (q (q (w 0x3fc08f828f0da2 0x201c07181b88287 0x22fc1f687970e36 0x50c3c18d65085a) (w 0x5541418d53059a 0x29a407f8011023e 0x21f46cc88e918a6 0x24e011809300e6)) (q (w 0x22fc572845d0e51 0x25640ec808d1162 0x16a45ad81b90282 0x2cdc16688070bc2) (w 0x34dc6a98eb50876 0x44011888f1066 0xa3c49386a311d2 0x9fc0f180e6823f)))) (q (q (q (w 0x3fc05a8869023e 0x1bf44748c5314d2 0x1cc43e8d990da2 0x39a08fc023051e) (w 0x78c25880ff051e 0x1bf408f828304fe 0x1cc43e8d990da2 0x252073c023051e)) (q (w 0x1d45328807013e 0x366404988a101ce 0x3fc0088023051e 0x24e473807310fa) (w 0x3fc04a81af100d 0x154468e4095851e 0x16ac36f877081cf 0x11c0338579044e))) (q (q (w 0x11e0c786650496 0x2b52033c2371751 0xa7c011411f9d2e 0x29ac017827e8287) (w 0x13a410688ad16ca 0x16742d9866515c6 0xe2459f865b17e6 0x15640f0402f8046)) (q (w 0xc1c01785eb1b62 0x50c32d8bf30712 0x17242e988e111a6 0x2fcc39d88a10dc2) (w 0x1e5438288ff0cb6 0xbe3298331121e 0xb6438e86b501e1 0x22c402783dd08be)))))) (q (q (q (q (q (w 0x18cc26984d1031a 0x22fc3e484750fce 0x266c225817f192e 0x13e2748415088a) (w 0x1d405581ad100d 0x234a078c023051e 0x171c2e285a7009e 0x3c4694844911c2)) (q (w 0x19fc27486650926 0x1af432d8bf30e76 0x1e54384874b0d46 0x13e3298331121e) (w 0x251403a80950271 0x2b8c4ca8e3f091a 0x16742f68c69166a 0x196c5f984e90cca))) (q (q (w 0x50c28f8023167e 0x174c25488e111a6 0x2284370802f0b92 0x243c3518795009e) (w 0x194c198873b0e12 0x3cba017c65b17e6 0xd1c1c383850526 0x2e1a017c023005e)) (q (w 0x2cfc1b881db04ae 0x13e05a8023070e 0x234c6fb85c70bc5 0x8dc017887c812b) (w 0x10ba017c023043a 0x334a078c27f09de 0x17ba0a1c02300ea 0x162c18a40f181e2)))) (q (q (q (w 0x56659f8ae282ab 0x2a1a0d4c43f18b1 0x55c48641d98a76 0x3164598839d100e) (w 0x44011817f07c2 0x124461388bf0732 0xb4c22e85a883c3 0x1cac3948c8d0cc6)) (q (w 0x2b940a08b39069a 0x2340db8c250fce 0x1a8c630880715ee 0x249c483898713ce) (w 0x22842e480931756 0x23a405a886903c2 0x20cc47388430d1e 0x44011828f111e))) (q (q (w 0x6d41cc839510fa 0x7642488c27117e 0x7865a984c50952 0xbc2e185510501) (w 0x8c00883331206 0x8bc79741f591d2 0x21f40fa84230b2e 0x8c29189a3098e)) (q (w 0xbc2fd8dce83eb 0x1f9c6c0814f1b8e 0xa64571836305d2 0xe241c28d470526) (w 0x8c008852303ea 0x2e9426388e910fa 0x2cda017c8e103c2 0x182c2d48c6d0522))))) (q (q (q (q (w 0x279c3318c8d0c12 0xd346298bab14d2 0x11543f385c90f92 0x1a7427d88a10772) (w 0x147c2918b1509d2 0x20cc01788bf174a 0x78443e828f111e 0x238431388e70d1e)) (q (w 0x267c017ced911d2 0x53c04687e683eb 0xf5c22e86b683f3 0xee426984d1031a) (w 0x148c28f845909d2 0x232c4478c0f0b6e 0x249c3a586bd0022 0x239c34788a10b92))) (q (q (w 0x2343f3828f11c2 0x7e412482b30562 0x249c3518c61100e 0x19640fa88a10b92) (w 0x21f40ec8011051e 0x189c473868f03c2 0x18d4434809111c2 0x7445f408d805e)) (q (w 0x76313802f011a 0xbe38d835919bd 0x8dc52a854f1966 0xfb4017408d8046) (w 0x7411b80a7011a 0xd6400e402f8046 0x32e45bf87ee811b 0xcfc426805f05c2)))) (q (q (q (w 0x8c11b808d1956 0xbe017801d0c6a 0x1c6c5bf850b1259 0x15c1708cb9063a) (w 0x32ac19f884d19be 0x24841ac8023046e 0x18d40178a550aa2 0x74032801d0046)) (q (w 0xa7c6fe401d8046 0x39c13d402f8046 0x2c04387802e80af 0xbe00e8023046e) (w 0x55202bc29700ad 0x355c2b48c69012e 0x28dc1b18ae30712 0x8c14f81d90922))) (q (q (w 0x2b245714065803a 0x8c14f802f06e2 0x15a017c065003a 0xa7c59f802f045e) (w 0xa7c1c3801d0046 0x1a0a00ec01d0046 0x5b40db402f967a 0xc7412b824300e6)) (q (w 0x7413f827b13a6 0x97a02bc023070e 0x3fc0db8141039a 0x1b8436886fd05fa) (w 0x278c4fb8bf31142 0x7dc571825706ce 0xc1c02b81e303e6 0xa3c1c38389167e)))))))) (q (q (q (q (q (w 0x7446d80610046 0x2a2a02bc0b510d2 0x8c0a3887d0456 0x17040ac40658282) (w 0x1d413e80650fce 0x26cc37d86a314fe 0x7cc1c483071c4a 0x42c011801103c6)) (q (w 0x21a40ec8057100e 0x29b421a4057816a 0x15e011805704f6 0xa4c571870f1991) (w 0x19602b80230532 0x1f9c5f98147155d 0x44147836306ca 0x1840ec810b1992))) (q (q (w 0x23842e280b510d2 0x2b8c00e88db053e 0x8c02b82990526 0x2ac087401190fa) (w 0x310450088a10866 0xa3c1c2836511d2 0x34dc141801d11b6 0xa4c571829f11c2)) (q (w 0x7601180570532 0x72008c0650021 0xa4c00888071e5e 0x2e72008c0570046) (w 0x3a94474401d8e6a 0xa4c4708ae31402 0xa3c141829f0532 0x15e21988db0046)))) (q (q (q (w 0x12a447384bb11c1 0x2b8c28f8d8b049e 0xa3c4f189a106b2 0x2cfc1c3801111a6) (w 0x1960118389060e 0x2a0c08d85591d4d 0x1ecc473407380c2 0x4414784a900e6)) (q (w 0x2fcc1c48307070e 0x17ac2d1804e80e7 0x325c3358b2511c2 0x1e54039851f09d2) (w 0x1944748bf3120e 0x8c1478387068e 0x15c46d80610022 0x50c25b88b080af))) (q (q (w 0xa3c368891f05de 0x8c14f896080cb 0x26845cb407380ae 0x39dc12c80730a3a) (w 0x8c14f85ef0bda 0x1ce02b82ef0022 0x10b2046c0570a45 0x391c37b8c2500ca)) (q (w 0x1dd43ca8b25068e 0x31444748bf3120e 0x8c14784e91342 0x238402b88db00c2) (w 0x15c290808d00e6 0xcb420482d680af 0x2cd414f875f0ad6 0x15a032c397072a))))) (q (q (q (q (w 0x13a437b407392a6 0x106c45f83d51096 0x2a7c31483a506f6 0x11145c588a11bee) (w 0x19447080730866 0x44469802311d2 0x15c1cb88db05de 0x25dc48387950eea)) (q (w 0x1961478061124e 0x234c45f82f11541 0x18ec5b380738022 0x184493897711b6) (w 0x22842198065051e 0x2422046c057088a 0xbc46db8b910296 0x13a427c88bf1672))) (q (q (w 0x16845eb87e716ca 0x37dc04a85dd0506 0x2384450808d11ce 0x232c2198453088a) (w 0xee446d801111a6 0x25dc483877500ae 0xa3c03089270e96 0x15c1ca8c7700ca)) (q (w 0x238414f8a6680c3 0x148c42a88e70d1e 0x21f2032cbf30046 0x28940a88db7029e) (w 0x1f9c45f80730e4a 0x2d94274850b09f2 0x111447088a10d1e 0x2fcc032843308a6)))) (q (q (q (w 0x15e46d805700c2 0x114c470844717e5 0x18040a0872880c3 0x1d403d841b0372) (w 0x249c1d2831112ee 0x20cc0da88bf1542 0x44469828f1196 0x1db418840658772)) (q (w 0x1d1454f8be909b6 0x239c03284f9040e 0x4455f88d3051e 0x114c47084330046) (w 0x11543e484451142 0x1965b284e900c2 0x1d1404984db036d 0x23840088abf09f2))) (q (w 0x1dd456c85dc80e7 0x156c03981b5120e 0x234c14780650c76 0x10cc1ca8011157e) (w 0x184222845311c2 0x6596ca 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,516155),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,1982695),(12,14362787926),(13,139104060145845),(14,123323051579010393070288914),(15,65892213201735360400973840),(16,130868802688602808906743815),(17,1982638),(23,132505983647901),(28,981886983818403975),(31,132505111486640),(32,16980353193),(35,2329605747839639137934755653182674313000087376270020788241),(37,225993278109537287556041821817481411195216556070158342),(39,9298249010715758559388),(41,990879339733221515),(43,133056611336247),(44,1974491),(48,133054934360193),(50,8929282592500310335598),(51,1103511113872875695),(52,16174940336),(53,9777116656828877479946),(67,8670987648569691291822),(73,76171477310736329486508142),(74,911198831244116019300633542704),(75,132506722099376),(81,74961038556363733322481784),(86,1515583),(87,927828394523099279),(89,927837191354318991),(90,183),(95,9297870661063897899023),(100,15704932475),(102,708171221535739103332985470998),(105,14362001441),(107,19949416080169151672434694),(110,7969948304130679472264),(120,72845455409661261185933454),(123,8389353535),(126,995394484165582994),(137,8855085735304879267855),(139,1646737),(142,6774919088359793276237139554197518),(143,76473561187229983072297136),(144,41875550224940676663520618621694238746),(145,96217939026059),(146,1058442681200779430),(158,76473450479738995382894798),(162,1058466323049701515),(166,316949526094940692558018633739),(180,707150362641645626),(188,1135043461243691128),(190,981886983952629915),(191,14228791503),(193,1974429),(194,1427413768779930645458240228565411199646351374),(204,1058448728514551943),(206,639039),(211,1499214),(212,129206509478086),(213,10551816850933027127318),(214,10551816850933027127310),(215,10551816850933027094542),(216,10551816850382935736334),(218,16242131067),(222,8486466158589753508040),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,18180337976085584131968326899932478827874250711786262815301650),(235,95117554827398),(238,257522661221303457866307723295),(244,121509457936414),(253,1035927981531660455),(254,8486434611399444652182),(255,1035927981128999046),(257,13208364209366475677737),(259,9298240006267967332527),(266,76473524293742385409155241),(268,1117020812505088120),(269,128102769434758),(276,10994736881380184383498),(281,71030775169441384855855179),(285,16711630971),(287,70730646913613845308473515),(288,1085495067505189009),(292,38690127728651067040612378),(296,11677450286),(297,11585104777371481120794),(298,139102650769581),(304,1117024659453255708),(307,38690127715139717798682650),(308,34088149114895),(309,10671538191),(327,1982527),(330,1058442131310518414),(336,36558212036352768934825446366916108302),(346,1378131176279400466),(347,133603280773274),(348,1080990366889271354),(349,12550799535),(350,2039977),(352,119309226336310),(353,1094478076094898346),(354,9003105611887026856083),(355,837769598330101906),(356,1089973376620331187),(357,1089971177462849682),(360,2028466291749515992488444611100712),(362,93694961032858202682998803),(363,623996742093032377854448730280),(370,337599989490859269897237404605288458944568),(374,21270102383926277747027029639924408334),(379,39881586408052058397908970295618093087),(381,9003105606939358675099),(384,102266997989527),(385,1035926882221416550),(386,38219645775028732916483287467768012822),(391,54408008319311277428695055),(392,21270122666337997609209114745267953678),(393,272378244514514777173865578510),(407,11585104750433446281242),(408,11585104750433446215706),(410,109411771653779054783848495),(414,7711644345302210756754),(416,128655411290235),(420,100067303481398),(423,578521899315822816229808618868417155948614),(430,8892380096604283682984),(431,139101979762861),(438,1139514620849135674),(439,1080962878159519856),(441,108202698242195238399959087),(442,8633923006042299809964),(443,54408008319310170467590161),(445,316944992623171196288982704190),(446,128655343706179),(449,122406174417886809864421391),(457,1116996623987441784),(464,12550865077),(465,465523393786755840861655188370248951742470),(469,139100838912172),(470,936862535436583047),(473,14698610833),(474,65289927305010855409868934),(477,579425459663898571157869510815),(479,316949526094981240349438492694),(481,1058466323519627468),(485,1049465171041722536),(488,995407680184172692),(489,972863841242341512),(495,73450582456313818746601626),(497,7018337715373481954060030612308060),(499,12617867421),(501,18278142597529453135686991503941672977),(505,100949106358957873603928081),(515,76473745663680669208248497),(525,12322920481182758551622),(526,12322920481182758551566),(527,12322920481182758518798),(528,12322920480632667160590),(538,16241787052),(539,12550643866),(542,91277847448039477437923375),(545,1135009372893569078),(552,16711909521),(561,1522266157712302098),(562,11142342353119804121105),(566,990912328102273183),(567,121510397894811),(568,7637758287067730985106),(569,76171477202652687275352091),(573,102815746990234),(575,9335137989768207081678),(578,121510330286216),(579,1135035761172635702),(583,13208413754460270772294),(586,102262970736703),(587,784729019215442150597234483817415999391226509226987012130),(589,131957100494959),(590,1540279456911474758),(591,1540279456911474710),(592,1540279456911376406),(593,1540278906820018198),(594,66801232180508277322858646),(597,122408203798455938494070850),(598,54408008319310177916690463),(599,8043483027159472398353),(600,1982518),(601,14429692049),(602,139103053750487),(604,1753174),(605,36876702119275416187813944),(608,16712081537),(614,55664018744296934506889834075254865934),(615,1139547061274468525),(617,12765696388745191309338),(618,12765696388194831515674),(620,932341891634372743),(622,138555110064257),(623,12214329398),(624,2474726346262798094271334486065166),(626,1135043460169998426),(630,1540267),(638,9335147000265996673211),(639,8043748792322502131858),(640,9335142475223409205418),(647,11693407061300033432550324987017126742634235551778),(648,2431061650217652661653033351068306131604725782),(649,37783101309046414865981457),(650,279805581928444819058503049233),(651,120409141239967),(652,139104597401805),(653,8117274542246028509322),(659,23757406307),(660,9150666023438097121409),(662,15705358563),(665,13960282269),(666,1693423836756484184),(670,113810661957767),(673,1117024661466521658),(677,1049465718582927530),(678,1507389),(682,1058448728514699406),(690,15827801854637481967630),(695,1117020816129253544),(701,63145347830456800377835441619514777626),(702,21270122651480600927268377343379759118),(703,14905446625006609326090),(707,316949526353321231821270663210),(714,8634058125027579117706),(717,1058470170803470504),(721,1085495615851724975),(722,623994321178661605931961794590),(726,16174743697),(731,139104463184089),(734,86441110967258649601458198),(735,120960977428639),(736,11745468573),(737,9298240006267967209642),(763,1117024658647949328),(765,1040445325121503367),(767,1135043455203942416),(768,2028466291749516073564784185065478),(769,623995230898868868974619549850),(775,9298217485518434066574),(779,1058470167917576331),(781,76170960522693385527853179),(782,1139547061408850093),(783,9298212935736029659259),(784,134706416558269),(789,76473450479738995181469876),(795,1135007169910628406),(800,104576584812092059776671775),(804,132505984000209),(805,132506923630797),(811,7261716728910819203424703360581662),(814,842260551895662620),(819,1139544312495554773),(820,102266796490815),(823,32340979549718945017839630),(828,8043708259925788049435),(831,1802447),(835,1117005965943611470),(836,1909596618937450558),(840,14351864145614343323654),(841,7896138809287613046923),(842,104577950136887883671945290),(843,14942159955973048975366),(844,15089733908562725388294),(845,12550791341),(846,14832853192),(848,8671005660219421343883),(849,3514655),(850,3547451),(851,2744635),(852,14647165183078376472610),(854,8043744286519219970071),(857,3514641),(860,1116991675178483832),(861,3416349),(862,3514653),(866,12617908281),(867,131957100691567),(871,3350817),(872,1945625415956414526),(873,3187043),(874,11031603344631304355874),(875,96217939001483),(876,73450914353572713774268550),(877,1139543212648005808),(878,500951144143371282901476384878118902030350),(883,38690127697123120064577550),(885,2596428235151315378489095767769102),(886,3186995),(887,8671005661869159088335),(888,1040445325188653191),(889,138554170359931),(891,114861530230040104836759632),(892,995409880751382726),(894,3547447),(896,62266321312731443424788495),(897,1049465171377447046),(901,9335169526511544410281),(902,80273610948675),(903,133053592068264),(904,9298194954321929101383),(906,932341339932188702),(907,1035908187906162790),(908,123314603015258981840576578),(911,1080944184179867760),(912,262466865186225991416331452422),(913,6862900449929091866651),(916,316949526353253673979106279450),(917,11585118278274758623261),(918,133603213615258),(919,174244844821768877619340303424756333731866),(924,71032878224385271357874344),(925,38690127728651067040546842),(927,10670530575),(929,1745104),(930,9298240006267967611082),(931,8634058125577939419334),(932,8855148803294063091727),(933,3514715),(934,1139547056777469968),(935,76171292834334579537576138),(936,11142297321521979711530),(937,1116972981198831736),(938,1053922586415644778),(941,837771247731761298),(942,1802321),(947,3416427),(948,37782879876059936313393181),(951,277331515939597768003812868140),(953,139100771786924),(955,1035947774887977050),(956,120960977551443),(957,10551929453568162258970),(958,113811198828691),(959,8486434621845811880075),(960,14765645969),(961,1058466322915647630),(962,6369256027706776000641441565368346),(965,50183225198597609352348236050682134542),(966,3514711),(967,136355885326525),(968,846779546028187787),(969,27808651491856696322809878),(971,38689684921224353523425302),(972,9335147008513407549609),(974,12322780866295170981919),(976,103916264439862),(977,708167595791297905581151739926),(980,316949526353235657380768178207),(984,10551803340134145040398),(985,2039984),(990,465522895143708307142464802077541291606022),(1001,27112849507),(1002,14832836817),(1007,981870488928608284),(1014,8043618172539943247899),(1016,12322933991431280402446),(1021,8633778867209890963487),(1023,972892431967518868),(1030,1932092624492707862),(1031,2231263150686984742230787879026702),(1035,810744701695393960),(1036,16617114724944771795730637837180223498),(1038,927821796849270862),(1039,188022327369750),(1040,1094503367077224593),(1042,8043618184635646017659),(1046,623996742093032377856596467912),(1048,98968060395688),(1050,104576695564619044209549341),(1051,280422913200741333182123010322837264392218),(1053,1135006073687965820),(1055,12483674158),(1058,7464550728467797512414501032820766),(1059,6715263404610951700495),(1060,13577366650333038239821),(1065,316949526353321210929542979610),(1070,12617941163),(1081,19949416102687149809287174),(1098,138554573004929),(1107,1974441),(1108,1094506661450473502),(1109,1508776252101476414),(1142,131956832059503),(1143,1612349146718330915),(1145,9150436343705391923329),(1146,131956831797359),(1147,810744151738220686),(1148,3383655),(1149,932341341543014539),(1150,304564685535858085533243981838),(1151,3449209),(1152,13208413754460270542886),(1153,11745468558),(1154,8486484160886587252763),(1155,1860057023036375102),(1157,316949526759190140437536423992),(1160,3481959),(1161,2596450520792991237847125812699153),(1162,1058466873409683663),(1163,8486322025257252348046),(1164,119311240405195),(1165,8043618185727237677083),(1166,102266796662930),(1167,3547423),(1168,1058448728514674830),(1169,16107184209),(1170,1117025214175879373),(1171,1927611017446932542),(1172,2596450520792068715970015009128465),(1173,827016490278240978391219650574),(1175,10671472775),(1176,128657491705979),(1177,108202661326189092844003375),(1178,316945898874683429706256343054),(1179,8892389103253648261258),(1180,6125867112462660816647847711850510),(1181,1094477525801844870),(1182,8486484144393913065499),(1183,851282595832750239),(1184,1035947773545898086),(1187,16980517071),(1188,14497259677),(1189,1139543212648366288),(1190,14765744282),(1192,16711319688),(1193,1704137),(1194,16174743727),(1195,16175005903),(1196,14429708430),(1197,14429708442),(1198,87421509877814),(1199,1139539913509396685),(1201,113811198828698),(1203,118208171507848),(1204,6715330993791345016878),(1205,1062978718636040331),(1206,55011991514685236757053486),(1207,3481935),(1208,16174940333),(1209,136905574121656),(1210,16175005897),(1211,3514703),(1212,264946674421302480245042307086),(1213,3449143),(1215,14832853200),(1217,138553096355963),(1219,3416379),(1220,10588980570453130428442),(1221,9298140911678505844881),(1222,8486322008206566809616),(1223,1134987379708313724),(1224,837749804301860922),(1227,16980353232),(1228,522447874294402413589281587222),(1229,121510733422799),(1230,1891582220427968574),(1231,2072783),(1232,16980353224),(1233,138554573168849),(1234,16980345005),(1235,304567404733508494113661730833),(1236,38689611206323248063561770),(1237,1094487969752801310),(1238,44131105699797614385815567),(1239,16980336794),(1240,3481903),(1242,932341341542989959),(1243,896306371543924372040243961903),(1244,1433769),(1245,7261716728910819167369514036420638),(1246,10588710351726105116694),(1247,302093943761104205012525252655),(1248,1139531116812337362),(1249,3449175),(1250,1292581477406097430),(1251,217903743633626957657296551958),(1253,26296202859679909463449614),(1254,1135043458022514746),(1255,927828394320977935),(1256,819735405792378934),(1258,38690127697123120131727374),(1259,391236205244007066266398842922),(1260,3547439),(1261,15235145885),(1262,15827585656013958889486),(1263,626471413208682846405227020459),(1264,8855473062466562695215),(1265,16979976365),(1267,3416445),(1268,8855279414832968810608),(1269,71032730812578761746538634),(1271,113812004135051),(1272,100063880265782),(1273,12483543103),(1274,1135006074023149614),(1277,2028466291749552967052931537059858),(1278,15790989454925473079358),(1279,14315123807345938333762),(1281,1139542659670909103),(1283,10671571091),(1284,12550660243),(1285,12550840490),(1286,986391133402873998),(1287,1540265),(1288,842260551895662682),(1289,128658297176175),(1290,13893214406),(1291,1531967),(1292,932341340804694166),(1293,132503769120943),(1294,38690127589032329954451478),(1295,1085466478122467475),(1296,73450951463264431780536494),(1297,12507189738243388162054),(1298,3416411),(1300,15532653963203970646054),(1301,1135022013384884302),(1302,139104395960529),(1304,8486488679886492393677),(1305,2941271),(1306,113813212225695),(1308,16980517037),(1309,2231320098345942469635742246363153),(1311,1482931),(1312,121510531891336),(1313,1135039059909247105),(1314,2028466291749516073565333873770506),(1316,8929070911222122463402),(1317,31131869222130632009891854),(1319,1035941174596984862),(1320,1053955573106466846),(1321,16308944982),(1322,1058470170803527855),(1324,8855364983772758269967),(1325,272361317486784133336708333582),(1326,9150670557827942449320),(1327,126457662529583),(1328,8486340030308973068315),(1329,1058466322848104590),(1330,316949526353118533551269265422),(1332,3481969),(1333,16175038679),(1335,792729753094414482),(1338,76170813119880326979903527),(1339,9298244509318241452204),(1340,76171219020309195453202601),(1341,14497161361),(1342,8486484158686758821927),(1344,9298010295746184970396),(1346,16107044950),(1348,8855419042361449373723),(1350,1135026963469000734),(1351,272363433217689461274695614478),(1352,11811659833),(1354,747749033136291575730863915022),(1357,851279846583746704),(1358,16175038609),(1359,2039894),(1360,983126),(1362,704566),(1363,932341340804661275),(1364,990912328639324365),(1365,132506722107567),(1367,316949526353118533551269298198),(1368,12618036865563303231567),(1370,1117024662808698958),(1371,9150639005139001606187),(1372,132505379938511),(1373,98967590625448),(1374,108202919603130169624551471),(1375,16242229475),(1376,1117024664687747178),(1377,113810125013127),(1379,129207784136843),(1381,1058466322848465038),(1382,1117024663614005338),(1383,65893098771575330949005467),(1384,14631493755),(1385,1135039062928752751),(1387,15827788350986566361114),(1389,466993),(1390,12416548999),(1391,1053962723153666195),(1392,74962403921718345767469234),(1393,133052987965608),(1395,131955220668463),(1396,3481963),(1398,8855473096552094556231),(1399,846820507706706249576388157522),(1400,103915594293390),(1401,96218677321870),(1402,1135020368278282318),(1403,96217938968721),(1404,8633913992245169840270),(1405,8855419025868774957083),(1406,15790975944126590935102),(1407,1117024659587473438),(1408,1085494515534741673),(1409,124806650757288),(1410,1085481323139809415),(1412,8634004047191259602959),(1415,9150670557278186635437),(1417,14698545297),(1419,1135025866843062288),(1421,1117024664419311718),(1422,1058466323049865370),(1423,13892837511),(1424,1135009370343432208),(1425,1135009371148738588),(1426,14020088508102268911676),(1428,3449191),(1430,108203325476538537428508710),(1431,14698373277),(1433,9150670557827942711496),(1434,16174973137),(1435,111225898279992691517685777),(1436,124523824041339880718663760),(1437,1035945575932190859),(1439,1482928),(1440,1080965077316993168),(1441,2028404386284037923462673126735878),(1442,16174768301),(1443,13892968593),(1444,14497259731),(1445,15790989456574740521022),(1446,9298240006262598221958),(1447,16980312221),(1448,87421510361227),(1449,1769677),(1450,73450877460084016599351430),(1451,828759649557856404),(1452,9298276004824792498305),(1453,10671513742),(1454,14698143891),(1455,12550660253),(1456,102815948423322),(1457,1507501),(1458,1802441),(1460,139104060383445),(1462,842269349062525062),(1463,8855473083357954695207),(1464,8634058098081557733406),(1465,7464520993120554812133553014702110),(1466,65893357062023359596052636),(1467,12617969311018801094687),(1468,10551803340134145040406),(1469,316949526353118546747019640854),(1472,6715263390866586460175),(1473,6715398548333900587023),(1474,6862977012776253407290),(1475,8486322025807343861928),(1477,4612194984016132833342),(1478,14765629585),(1479,13960315080),(1481,102266796621887),(1482,6862999539571422896186),(1483,1135037413930541228),(1484,253199493708323587943344550679906288279566),(1485,8670992143371883397274),(1487,13356005721448725102666),(1488,10551929453568162258958),(1489,5111761502069724527670798754234415),(1490,1777868),(1491,9298244509318241820880),(1493,1873567821918486590),(1494,133603213615274),(1495,900821639964467334),(1496,1139543212648267957),(1497,12349415569),(1500,26599578080272879938953242),(1501,139100771573917),(1505,316945898911707530491018469405),(1506,12765561280206010277917),(1507,12550865053),(1508,8117544760973053870220),(1509,7600842272124739649670),(1510,139102919286943),(1511,810742502202261534),(1512,16980517080),(1519,132506990485703),(1520,8671005660219488985293),(1521,8671005660219757420744),(1522,6774904225824438300009259652792334),(1524,133055739543675),(1525,255041945181199821217651351566),(1527,1704025),(1528,10671472663),(1531,129207314825421),(1532,1094504467595583690),(1533,12765561280205473407007),(1535,9150670557827942744264),(1537,11437373169657520209951),(1541,1139544312226996437),(1542,8707921672962785812686),(1543,2072721),(1546,139104530301141),(1549,73450951463264434129682638),(1553,10604036126),(1554,1089984369185923153),(1556,16175038676),(1557,16980336856),(1558,16174940305),(1559,1974473),(1561,132506923262127),(1562,16980336848),(1563,8486479672687237652682),(1564,1135039612953878729),(1565,139104396075209),(1570,1135039612953878697),(1571,9335137998014544224463),(1572,16175136941),(1574,10603716663),(1575,2039996),(1576,121510599155912),(1577,1909594969066029115),(1578,1094495119531794579),(1582,7600896314770914394139),(1583,113812742332555),(1585,851282596369686674),(1586,15906242733),(1587,4612194984015730008106),(1588,132506990731433),(1589,1094477525197996179),(1590,2535600817311215543840439949131810),(1594,129207314882775),(1595,1704140),(1596,50183103494236468530076297548616032270),(1597,1135033564565299302),(1598,972881435710365846),(1599,1427417852168333696718894947099518822244433951),(1600,761937),(1601,6715331000391569465398),(1603,1058448728716075162),(1604,1094503917571096746),(1605,96218408689806),(1606,114852675792881974466011165),(1607,797232252337733780),(1611,14832697501),(1612,102816485294234),(1613,792729753027223687),(1615,15503638582),(1616,12214648886),(1618,1059752844589033404624203153470),(1619,1135028616763613340),(1620,819754099772031030),(1622,819750797277257782),(1624,132506990739631),(1626,132505044336782),(1627,8486322025257252274310),(1628,139102986346675),(1630,896312544523829383),(1631,102816753524860),(1632,6899902026121131114550),(1633,8670987648019868237962),(1634,1441961),(1635,1384593),(1636,1540277),(1637,1482909),(1640,851280396406726710),(1642,16980246685),(1644,1049465169229701254),(1646,851283146125410358),(1647,103366643761299),(1648,1135033562417815654),(1649,6369300612288459218998474782474287),(1650,1932092074401251350),(1651,12416548918),(1655,8855274911783164182555),(1656,138553096478876),(1657,9150670557827942441133),(1658,130870278536229392593797134),(1660,70730204160225930347012234),(1662,1135039063399309484),(1665,316949526353118542348436193318),(1666,8855274904080005603375),(1667,129206173646957),(1668,129204025663563),(1670,87421308977206),(1674,9298244509316563935374),(1676,121510062317725),(1677,121510532079773),(1681,98416962224275),(1682,91819892392071),(1683,995414828620832910),(1684,121509995208846),(1685,13892837521),(1686,1507377),(1688,14832836765),(1693,98967926202503),(1695,810746351097077906),(1697,6863008549519725232191),(1698,837768498281513018),(1699,12349464721),(1700,986391134678106271),(1701,76473450479738993033724076),(1702,316949526353087007803786313742),(1703,11745353863),(1704,981886985562701887),(1705,98967926202510),(1707,101716571013289),(1710,995415378779332754),(1711,842269349196808334),(1712,70729023469513376347185294),(1715,1139543212648366256),(1716,1035929631335964806),(1717,69520060742900351029821599),(1719,12322906976431257542726),(1720,1802444),(1721,280423578098762286547214384311281157136406),(1722,112712559599764),(1723,788217355763310608),(1725,1121524962492252266),(1727,103366643671179),(1728,1135026967362044060),(1732,14497022088),(1733,16711549097),(1734,188030850195478),(1735,623994626140594960057253593254),(1736,8043708243427744768027),(1737,16980074672),(1742,14228791441),(1743,96768768532615),(1746,8633913992795529773222),(1747,1053944579802652841),(1749,121510599188622),(1750,139100771778736),(1755,12765628834750780792858),(1758,596757829582484924594896044208),(1760,1135009371282956318),(1761,15503441950),(1763,1080981022584717456),(1764,139100570378413),(1765,9150566931049000927325),(1767,7969822194542872494214),(1769,972869888153559174),(1770,8634058125027780444298),(1773,1085467577835462710),(1774,129758144315435),(1775,819754100107386934),(1776,14698127514),(1777,8486340029207381065789),(1778,14430109900),(1780,900812294585450633),(1781,7822360836893427728552),(1782,10671497351),(1784,1058466322848276625),(1786,120408268595339),(1788,9150639029324163661929),(1790,1058449279075877039),(1793,9298240006267967250602),(1794,8855148803289835233310),(1796,1058472918575866025),(1797,981871590655615111),(1798,8080516174183870578843),(1801,1769641),(1802,8375664084311025746090),(1803,1053941280395296874),(1804,810742502202146832),(1805,927840490828922958),(1806,8486430115490425069607),(1809,1135039059975954544),(1810,11437373169657520111647),(1811,16712081577),(1812,139100771729578),(1814,8633913996085943459883),(1815,70729023428980979902242951),(1819,1035926881885814886),(1821,23878056036510077672480790),(1823,114910240563337),(1827,12617900177),(1829,12617883793),(1830,12322888959833724805134),(1831,113812943659143),(1833,1139543212648169617),(1834,792729753027199111),(1835,9298239976027773534337),(1838,1058470171944280203),(1842,4665464295148688608783003817214086),(1844,4237642504635109554163058745624980222785298480),(1845,96217939001489),(1846,1058442681200550027),(1847,1121498023853416620),(1848,932341891634380939),(1851,8597218666330316988586),(1852,132506990280849),(1853,1085496716705767594),(1854,1135039063197180016),(1855,14497210513),(1857,14496800913),(1858,1286289),(1859,87421711704206),(1860,11437733460926244732950),(1865,1035948325181448397),(1866,126458535788751),(1869,1135039062123438192),(1870,96768768688143),(1872,117110606110860),(1873,1802385),(1874,2072757),(1875,9298244509318241558704),(1876,11437787504121773080598),(1877,767579650770305587601245257750),(1878,247607957310063223079140941863),(1882,86441110967250403264217105),(1885,139103456174248),(1886,1139544862251368629),(1888,138554170097787),(1889,9298140900131283918875),(1890,16711647413),(1891,1053944579600900150),(1892,8855491099955487432747),(1893,108211921645767737538560038),(1896,1135035759562022942),(1898,7600896314764337471503),(1899,8855364976073895190575),(1901,12550799517),(1902,1135026962529476624),(1904,12550774929),(1906,981886985562972214),(1907,981883686357368922),(1909,9150566947541339070491),(1910,1139513522142937256),(1913,16711491729),(1914,6125881977415719326687508350492710),(1915,16175038681),(1917,9298212957725321977899),(1919,981897980947685454),(1921,8855504605810728960144),(1922,837765199746654367),(1923,120407194738827),(1929,76170813065839330475040839),(1930,1135035758622498832),(1931,981886983012835344),(1933,1974492),(1936,12323366350190788861966),(1940,1794193),(1941,100949475365900790123339790),(1947,66799645463243525362647176),(1948,1080982671650783376),(1950,133056612319343),(1951,972876485961629832),(1952,8855473082262470590575),(1953,18777576701134023085108243480986230801),(1955,14832836811),(1957,1085484072322023622),(1958,91277847339953085911261201),(1960,16980459677),(1964,129758143275051),(1965,1080983769819603056),(1966,9150427321111833264248),(1968,9150670557278186627245),(1969,1035941176476033082),(1970,1053968767246000158),(1972,76169927532036406706036751),(1976,7637740263871517638790),(1982,8855279415932480438384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574514 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x249c3ba89770db9 0x2afc14781b5120e 0x114c47084330022 0x1ce03084451142) (w 0x1d1404984a50c71 0x18ec2ad807309f2 0xf240088abf11a6 0x18422988e10782)) (q (w 0x2a7c5f4831080e7 0x234c14784f9040e 0x23840118011157e 0x6d41888aa080f7) (w 0x1fc03988e700f6 0xa3c5b28065100e 0x114c470801111a6 0x11543e484451142))) (q (q (w 0x31dc02b82ef00c2 0xa0c0274061872a 0x268464b85e3040e 0x2afc291851f0866) (w 0x15c2ec80230022 0x241c254877500c2 0xa3c347855b0976 0x10d2027c01111a6)) (q (w 0xa7c02b80111ec2 0x18ec02788e10046 0x2545f18c24809f 0x4ec53484b7097e) (w 0x1a3c474809318a6 0x23841b282e910fa 0xa7c1498ae30e1e 0xe244dc83850506)))) (q (q (q (w 0x4401183071a8e 0x19631d806100ae 0x4431c8c750a3d 0x19402781b50d3a) (w 0x18402b82ef0c76 0xe141758972809f 0xa4c2b88ae30632 0x44011829f0532)) (q (w 0x18602788e700c2 0xe245c3822f1cdd 0x1846c580230022 0x13c473805705de) (w 0x10a46f28702809f 0x2a473b85b10b1a 0xa7c07880970bda 0x112479e82ef0046))) (q (q (w 0x171c47085d31142 0x12c400888d3009e 0x173c4558d6e8023 0x13e4bd8ea88047) (w 0x15e346834d0491 0x1860ae815b039d 0x1962e8822518fd 0x2ba415882b303a9)) (q (w 0x1b44344806513b2 0x18bc00840658ba2 0x1ed403f885a80e7 0x2eb430989de80f7) (w 0xa7c14c82931dda 0x3bb2046c3591b26 0xe1c14f82991406 0x8ac280409186b2))))) (q (q (q (q (w 0x23605a808d0122 0x26845d283cd1e7d 0x337c705812718ee 0x269442e850b09f2) (w 0x77c1ac80b5056e 0xcf2048c35f0022 0x5b449d89a1022a 0xadc42e833f18ee)) (q (w 0x2445dd89a51afe 0x440ef835906be 0x138a048c3590756 0x32e416380e901da) (w 0x24e49880c909f2 0x29aa04ac4c111b1 0x2f42053cbd1096a 0x39e27c894708fe))) (q (q (w 0x30bc5e889a11ded 0x2adc3458efb01db 0x25646c8265012a 0x3c646c80a70121) (w 0x2d1470b8d7b0741 0x237c34588dd1c4e 0x25646c809501e2 0x303c28f80411681)) (q (w 0x2b0446f831f098a 0x99404a85d90d1a 0x3c677b8bd0812b 0x25411280ed0a85) (w 0x43e312801081db 0x95477640ed81da 0xe1c52482bf0422 0xd640488e29070a)))) (q (q (q (w 0x3b610e80b501da 0xe2208dc6871149 0x2d620a1c2a914f2 0x148a0a5cb451416) (w 0xe24310864d0796 0x13040a54151870a 0x2d14076821d0286 0x1f3434687c68287)) (q (w 0x50c08784dc8297 0x130443d414381da 0x50c77d89cd0d1a 0x25604a822501da) (w 0x2d4433868f10d5 0x50e316801081db 0xa941c282db1061 0x1a2c43541558552))) (q (q (w 0x348c3ad415990da 0x13720c6c0b50602 0xb220dac155189e 0x73605a84071d8a) (w 0x1d3413081bf07d5 0x3a40708529191e 0xe1448e82db0422 0x19dc0e6854315fe)) (q (w 0xa0c04a80b50cf6 0x1dca0aac1b502aa 0x736048838504aa 0x6320aac1b502aa) (w 0x6d40aa8385039a 0x1ecc26e4155870e 0x6d66628830831b 0x55416e818d06d2)))))) (q (q (q (q (q (w 0x3845ab8830831b 0x2d41ac8c6301ca 0x63412d837f05ba 0x189426e41cd82aa) (w 0x394070813683ab 0x395c10981d50596 0x6341bf825b039a 0x6360aa82dd016a)) (q (w 0x2e9409c41cd8982 0x39e42f6821b089e 0x1407280e11d4e 0x2d641aa826318c6) (w 0x6340aa82dd016a 0x2d40ac40e1839a 0x38666280e082b3 0xaa40e6c4c116b1))) (q (q (w 0x55416e80e104b6 0x13e427140e1831a 0x318c50f81b483ab 0xda40c680b506b2) (w 0x3860aa82dd01c2 0x2cfc5ac826314b9 0x55629d8cc50f66 0x63646b868b11a9)) (q (w 0x7661aa88f3188a 0x76471386271c6d 0x13920ecc35506a6 0x1fa43b481e180b2) (w 0x25408d821906ce 0x55475381d9139a 0x7ce260868b11ba 0x7cc01fc449007d)))) (q (q (q (w 0x204353841c83e7 0x10cc51583d90662 0x1644b884e508e6 0x19dc33a8b3f16b2) (w 0x2d620fac9cd0bb2 0x237c0fa836306ce 0x17fc0c68c4503e6 0x2540aa81d90982)) (q (w 0x98c73c4155868e 0x33140aa8b3f039a 0x1a2c46e4155870e 0x23cc1ba41cd91be) (w 0xa9415480e104ca 0x1482070c4c102aa 0x766224856f174e 0x10841d28a530021))) (q (q (w 0x7ce05a867707b2 0x29ac2198e4d0031 0x17a20fac0b50a42 0x1a745cb8523079e) (w 0x7cc27281f50c92 0x25dc0ec811b0102 0xaa40c687510dd2 0xa940ac80950506)) (q (w 0x7340aa82ab0bfe 0x11cc6db41598982 0x13a434e8c9709ca 0x7843ae8978831b) (w 0x9bc3718a25031a 0xa0c33d86770102 0x55415585ff012a 0x130407089cd039a))))) (q (q (q (q (w 0x19ba0c6c1591872 0x11cc03a83170a9a 0x148434e8c971a4e 0x63408d844912ae) (w 0x3844e681591872 0xa942608b59039a 0x3860aa82830552 0x3c40708a2d132d)) (q (w 0x18bc04840e181c2 0x53c4d78acc81e3 0xc7c5b1411b8282 0xbf45f88afe82ab) (w 0xa0c1c483071c4a 0x25ec139875100ea 0xcc438387051362 0x19ec33b86750236))) (q (q (w 0x640788543012a 0x3d4413080b50c5e 0x3b43168b1b03da 0x283a0acc0e1021e) (w 0x5660088159068e 0x2ad20c6c6131d79 0x1b8c5128db7133e 0x13e458d8acd0ea2)) (q (w 0x2694316828309d2 0x3b404a811b070e 0x14a41b485431582 0x43c07080f1031a) (w 0x2547a88260812b 0x56400880e1021e 0xda41b28528812b 0xc7c7098b4081e3)))) (q (q (q (w 0x137413280b7098a 0x225208dc0e1012a 0x5420acc09501c2 0x290c0ac86250c4e) (w 0x137408d814b08a2 0x6e20a8c0e1012a 0x5420accb5b0302 0x25407084dd02aa)) (q (w 0x137408d814b1de6 0x4204ac0e1012a 0xaac73c40e19836 0x52e31980908237) (w 0x9945818eed1a95 0xa0c6624151812a 0x147c25b801917d6 0x20407680b50082))) (q (q (w 0x267c55a89230bee 0x55658d84dd181e 0x73626e80f1070d 0xab45f584cf0031) (w 0xe1c13280b50506 0x3b458d815501e2 0x2ad449185f70102 0x3b626e8c0f133e)) (q (w 0xab47818a210c39 0x52c6078265039a 0x52e04a84dd01da 0x16dc48c85b517f1) (w 0x2d9428f8dc70736 0x3b40a580410a42 0x25426e8c0f133e 0x2f445b48c2881db))))))) (q (q (q (q (q (q (w 0x3b42d78c2f1342 0x2884008414b812a 0x73678d80ec82ab 0x2d144798cc916b1) (w 0x9940aa8b3e83b3 0x2540768c6903b2 0x3b46348b590296 0x112407041558296)) (q (w 0x7340aa82a50bda 0x556076809500b2 0x384c2f28b3f16b1 0x16cc0e6cba518ee) (w 0x3b404a81550b62 0x946e7414b8296 0xc5c09d813f004b 0xe6c08d848d16b2))) (q (q (w 0x229c0e68f1b174a 0x3a940a8411b985e 0x15cc3258c490236 0x229c0a58095185e) (w 0x14a204ac10f01da 0xa7c14c82931d4a 0x19ec04a8251070e 0x17cc00840ed989e)) (q (w 0x52e03f8f2a8237 0xa7c14c810f01e1 0x3b433d809504a2 0x25440b825081e3) (w 0x3b41b283690cf6 0x3a9a076c0f1198a 0x3312078c3870b46 0x94407684dd053e)))) (q (q (q (w 0x2d620a8c67b012a 0x3b426e829f18ca 0x54433d809504a2 0x31242a58cf282ab) (w 0x2cfc5ac815504ae 0x3b426e829f070e 0x54433d809504a2 0x377c4234095821e)) (q (w 0x1452076c0b510b6 0xe4c19f41518876 0xabc0f1827b0532 0x1b044bd8c0305fa) (w 0x11c20aac0b510d6 0xcfc66f82af1d12 0x2d44358e090726 0x2c041c98a1a839b))) (q (q (w 0x7645a588e283b3 0x55418381cd11ba 0x1a8c248809111d6 0x55604a86c112f6) (w 0x134c1ea844906b9 0x230414f8c4514ee 0x58c0bb88e31b96 0x5e446e81cf1696)) (q (w 0x23ac1158237046a 0x18cc00c809102aa 0x28943518141016a 0x23720aac0950d7e) (w 0x8dc1a088e313fa 0x1bc42fd8d53053e 0x313440481550152 0x25435180b510d6))))) (q (q (q (q (w 0x171c14f88e282ab 0x1d40d686a3124e 0x10540ce828104f6 0x336404b4179812a) (w 0x73620a8277034e 0x7360e680b5196d 0x6b405a8075196d 0x238c2e389270d46)) (q (w 0x1420a819d039a 0x25440481790a76 0x1f2a0bcc16d0282 0x7363f481bf168e) (w 0x194466f835911d5 0x7340bb81791182 0x5e60b1816d1012 0x21ac08581550ef5))) (q (q (w 0x18cc31a88b302ab 0x20240e6817911aa 0x5e60a0816d02c6 0x1a4c45981cd02a9) (w 0x1d4c319880902ce 0x5560a085fb1eba 0x2abc2e3844911c5 0x21ac01a810b085e)) (q (w 0x1d4c05a80a9136a 0x6740a084911676 0x2540aa88d5082a 0x10540d3877e83b3) (w 0x1b0402780c883c3 0x734085877b155e 0x17340ba816b1012 0x6740a088dd0b2a)))) (q (q (q (w 0x3aaa027c095082a 0x1b04475897b06da 0x42c3bd817b0ca2 0xc840a081a103b2) (w 0x23045798415033a 0x2d4435804f1596 0x235403988b303c6 0x1d4c4da80350152)) (q (w 0x42027c15503c2 0xd0a0bdc3930586 0x2b0c40441d98726 0x7640188179009e) (w 0x5ec13b8155196e 0x13e0ec817914de 0x13c4da80a30501 0x42027c1d902f2))) (q (q (w 0x5560bc80a398d6 0x2bcc47d80a90ea6 0x5ee0e6804e82f3 0x2bc473880a903ad) (w 0x32641a186b904b6 0x5ea0ebc15502f2 0x5e412d86b906b6 0x13a0bdc15514de)) (q (w 0x9c09b404f82f2 0x7343c887530062 0x1ae416d82df009e 0x5ec19f847102f2) (w 0x9e34d815503ae 0x1c547ae853d0501 0x5540eb80271012 0x13e4ee8926804f)))))) (q (q (q (q (q (w 0x13a0aac4ed0685 0x13e04a85d7011e 0x22020bcc64f119d 0x5ee0008d51092a) (w 0x246a0e6c9ab0021 0x249c35188371742 0x42c31b41d7812a 0x39344b784cd0d12)) (q (w 0x2a3a0ecc095074a 0x7860e381c9038a 0x420f9cdf911b1 0x27ec20e41f58a56) (w 0x49614b812483ef 0x38720fcc9ad1039 0x227a104c98d0102 0x194445241138226))) (q (q (w 0x84630a80108417 0x4210cc6050021 0x17f4008421b9276 0x89e2fc80108443) (w 0x42116c0950c85 0x11a4008422f88ce 0x90e2358010847b 0x1992125c0950bc1)) (q (w 0x254330424f812a 0x96604a866284ab 0x178a12ec5f50021 0x254532425f812a) (w 0x9be04a8b7a84c3 0x1ea213bcc150021 0x199c0084285812a 0xa3e04a89068513)))) (q (q (q (w 0x1b42148c0951215 0x2544ce4297812a 0xa9e04a8baa854b 0x1a22156c095124d) (w 0x302c00842b3812a 0xafe04a8aae856f 0x42161cbf90021 0x13f400842c798aa)) (q (w 0xb2e3a780108593 0x2f0a169c2fb0021 0x25459b42d9812a 0x92604a824885b7) (w 0x4216ec0950af5 0x25449442df9912 0xb9e04a8d0285c3 0x14d2174c8a90021))) (q (q (w 0x2544ea42eb812a 0xbee04a8a1c85e3 0x244a180c0950e75 0x254172430b812a) (w 0xc56301801085cb 0x35ca18cc0951919 0x2543cb431d812a 0xcb604a86e68647)) (q (w 0x1442199c0950e51 0x2d540084351812a 0xd7604a86ea86b7 0x421afc09518f1) (w 0x2084008436d95c2 0xdd604a83be86e3 0x26a21bfc0950b0d 0x2541bd4381812a))))) (q (q (q (q (w 0xe4e04a8d4c86f7 0x21121cac09516e5 0x25465243a1812a 0xec61ef80108757) (w 0x20da188c0950621 0x1e6400843b9812a 0xbb604a82ec877f 0x24d2133c09504cd)) (q (w 0xb1400843c5812a 0xf2604a89d6858b 0x2e620a6c0950299 0x85400843cb812a) (w 0xf3e3968010842b 0x1cba1ecc09510a5 0x2542be43dd812a 0xf8604a850e87bf))) (q (q (w 0x11a1f5c6d90021 0x2540c24047812a 0xfb604a8496830b 0x39a2011c0950045) (w 0x25403243f5812a 0x460c6801080cb 0xab204ac29f01e1 0x173c07b84f115ae)) (q (w 0x3de2ce824e81e3 0x13c41a682dd0661 0x32da0c6c653029e 0x8e6001809f0472) (w 0x94216ec38110b5 0x21921c0c6850ba2 0x26f40d842dd85ba 0x10c18b813687f3)))) (q (q (q (w 0x6ce0d98d2687ff 0x2192203c21d06fd 0x26fc65044098586 0x20f44358283082f) (w 0xda44f18c4f070e 0x31dc4338ca90866 0x30bc0208ea51dca 0x24427c89a10a0e)) (q (w 0x35d2020c07309be 0x147c1c28ba50266 0xbb4650436986d6 0xa0c41e80ed06d7) (w 0x339c65483891372 0x219c00c886b134a 0x10cc25b84c51d4a 0x27c4290851f1e36))) (q (q (w 0x10632d80410cfe 0x137c5c5855b1941 0x217a076c04110da 0x21b4221865108da) (w 0xb0c07688648847 0xa3c59c855b10c6 0x219c262886b0846 0xb04219840d0806)) (q (w 0x2d4c2908c290952 0x108e1cc804109be 0x1fcc0df8b8d0f69 0x219a211c7d70846) (w 0xe242d6829d195a 0x17b4573883c884b 0x32c13180990136 0x339c6ef806d1c96)))))))) (q (q (q (q (q (q (q (w 0x35c2036c425062e 0x3144a8409b8846 0x339c09f40cb8f66 0xad2062c2a3018a) (w 0x9245e2860b01b6 0xd1c3d08259029e 0x21ac0628389070e 0xab43ca874b0196)) (q (w 0x123443385c9051e 0x31dc5d2839b08ae 0x194408b84e909be 0x1044368f2910be) (w 0x70c36486ed10b6 0x33a062c1a1016e 0xf82065c389026a 0xd1c12c86090e32))) (q (q (w 0x219c1668cc9107a 0xa0c1558ddf053a 0xa3c43587950196 0x104c5a9806d098a) (w 0x194442d80c50816 0x70c42f898b0d9e 0x216440888611e52 0x13a4020886d09be)) (q (w 0x2dc0d087d70136 0x10c71f892e80db 0xc7c2918a41079a 0x218a062c2bd098a) (w 0x20f44df812105be 0xa0c6ed829310ce 0x26c274804109be 0x4840a186a08197)))) (q (q (q (w 0x215c0a0804108b2 0xb7c58740cf82e2 0x255c42d80f110ca 0x32c13e883d019e) (w 0x10c520831719ce 0x10cc3ea840b1c26 0x3144ac886b09d2 0x21b46418141022a)) (q (w 0x5c442b805f00ba 0x34340b98ca710be 0x1040dc806d0376 0x2192021c7d70136) (w 0xdd4078886301c2 0x6cc20884a910b6 0x217c0218c770a46 0x34340a08c8302e6))) (q (q (w 0x6ec0dc801901fe 0x10443684df12b2 0x1282021c7d70136 0x216c07f849f148a) (w 0x114050809f1796 0x11640888610006 0x218c492831110cd 0x13a46db88650586)) (q (w 0x6f202fc411080a 0x2c7c66087850586 0x50402f885b12d2 0x1a940228d0d036e) (w 0xab414b878d0e96 0x12dc42f80190ca2 0x101420884a90582 0x148c4a983f709ee))))) (q (q (q (q (w 0x10443684df18ee 0x26c03687b5018a 0x1dba022c04300ea 0xb6420f83fb073e) (w 0x1d2c3528319031a 0xa5c42b879512ee 0x17645a2828f055a 0x25b442d8dc70bae)) (q (w 0x343408881150142 0x19446c08475090a 0x21b426f8859098e 0x10cc03a84e90082) (w 0x38fc5208ce7048a 0x1143ea80431c26 0x1f5c04d806d0032 0x2194161886280bf))) (q (q (w 0x25b414680ed05da 0xcf4686811500b6 0x2d7442d88671346 0x217c34e899b00b2) (w 0x21ac020801900be 0xc5c2198075018a 0x10c7098e3f1482 0x1ed404d80450faa)) (q (w 0x3cfc4ae405b80da 0xc5c02d84910232 0x1f547098e3f1482 0x10e04d8043008a) (w 0xe94435855b069d 0x21940a18863021e 0x19440a480f10566 0x216c433885f0b92)))) (q (q (q (w 0x1f5422584570766 0x10443684df0866 0x6fc3da80730032 0x1f5c04d8523008b) (w 0xc0202dc0430fe6 0x194442b87851bba 0x2ecc66e405f90da 0x351c1a3883d00be)) (q (w 0x10446538c51070a 0xa5c3528149174a 0x217c328805b0582 0x1ed404d80451626) (w 0x1f5c02187f3037e 0x11626f804110da 0x4cc09a8ddf1e6d 0x104c02283170262))) (q (q (w 0x6fc3da805b174a 0x1f5c04d80430fe6 0xe6424683d08087 0x16e7428042808b) (w 0x14c1098d0d026d 0xdac4354053998a 0x216c219828d0032 0x148443384b7098a)) (q (w 0x2e0c0c1851f0cfe 0x26e441e80530fe6 0x1ed4021838519a2 0x1bc6b8405380b6) (w 0x14c6738367033e 0xa3420b40538086 0x339c43585c1107a 0x217c09f89510ca2)))))) (q (q (q (q (q (w 0x219c22c84fb079a 0x10c020886d09be 0x1f54219805b0f6a 0x10c0c180530816) (w 0x17e02980431a32 0x17c036c50918ed 0x147a029c04300a6 0x64c0c883850266)) (q (w 0x10c68681b700a6 0x4b40958d8880bf 0x17c0ae81b70252 0x138202fc0530086) (w 0x215c031815707aa 0x17041a186510166 0x13ec65483e710be 0x13a40cb81950326))) (q (q (w 0x104436851f1c26 0x172403d805301f2 0x1fcc0c188670876 0x1ed442d804300be) (w 0xc44650406380b6 0x645e3844300df 0x137c03184b70266 0x172403d80530082)) (q (w 0x17c3f9818310ce 0x216c021805b0f6a 0xdc64f81fa80c7 0x4ac18d85c10166) (w 0xe141e083cd19ce 0x147c2918197192e 0x18c4e8805b00be 0xde021805301e6)))) (q (q (q (w 0x20f443185130811 0x103448c89b90622 0x148466888570886 0x142400c8385178e) (w 0xdc5d284b70266 0x1ec0c188670b92 0x137c42d805f0fe6 0x16c3da804110da)) (q (w 0xde021805301f6 0x14c07d817f0a41 0x5fc03680370086 0xdc021805301f6) (w 0x1060b08de0806f 0x10e42d85c900dd 0x353c0918e8713a1 0x14e03a8081107a))) (q (q (w 0x194403980190086 0x111442f886710b6 0x325c27d8505166a 0x2d3c28f852310da) (w 0x10e74287b509be 0x16e43182c317c9 0x3b94156831112ee 0x10442f8bc902be)) (q (w 0x1034207885b00a6 0x6433f84330806 0x12dc284853310ce 0xb045d284c30306) (w 0x3a143da84df0086 0x14e188805a8087 0x34c402dcd1b0a3d 0x5046f0405f8cfe))))) (q (q (q (q (w 0x172417081d700c7 0x1b40c1886680db 0x1ed403d80730032 0x1fcc01b86531d0a) (w 0x216c42b804309be 0x142c1b4406d80be 0x1b6036886d00df 0xd8466a840d0ce5)) (q (w 0x246420680528137 0x60c29088670866 0x12dc00c84bf0f6a 0x1fcc02f807b10b6) (w 0x21b432882b312de 0x2cbc42f8ba50136 0xb0402184df00da 0xb2a029ce850a3e))) (q (q (w 0x218c5f2841d07aa 0x6415981d912de 0x1ec03985c90876 0x60c433805f10b6) (w 0x142c284886d0ca2 0x10c26f87f300a6 0x2cbc42f8e850f6a 0x181c116404380da)) (q (w 0x1b603e82f080a7 0x123409d8baf0909 0xc5c18d800a8137 0x2864dc8bce813f) (w 0x1ed2059c9c5035d 0x10c79487d71e86 0x219c2e48001006e 0x3282065c85700b2)))) (q (q (q (w 0x1cc00c80cb074a 0x33e0b886d68197 0x264206dcb5d1709 0x8a2070c16f02e6) (w 0xa3403640ed849a 0x3e607f8af680db 0x22e207dcce50559 0x5fa08bc8bd0b8e)) (q (w 0x48633f85230902 0x273c1c98e051271 0x126c14b89d904a2 0x82467a412993e6) (w 0x4ae52f82e7052e 0x4b61a3814107b1 0x2cfc1c48da7102d 0xa0c1a383f48263))) (q (q (w 0x4ce1838389070a 0xa7c1c383590129 0x3645118462812b 0xe941ba80fb08ee) (w 0x98415f80490116 0x4d60fb841e81b3 0x4de442810b1b19 0x20fc1c0822506fd)) (q (w 0x15dc1be8391071a 0x108209fc86f0002 0xdfc4bb821d1d3a 0xe341c5837d055a) (w 0x5762e785770722 0x57e1c7838d0c81 0x5862e6864f0559 0xfa0afc65902bd))))))) (q (q (q (q (q (q (w 0x9043dc4173853e 0x14fc03f84330ab2 0x25bc48884210836 0xe2c0858d8d0e7a) (w 0x174c4428391071a 0x224a0c8c1431112 0x24844a5886f0ca6 0x78c03a84330ab2)) (q (w 0x108420d81958a7e 0x1bf44b7891105fa 0x363407d87410e7a 0xe3c1c8838d0716) (w 0x50c44485d3110a 0x106c0ca8544832f 0x25bc48882ad0842 0xe341c5873d0f1a))) (q (q (w 0xb120cac5d30722 0x34437888700ce 0x224c14d86530ca2 0x1564092894b0bde) (w 0xacc2a2853f03c6 0x1c34393896f1652 0x6ec03a80a50842 0xe2c2e98391071a)) (q (w 0x363c329886e80cf 0x49414f8d671126 0x151429f81e30ab2 0x1c9c4b78b290566) (w 0x3fc03384330836 0x6443fb8239032e 0xe2c0b988830ba6 0x22241778391071a)))) (q (q (q (w 0x1fda033c0730286 0xe340af84d5154e 0x15640294125871e 0xa0c2f586db023e) (w 0x224c443826d0b5e 0x194c32c83271122 0x1fda029c86f0476 0x298c3dc817500fa)) (q (w 0x10cc20d8883089a 0x47e03a838d0716 0x220c3ce8a0d0fed 0xe2c03a811f0f06) (w 0x35243fb415f871a 0x87403988850216 0x1d8c4bb815f04e6 0x14c17e80ff055e))) (q (q (w 0x244415986fd05f2 0x1d944ec88f90f0e 0x7b41c583910a8a 0x222403388410baa) (w 0x38a4449415f8286 0x14c0af88870ca2 0x23e43c389110566 0x1bf417c82af13b2)) (q (w 0xe442ea85450eca 0x19c42081ed0716 0x1b6a0b9c1431112 0x874136828306b2) (w 0x221c328889302e6 0xacc17c805302be 0x24444ec86fd0f0e 0x7b42a2876511f2))))) (q (q (q (q (w 0xe2c03388410baa 0x14e0a188890722 0x1e0a033c2831b59 0x224c3288887023e) (w 0x9cc3a8807500ce 0x24444ec89770566 0x7b42a287650ec6 0x22241c8838b0baa)) (q (w 0x19e02983070286 0x50c1778e77012d 0x210408fc29f046e 0xa7c73b406780ce) (w 0x57e11b814305de 0x151417980731b19 0x10cc20d87271652 0xe2c0ca815f1556))) (q (q (w 0x174c0298391071a 0x1d420afc1431112 0x15143b289d91a5a 0x174c0af884103da) (w 0xe441c580671106 0x14c18381431112 0x25645f88d8c80cf 0x10843ce80750fee)) (q (w 0x1e344bb838d02e7 0x17540f685450ec6 0x22241c583911082 0x39ec63b41918286) (w 0x644033821d1106 0x19e0c888830892 0x19c0af811f1105 0x14c183895480cf)))) (q (q (q (w 0x20472987b880a7 0xe2c20d84210866 0x2f7c599411f871a 0x220c62383e91e96) (w 0x221c2d782b7023e 0x8ec32986591126 0x1d8c48889770566 0x21042ea81ed0a8a)) (q (w 0xe2c033886f00a6 0x14e0a188890722 0xde44378c331081 0x254029c0530002) (w 0x21bc000815c80cf 0x14c445829f00ce 0x15642ce8cb0823f 0x2ca4574853f0b02))) (q (q (w 0x19c1be82a50566 0xe341c5811f033a 0x14c44585cd0722 0x17ba033c1431112) (w 0x2ae41cd856d0552 0x220c10a82c90b72 0x221c51c88310322 0x32432a83411126)) (q (w 0x151448882b30c9e 0x210409f837903da 0x222c29685cd00ce 0xe2c0a1888900a6) (w 0x123c44840538722 0x50c087888900cf 0xa9208fc3910716 0x57e08f815d9652)))))) (q (q (q (q (q (w 0x172c1c8838b1579 0x2420cac053111a 0x3a54443419780e6 0xde40a1815f0ca2) (w 0x224c029888d0b96 0x67e4208073032e 0x1d8c4bb878d02e5 0x220c1c6838b023e)) (q (w 0x14c44685cb033e 0x12a461541739082 0x22141c7838b093a 0x221c0fa8086833f) (w 0x65444586591112 0x172c1bc813f055a 0x21bc029888d1082 0x1e340c8888302e6))) (q (q (w 0x221a0d9c73d1222 0x22240fa80870d2a 0xab4488874b032a 0x267c449865318a6) (w 0x222c0398d8d01fe 0xe3c1c6813f0366 0x223442085cb06f2 0x220c0b9886f00a6)) (q (w 0x1cc09b40878322 0x21e04387f70366 0x78c0a089b507d5 0x2ca43a5854509aa) (w 0xe341c582a5055a 0x10540ce838f0722 0x3fc092413f846e 0x196415680fb0e96)))) (q (q (q (w 0x10540ce838f0716 0x222c20383ba824b 0x6741c8838d027e 0x494437877f082a) (w 0x171c0398885110e 0xbbc029888d1112 0xc40fe413f810e 0x8dc4908555196e)) (q (w 0x21bc09f86551116 0x171c1778887024a 0x2214029888d1112 0xc604380ab00e6) (w 0x1cf4488810f00cd 0xe2c50c80ff103e 0x14c44688890722 0x19e0438073110a))) (q (q (w 0x224c2478a33033d 0xe2c11d86531122 0x21bc029888d0722 0x4945f880fa824b) (w 0x2ac018806702ea 0x22242e3838f0716 0x6740438053111a 0xc60398885082a)) (q (w 0x4dc39e8911023d 0x223403980310fee 0x3e43fb403180a6 0x19e04381371b1a) (w 0x22242e3800102bd 0x49207cc053111a 0x3e432c888700e6 0x1ee207cc88910de))))) (q (q (q (q (w 0x1e3420d843b00ce 0x171c1c6838b12ee 0x220c029888d1112 0xfaa033c0730062) (w 0x8e4052870d02da 0x1c9c4e181370fee 0xe3449080750842 0xc4441808705de)) (q (w 0x15140f1807301f2 0x22342e380670ec6 0x22241c5839100a6 0xe441c68b9f1116) (w 0x19c3b58053111a 0xc404688928063 0xc60a1808701f2 0xc601880b510b1))) (q (q (w 0x263a00ec6990039 0x58c19081690ca2 0x326447b405382ce 0x19e11b85551abe) (w 0x1ce2043c2571575 0x26240d5408d83b6 0x3894024887281f3 0x1bf43bd8ba105fe)) (q (w 0x350a07dc031123e 0xe141c483650532 0x2e4c0568dc9016a 0x353c5c940ad816a) (w 0x47e05a8a170cd2 0x2e4c08f80e101b5 0x285c05a817b0cd2 0x650b80ad0002)))) (q (q (q (w 0x1502056c13d1761 0x18aa06dc00102ba 0xc440c40ad815a 0x47e1fe872081c3) (w 0x2bb4042808b0039 0x270c27c8915113e 0xafc3608e230192 0x1cc457810b0ef6)) (q (w 0x504263882f01a2 0x20140bb80eb01d2 0xc405a886702de 0xa8444f401d8002) (w 0x32454284f9122a 0x6b435182ad1c46 0x3ac0748141003a 0x23440b7880502ee))) (q (q (w 0x7600080b510ce 0x20140df8f290f8d 0x279c023408b8fca 0x1dec07c86bf0d76) (w 0x1cc1a688af0216 0x13e46f888e50f8e 0x5dc43d88050282 0x19f405a88670fca)) (q (w 0x13a446885d511ea 0x1b1c07588ed122a 0x5bc0b2808b003a 0x219a00ec1430002) (w 0x2c744764047816a 0x388c15f81430d8e 0x13ec0ea808b19de 0x138c00088050216))))))))) (q (q (q (q (q (q (q (q (w 0x1cc4578243003a 0x49605a886716ba 0x1410d8b9b0761 0x7412184e7024a) (w 0x50c29641378012 0x49410d81370762 0x90c00e8009000a 0xc6c18b836e803b)) (q (w 0x267c60780b0824b 0x23d2004c009000a 0x132455841378286 0xab44bb878d0836) (w 0x227c46888ed15da 0x25dc09a413d8002 0x4f209ac001055a 0x12dc21988af0286))) (q (q (w 0x267c28f85210952 0x22f427484f111ca 0x740028f7d1eb6 0x4f6503815b0fca) (w 0x129a09fc14311d9 0x12dc4b383b5078e 0x1494303821882bb 0x2394499834d04b2)) (q (w 0x457b8c0f04a2 0x1b4c0f78eca82bf 0x393421c89ff0c02 0x23440af87c704d6) (w 0xf6c1eb80e10286 0x1d2c48884d31b6e 0xacc22e879512ee 0x22bc199828f055a)))) (q (q (q (w 0x34444f813f02ba 0x44445e88c9105e 0x3ac06f80e90282 0x147be8f5b10f6) (w 0x281c0ad87e5003a 0xc409e80b510ce 0x341c18c40e18002 0x874764879507aa)) (q (w 0x22f4180828f05b2 0xd3400e8f5b0282 0x94409b800110f6 0x1df44cf88e50002) (w 0x1f940028f7d01c2 0x38609e8a0702b6 0x1e34250814315d9 0x445e8659055a))) (q (q (w 0x4ec10b8dd281d3 0x10dc544413b8272 0x227c74d807f0726 0x38c28f805b0a16) (w 0x42c07980050276 0x38454287c7100a 0x27a443d40e3803a 0x1484207819b01d2)) (q (w 0x12a45d285090cfe 0x3cc00e800501c6 0x3844028a850216 0x17c09f40e39d0a) (w 0xe4a023c04701c6 0x38e4028ae714b2 0xe9c40786010165 0x2ee4219807f073e))))) (q (q (q (q (w 0x148444f813f0216 0x20bc05a867f10ce 0x3a8c3e388bd1192 0x3a8c3e381bf0002) (w 0x147c25484b7115e 0x20140238afb0fca 0xc8a059c01d01c2 0x1f1c09f887b037e)) (q (w 0x36046ce817f0122 0x3a629187e5117a 0x4d412880751915 0x112c44f813f01c6) (w 0x42c45e88c9105e 0x10cc40280b510ce 0xa4c04640f38002 0xafc1b68137011b))) (q (q (w 0x373c0df80e5024a 0x7fc07987c70136 0x123474d81431c26 0x11d411e85030916) (w 0x1429180e9072e 0x11c57d87e501a2 0x42c24880b3003a 0x201454280b510ce)) (q (w 0x346000810f01c2 0x2ee409f839d1429 0x396000810b057e 0x3a609f8b47026d) (w 0x10ac2698419113d 0xa1403a874b073a 0x1f1c0748393055a 0x141c74d80e5037e)))) (q (q (q (w 0x2e9426187d518a2 0x219c08580d10952 0x1f9445e8a85016a 0x384402804715f6) (w 0x405984e9003a 0x2ce0008270808f 0x6aa068c00104e5 0x40d740e58002)) (q (w 0x3ce00081ac81d3 0xbf2092c0010361 0x417f41358002 0x4f600082608277) (w 0xa3a09fc00104dd 0x4148415b8002 0x57e000829682bb 0xa9a0b2c0010549))) (q (q (w 0x415641678002 0x5be00082b282d3 0x1a5a0b9c0310955 0xc434c417b8062) (w 0x65601886908323 0x9420cdc001057d 0xc4636419d8002 0x6ae0008b8a833f)) (q (w 0x12a0d6c0310edd 0xe0a025c0010062 0xc45a141af8062 0x6ce0188eac8363) (w 0x9a20dec00105cd 0xc406b41c38002 0x7560008ef481af 0xc2a0ebc0010975)))))) (q (q (q (q (q (w 0x44df41d98002 0x7be00089c683b7 0xd720fac00106a1 0x43d141f78002) (w 0x7f60008eb483f7 0xdd2104c0010f15 0x457e42138002 0x85e000837a842b)) (q (w 0xeaa114c0011745 0x4188422d8002 0x90600082f6847b 0xb52122c0010771) (w 0x41e242518002 0x98e01883dc84c3 0x1692134c00107bd 0x40c2426b8002))) (q (q (w 0x41f641858062 0xc4000806484db 0x13e000804e80cb 0x4aa011c0010045) (w 0x41fc412b8002 0x9c600085bc84df 0xb72139c0011529 0x406c428f8002)) (q (w 0x40b040318062 0x3e600080f881b3 0x1fb2000c00101f5 0x68439140fb8342) (w 0xa460398d5c82c3 0x8f214bc5d30625 0x38bc6d2423d8ba6 0xa8e0d0831c8543)))) (q (q (q (w 0x25fa0fac32103e9 0xa42152c67f1336 0x31dc27d83cd07a6 0x2e940df87eb0a3e) (w 0xe6c58b82918736 0x2e944058b49174a 0x4fc15780ee854f 0x17244c1817d131e)) (q (w 0xc1c65f803d11ca 0x121422b810b114a 0x3a1473f848d008a 0x147c63b886d1e52) (w 0x1cc45a880b016a 0x1faa01ec2a7174a 0xf43e681bf1292 0xe4a01ecba51016))) (q (q (w 0x10dc08589831d86 0x172405f8193116a 0xf044528139094e 0x13ec436805b079a) (w 0x1fac28f80b518ee 0x202c3e681bf0522 0x2e941cd897511ca 0x3be5d2839b14f6)) (q (w 0x28941f1823309a5 0x17244c1817d02ce 0x30c06088e502c2 0x230c4528cbf013e) (w 0x13a4022848508ae 0x31dc7948e851cfe 0xf45d2880b0a3e 0x26c28f40c181de))))) (q (q (q (q (w 0xe5c01e80030182 0x24da001cba501de 0xf622085b112d6 0x93a060ce0304f5) (w 0x297a061c34b04a6 0x34947b840ef8286 0x17044dc8e188273 0xc6c70c41619996)) (q (w 0x2c0c2cd417d862e 0x351c6b4827e8327 0x5a2119c0b5053a 0xa462e983a50aca) (w 0x672153c10d0f79 0x7b44f042a99a8e 0x88c0d842ab8412 0x1a941978301043e))) (q (q (w 0x1e5437b42ad82be 0x1fec363815b0eea 0x331418d8b568567 0x75206fc0df001a) (w 0x24fc42e41d594fa 0x9e60f18278856b 0x9b61368a2902c9 0x385a15bc0910de5)) (q (w 0xaf64538ea51472 0xade56882b71261 0x67215fc69b0339 0x357c0ce422b8456) (w 0x19e033819c8583 0x672046c0b50119 0x7f43db42c394aa 0xb2e2e688648593)))) (q (q (q (w 0x7160e381c501a1 0x218a166c0430fad 0x200216ac8670b8e 0x216a16ec7ad02a2) (w 0x1d62065c10b0196 0x225a0c8c5270322 0xbac466420b8416 0xb8603288ba85bf)) (q (w 0x12e2173c6f90e8d 0xc9409d42eb80e6 0xb2e165886285df 0x12e217bc1830fc1) (w 0x1c2c1df42f9896e 0xbfe08582ea85fb 0x75a185cc0f0f85 0x20b465a43118952))) (q (q (w 0x1f4a189c4491a2a 0x14dc12a417382e6 0x2d4065431b8a72 0x93a18ec4c70062) (w 0x49218fc4d31a12 0xe7424c842f00ea 0xa4426584a2865f 0x89c4af4333874a)) (q (w 0x20e2113cbf70a32 0x71c0e5882b18ce 0x24e0498ec0838f 0xa8e0cd80630545) (w 0x261c44e818d0fb5 0x1f621a0c9e7144a 0xd0e3db81bf00be 0xd2e2908b6508b1))))))) (q (q (q (q (q (q (w 0x1f644dc8ccb1729 0x22dc170434f837e 0x55c5448ec303c2 0x1cc069810b0346) (w 0x226403288a485c3 0xb840718271038e 0x5a4351810b0342 0x3420e3c07301a6)) (q (w 0x49419386c31362 0x9c444e426f84de 0x1a8c08582e1038e 0x71e03980d302d2) (w 0xb865208de90089 0x196462806511ad 0xa1e14582870361 0x784032c06511a1))) (q (q (w 0x4d20f0c225065a 0x10f40f682830d8a 0xf640e4834700ca 0x25ec0f081a304ce) (w 0xdc0af89d902ca 0x32f465b4065816a 0x26e471b41e18862 0xc9e66585c10517)) (q (w 0x4ea1a8c9b91c35 0x1d421acc2fb1c3a 0x227c192c325050e 0x298c1ac889b1132) (w 0x4f417d80750112 0x25ec0a0815305fe 0xd660af89d902ca 0x2d41aec0730d59)))) (q (q (q (w 0x224192436182ae 0x22dc1b0813d0276 0x54c4828a8914fa 0x5944bd80b502ae) (w 0x54e0a1815f13b2 0x54a0c8c1cb0321 0x54e0a180b506b2 0x72e0f682ef0659)) (q (w 0x1504101855b0619 0xac40d781910dfe 0x387409d813504a2 0x2d4071889b1036) (w 0x594594897b0342 0x2240b486a304e2 0x38e08583930106 0x34c08581a30395))) (q (q (w 0x2a4409a41a380e6 0x9fc10e81e30602 0x6be0b2897b04fa 0x1f0c44d82ff03f9) (w 0xac610e80f884e3 0x33847b481ed04dd 0x9ba177c67d0342 0x3b9477f8a7d011e)) (q (w 0x35a047c6590cfa 0x22409d8135059e 0x15fa024c04903da 0xbc4026824702f6) (w 0x40408381a5065a 0x3a2026c19d009e 0x247c37e80e50092 0x35e1d7809a8093))))) (q (q (q (q (w 0x3a605a82ff10ad 0x1d4531805f03f5 0x3a40cd813d0282 0x31f2080c1690d46) (w 0x2346a28cc9062e 0x12dc07f81431372 0x2d442b810b0972 0x21dc40a8577009a)) (q (w 0x13605a88570286 0x23464d82e3102d 0x8cc6a3829d1c8e 0x7f403a819d0f6e) (w 0x21c4026813d05f6 0x50c0b486a30202 0x4060398e94809b 0xa94083c99f1305))) (q (q (w 0x5ee0a182b9009a 0x351403f83cb167d 0x21dc79489b90f6e 0x3a9441241a58286) (w 0x12e40d289b91306 0x21fc0a1808d00e6 0x303c4c141a58476 0x38ec6828f29048f)) (q (w 0x21c40d2819d03da 0xae402680e902f6 0x50c05a887710ae 0x5fc06b84a6809b) (w 0x148c28f8121088a 0x42c25c8b47096e 0x1145f140d781fe 0x339c4cf867f19e2)))) (q (q (q (w 0x2d407f80d70086 0x3e206bc143011a 0x33f41a387931eb2 0x267c33f8cc909d2) (w 0x3ec0cd81171e82 0x23402689b900be 0x1cc15280d70286 0x1340a9819a81af)) (q (w 0x50c06b88f5033a 0x5c041811e81f3 0xb6435e80d5031e 0x85402b834d04c2) (w 0x105433f89f109d2 0x1f5c433881110c6 0x217c48d80b50086 0x1342bb80b505fe))) (q (q (w 0x50c06b88f5033a 0xc8c42f4017854a 0x23d4152801701f2 0x1340a180b501ae) (w 0x15e06582ea802f 0x2144358191091d 0x594130810f1652 0x12e41d281090206)) (q (w 0x219c42f885b00e6 0x2d402b82ff10c6 0x5c476804d0aee 0x1f4401840858286) (w 0x3ca46f082710fb6 0x5040b486a3098e 0x1cc25c81430336 0x12e2065c19b028e)))))) (q (q (q (q (q (w 0x204442d8073063a 0x50c05a80cb10c6 0xc601884b88197 0x241433c88230966) (w 0x66c19181f501f6 0x32c06ac1430342 0x50c00b88ed010a 0xa9402b4017809a)) (q (w 0x15e05a835d016a 0x12a45dc806f1e25 0x13ec6f0851f0282 0x26bc59140858286) (w 0x2160428141028e 0xd2c254899917ed 0x2fc79040cb8a3e 0x13e463b8ce115ea))) (q (q (w 0x50c79480cb09ee 0x1b0c4b781a10ca6 0x1cc25c808501ca 0x13432c8057054a) (w 0xecc3da4085802e 0xe940f789a70952 0x1cc3eb84b9028e 0x218c433804310b6)) (q (w 0x50c05a82a5010a 0x5c026865900ae 0x15e00b8107009b 0x3ec4d38c0f1e2d) (w 0x1cc25c83a500de 0x3d6c4c180571dfe 0x50c00b804d1282 0x31da026c059002f)))) (q (q (q (w 0x5c02bc449007a 0xa7c0178a9c810b 0x7ec0fe819d0f6e 0x57c17f86a30092) (w 0x21dc7b1887102d2 0xbfc06a402f8286 0xd1c1588d568093 0x2cfc1c48387102e)) (q (w 0x23403984b90216 0x1ddc0ce8157053e 0x50c017804914be 0xbe042804d002e) (w 0x914024c4571859 0x246c00b80730972 0x21442d85d3009a 0x2d40a1802f10c6))) (q (q (w 0x3aec00d8824805f 0x16bc51c80ad05fa 0x5c042804d1306 0x1eda00bc02f0476) (w 0x84c0a584a90766 0x42c43b887b10e2 0x5a44bb803701a6 0x50c05a807311da)) (q (w 0x112c5f08c768037 0x50c00b80730686 0x1efc02f84ae805f 0x2f8c6d582e0809b) (w 0x17c678867f062e 0x1d40d78d530532 0x267c02681570726 0xdc069810b168e))))) (q (q (q (q (w 0x2160398e95016a 0x2fec19781a31171 0x13a41ea84a1093e 0x39fc3c08c370952) (w 0x1cc069810b0896 0xab2056c0b5006e 0xb3c14382030096 0x94409a813b0322)) (q (w 0x1f0c3e087af131a 0x20c044807d0e92 0x2b402681570726 0x1bf45948085033a) (w 0x1a8c3c6874b13b2 0x6840b4815f02ca 0xdc069810b0aee 0x12e0398e95016a))) (q (q (w 0xc5c02280251481 0x360424689b91e82 0x9647a805b0a3e 0x17c67884bf17c5) (w 0x2345a3899f004a 0x3a54017804b11ea 0x15c0a1801700e6 0xc5c1bb817c804b)) (q (w 0x13ec1e68a411372 0x148c28f8b5308b2 0x116c5fb8ba4805f 0x3ca401784a9093e) (w 0xdc069810b011a 0x9447681690f1a 0x50c05a801700e6 0x68c6f087e0808b)))) (q (q (q (w 0x273c1c98141028e 0x34c08581a11e52 0x57c37e801b006e 0x50c05a807311da) (w 0x6c022819c8037 0x11602c8025002e 0x241477583111d05 0x11c03a839301f6)) (q (w 0x326c6ab81cf0466 0x39b418382e3102e 0x42c6a38e47053a 0x5c01b807301a6) (w 0x944768045016a 0x11e0878143011a 0x170a025c34f0f6d 0x276c66589b91576))) (q (q (w 0xa0202dc06f00af 0xc0410e89171536 0x6bc6a98cc9068e 0x16c07d839300ea) (w 0x42c04680470096 0x5c01b807301a6 0x50c4768045016a 0x38c76a4047804a)) (q (w 0x15dc0d080fb0726 0x11401b80d30216 0x5c039802511da 0x472042c143016a) (w 0xe4c48286790666 0x6840428e85139e 0x11401b80d30216 0x23b40b4878d12ee)))))))) (q (q (q (q (q (w 0x2d400b8073004a 0x11c0ce40858286 0x229c40b4047810a 0x50c14f808d167e) (w 0x68c43a4085808e 0x1bf448286790666 0x5a40af83930f1a 0x2140ce8a5f139e)) (q (w 0x9402280470092 0x34c08581430342 0x2d400b803700e6 0x8844d18590804b) (w 0x2fdc1f28521044e 0x3ca40178ba509ee 0x5c0398e95011a 0xbbc18240458286))) (q (q (w 0x5047118af50952 0x13ec6f0806f0a3e 0x2d401b80d30216 0x5c0398e95004a) (w 0x1eda023cf290286 0x21643b887102a2 0xca41958a4b14c1 0x32e0df87e0815b)) (q (w 0x2b4137898d03da 0x273c023808b010a 0x3a54022819d1e52 0x34c08581430342) (w 0x2d400b803700e6 0x92022c0250cfa 0x6fc3ef4047848e 0x5c0238f170096)))) (q (q (q (w 0x11e012898300de 0x267c607808f0109 0x1bc07d8047033a 0x50c0228f5b1306) (w 0xdc03980d30216 0x5e01280b5002e 0x9dc5ff404580b2 0x260c023c5af1876)) (q (w 0x8ec0a18017008a 0x240c1504017804a 0x1d4012c29d0466 0xbfc0fe813d0f6e) (w 0x1a8c42b82a510e2 0x24c0a186c702d2 0x66a022c0b5002e 0x24c02182ff00c6))) (q (q (w 0x5c0a186c7016a 0x1f44039803080c7 0x66c5bc80cd18ba 0x1a8c26381a105fe) (w 0x24c0a186c702d2 0x18c02280b5002e 0x9403d4031854a 0xc43eb87b100ea)) (q (w 0x1a8c0228063054a 0x24c0a186c702d2 0xd2a012c0b5002e 0x2ddc22d83711552) (w 0x1e3428f85210952 0xac732403182d2 0xacc14989030006 0x26e45d28433005e))))) (q (q (q (q (w 0x13e40458f2918ee 0xc427484f709f6 0x1cc06980370202 0x2d404981a1004a) (w 0xe00b81430d8e 0x24c36382ff0545 0x6740a180b5002e 0x13a012c2a50006)) (q (w 0x10c42d87d7028e 0x5c049802510ae 0xa94001819d016a 0xc0ce82a50036) (w 0xe05a80170126 0x12a4201877915dd 0x2d428f85210696 0xe02c80028037))) (q (q (w 0x66a012c10b05f1 0x5c017c09305fe 0x6344f84031816a 0xc4432885f0fae) (w 0x1d2c352879501d2 0x5a40af815b0336 0x105405a80170126 0x50c363800301f6)) (q (w 0x10aa018c05f002e 0x12a4142839d1e8e 0x1d42258e7f0f02 0x42c00180fb0726) (w 0x24c03980d3006e 0x782022c0b5002e 0x134c48183d5047e 0x19fc03284e9033a)))) (q (q (q (w 0x1343fd8343133e 0x5a403a874b008a 0x34c01b810b0726 0x17c07d803100e6) (w 0x1b1c00180b50126 0x10a018c0170286 0x19e2022c0b505fe 0x11407281f50592)) (q (w 0xc400181a11d0a 0x50c36381690d46 0x11605a80170126 0x21ec02580850339) (w 0x13603980d30286 0xdbc70d830f0479 0x26e40b083271996 0x72c482404f8b82))) (q (w 0x6840ce8129139e 0x13c363815f0dfa 0x34c0858e85009a 0x684021804500e6) (w 0x50c00180b50126 0x22c031002e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8782498777479462647151603445055494),(1,14698364959),(3,98967590600839),(4,139099899060367),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,139104328958133),(11,15772106783),(12,14362787926),(13,6937178365189080449157099963940951),(14,131956093378672),(15,65892213201735360400973840),(16,130868802688602808906743815),(17,4501487489178407657542),(18,119300702855191),(19,9150517408498885935224),(23,579412160151280317937419018266),(24,131955288391711),(27,12214255649),(28,981886983818403975),(30,1085496716705767610),(31,16174932144),(32,14698143901),(33,12215099446),(34,131953878867999),(35,1139547061341741286),(36,1974417),(37,6862977004523472822303),(38,594273485399530031009900011551),(41,9298001272601998049403),(43,9298240006264544657565),(44,1974491),(45,1080993114930643101),(47,1695901),(48,770202957992124550),(51,1058448727105191982),(52,16174940336),(53,9777116656828877479946),(54,36876406926307849530499089),(55,2072733),(57,215),(61,7600878292668978028559),(66,4665464296356433557509201751105583),(67,103915929821352),(69,8855423530570867408929),(70,129208052736173),(72,16980295867),(73,128655344189563),(74,132506856153263),(75,132506722099376),(77,66801121486524786289016966),(79,12416549003),(80,810744151738138654),(81,102815746965651),(83,16980517079),(87,927828394523099279),(89,11142328842871013425166),(90,183),(95,9297870661063897899023),(96,76171182131347187582714022),(97,940929335145964265476970618906),(98,136904030019728),(100,15704932475),(101,8486204891525571403793),(103,102816082550923),(104,11142328842320922066958),(105,14362001441),(108,235303877828711),(109,4501501007125659009062),(110,7969948304130679472264),(111,810742501329780883),(112,131952066846832),(115,16980517083),(118,10994750418568285085706),(119,13825335343),(120,37783433350446340049707034),(121,1288047087694594062),(123,14020592917858610806844),(125,981886983817388059),(126,995394484165582994),(128,15436832975),(135,249),(137,8855364976076176875535),(139,1080990369036755034),(141,2007267),(145,96217939026059),(146,1288046537603203086),(148,326709956341614578355083301235488482082838),(149,569514684466248508106143555626),(150,57127464016953713325727791),(152,1053944579198673068),(153,7708226811039982214491112785936441),(154,1396146674501730326),(155,16107552879),(156,62568368277671416878448778),(157,1396146124410372118),(158,4501500967538407948302),(159,4501500980734158323734),(161,231),(162,1058466323049701515),(166,36876037883342183842832395),(168,34155954825249060334985233),(170,12617998490),(172,8043618173089699971210),(173,27716960366),(174,4501550553319099531320),(175,28992028782),(178,28186722414),(179,27918286958),(180,28723593326),(183,28455157870),(185,36573917203500553495830604),(188,1053968765031506022),(191,14228791503),(193,1974429),(194,2474726348679469029272289332609038),(198,940939013525403961419945697309),(200,477435987534888966),(201,1058456975187476648),(202,1751918947952836614),(203,2072763),(204,1058448728514551943),(205,4501500967538407981078),(206,1425454),(207,309521584144435491191459741730),(211,1499214),(212,129206509478086),(213,563012083009781840),(214,33853944816845430664527916),(215,3570137412177811975012650047455254),(216,247605841542286926641138581510),(217,30225322453892447301099559),(218,98968060428460),(222,4501500976335574876198),(225,3288653839),(226,1360147563759820814),(227,23021327195926065716005490083883753141909248548895),(230,113260301770782),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,6125881981042939786662924838977583),(235,4501550551669362327608),(236,36876406930837839584550929),(237,36876702119275415650828335),(238,257522661221303457866307723295),(240,69520872489714885332385934),(244,121509457936414),(249,9150666053128802877545),(251,34155991687194967395319822),(252,62265066808017147323080719),(255,1035927981128999046),(259,9298240006267967332527),(260,6125881982250684735394070776823822),(261,1135026966690226254),(264,16443416757),(266,1927609368179515495),(267,3948067152569081397327),(268,134155586912434),(269,102816350814342),(272,1859795),(275,139103993290957),(276,623994323983120669881689301039),(277,102815948431406),(278,15791547962859770724538),(279,14698586323),(284,8671005642625087955083),(286,36876406926325443863912462),(288,4868357715826667284900997350473759),(289,14698569875),(290,4178627032052374992877622380453914),(292,4501500982933450014746),(293,13577312605488510795824),(295,14020088513050138345532),(296,11437373171306787553299),(297,11585104777371481120794),(298,14020088513050675347516),(300,14020088513050675216444),(302,2007251),(303,13577312605488242360368),(304,4058693556219932827662),(305,2474726348679505940779234717130778),(307,4501487471584208085018),(308,302089712151728614191959236622),(309,76171181784504590567866398),(310,1360510172054992880833237118388664544451149858),(313,91277958146518317667762190),(315,16980476117),(316,792729753094307879),(324,139104328958165),(325,1035926882087174246),(327,70729761325728686972256298),(328,4501469472580807770126),(330,1058442131310518414),(331,31435871731116696058249230),(338,1794255),(339,3813563557017258452111071658619229807319375882),(340,12349218862),(341,411100980827020567232869563919178651787278),(346,837768498415755423),(347,15705260155),(349,12550799535),(350,139104396066922),(351,12550774830),(352,842268248410013742),(353,1058470170803527726),(354,1099007516393037971),(355,120410080764051),(357,1053968768856612918),(358,12214255644),(360,2028466291749515992488444611100712),(361,1099002568724856987),(362,1080990366620835894),(363,623996742093032377854448730280),(364,33248854650180116842668061),(365,13577312602188029493265),(366,4665345441417797239818646549028894),(367,206724829847640),(370,41210936217145906969877612866453569592),(371,8634071641874446803142),(372,131951999442974),(374,2454451367623780566116675438895118),(376,4501469454986541129742),(379,132506587021340),(382,1139547061341741225),(385,1035926882221416550),(389,139103656787984),(393,76171477306278366437564558),(394,76171182131343341104029850),(396,14020088505352482938909),(397,1711436586065633340),(399,63145348095389569864595380220344107034),(403,126455582531686),(406,4501469454986473979918),(408,11585104750433446215706),(410,109411771653779054783848495),(414,7711644345302210756754),(416,1032512722525215793708379258939),(420,100067303481398),(424,927840491030282318),(429,8633918495294235951238),(431,6125867125761287662359525789655054),(438,9150684067526239469746),(439,1080962878159519856),(440,128657626194065),(441,108202698242195238399959087),(457,36876296029657429610512398),(458,911196410293036462894704099358),(464,911200040096166688525549699102),(465,465523393786755840861655188370248951742470),(470,936862535436583047),(472,8338914725096383201434),(474,65289927305010855409868934),(477,579425459663898571157869510815),(481,1058466323519627468),(484,47758325754374840597831722),(487,12550840474),(492,36876296263860555367178266),(501,8670811983991410868358),(505,100949106358957873603928081),(511,60452969458773352296611974),(526,12322920481182758551566),(545,1135009372893569078),(562,11142342353119804121105),(567,121510397894811),(568,7637758287067730985106),(573,102815746990234),(578,121510330286216),(579,1135035761172635702),(583,13208413754460270772294),(592,1540279456911376406),(598,54408008319310177916690463),(604,1753174),(620,932341891634372743),(630,1540267),(639,8043748792322502131858),(651,120409141239967),(652,139104597401805),(653,8117274542246028509322),(662,15705358563),(714,8634058125027579117706),(735,120960977428639),(768,2028466291749516073564784185065478),(775,9298217485518434066574),(779,1058470167917576331),(781,76170960522693385527853179),(783,9298212935736029659259),(811,7261716728910819203424703360581662),(814,842260551895662620),(831,1802447),(846,14832853192),(849,3514655),(850,3547451),(852,14647165183078376472610),(854,8043744286519219970071),(857,3514641),(867,131957100691567),(874,11031603344631304355874),(887,8671005661869159088335),(889,138554170359931),(894,3547447),(896,62266321312731443424788495),(904,9298194954321929101383),(906,932341339932188702),(907,1035908187906162790),(911,1080944184179867760),(917,11585118278274758623261),(927,10670530575),(929,1745104),(932,8855148803294063091727),(933,3514715),(937,1116972981198831736),(938,1053922586415644778),(947,3416427),(957,10551929453568162258970),(958,113811198828691),(959,8486434621845811880075),(966,3514711),(967,136355885326525),(1016,12322933991431280402446),(1021,8633778867209890963487),(1023,972892431967518868),(1030,1932092624492707862),(1038,927821796849270862),(1042,8043618184635646017659),(1048,98968060395688),(1050,104576695564619044209549341),(1053,1135006073687965820),(1060,13577366650333038239821),(1107,1974441),(1142,131956832059503),(1143,1612349146718330915),(1146,131956831797359),(1147,810744151738220686),(1150,304564685535858085533243981838),(1151,3449209),(1152,13208413754460270542886),(1160,3481959),(1163,8486322025257252348046),(1170,1117025214175879373),(1173,827016490278240978391219650574),(1177,108202661326189092844003375),(1182,8486484144393913065499),(1184,1035947773545898086),(1187,16980517071),(1190,14765744282),(1195,16175005903),(1196,14429708430),(1197,14429708442),(1201,113811198828698),(1207,3481935),(1210,16175005897),(1211,3514703),(1217,138553096355963),(1221,9298140911678505844881),(1222,8486322008206566809616),(1223,1134987379708313724),(1231,2072783),(1232,16980353224),(1240,3481903),(1242,932341341542989959),(1243,896306371543924372040243961903),(1244,1433769),(1245,7261716728910819167369514036420638),(1248,1139531116812337362),(1249,3449175),(1253,26296202859679909463449614),(1255,927828394320977935),(1256,819735405792378934),(1260,3547439),(1264,8855473062466562695215),(1265,16979976365),(1267,3416445),(1269,71032730812578761746538634),(1271,113812004135051),(1272,100063880265782),(1274,1135006074023149614),(1284,12550660243),(1285,12550840490),(1288,842260551895662682),(1289,128658297176175),(1298,3416411),(1304,8486488679886492393677),(1306,113813212225695),(1308,16980517037),(1309,2231320098345942469635742246363153),(1311,1482931),(1319,1035941174596984862),(1320,1053955573106466846),(1325,272361317486784133336708333582),(1326,9150670557827942449320),(1327,126457662529583),(1332,3481969),(1333,16175038679),(1335,792729753094414482),(1338,76170813119880326979903527),(1339,9298244509318241452204),(1344,9298010295746184970396),(1350,1135026963469000734),(1362,704566),(1368,12618036865563303231567),(1372,132505379938511),(1373,98967590625448),(1377,113810125013127),(1379,129207784136843),(1383,65893098771575330949005467),(1385,1135039062928752751),(1389,466993),(1390,12416548999),(1391,1053962723153666195),(1398,8855473096552094556231),(1401,96218677321870),(1402,1135020368278282318),(1403,96217938968721),(1404,8633913992245169840270),(1409,124806650757288),(1410,1085481323139809415),(1412,8634004047191259602959),(1423,13892837511),(1424,1135009370343432208),(1426,14020088508102268911676),(1428,3449191),(1430,108203325476538537428508710),(1431,14698373277),(1433,9150670557827942711496),(1434,16174973137),(1436,124523824041339880718663760),(1437,1035945575932190859),(1439,1482928),(1440,1080965077316993168),(1442,16174768301),(1446,9298240006262598221958),(1448,87421510361227),(1449,1769677),(1453,10671513742),(1454,14698143891),(1455,12550660253),(1456,102815948423322),(1458,1802441),(1462,842269349062525062),(1463,8855473083357954695207),(1464,8634058098081557733406),(1466,65893357062023359596052636),(1472,6715263390866586460175),(1479,13960315080),(1488,10551929453568162258958),(1490,1777868),(1506,12765561280206010277917),(1510,139102919286943),(1511,810742502202261534),(1512,16980517080),(1521,8671005660219757420744),(1522,6774904225824438300009259652792334),(1527,1704025),(1542,8707921672962785812686),(1543,2072721),(1553,10604036126),(1556,16175038676),(1559,1974473),(1561,132506923262127),(1562,16980336848),(1563,8486479672687237652682),(1565,139104396075209),(1577,1909594969066029115),(1583,113812742332555),(1595,1704140),(1597,1135033564565299302),(1600,761937),(1603,1058448728716075162),(1605,96218408689806),(1611,14832697501),(1612,102816485294234),(1615,15503638582),(1620,819754099772031030),(1627,8486322025257252274310),(1633,8670987648019868237962),(1634,1441961),(1635,1384593),(1636,1540277),(1647,103366643761299),(1648,1135033562417815654),(1649,6369300612288459218998474782474287),(1656,138553096478876),(1660,70730204160225930347012234),(1684,121509995208846),(1685,13892837521),(1693,98967926202503),(1695,810746351097077906),(1698,837768498281513018),(1699,12349464721),(1700,986391134678106271),(1703,11745353863),(1712,70729023469513376347185294),(1717,69520060742900351029821599),(1723,788217355763310608),(1728,1135026967362044060),(1736,8043708243427744768027),(1743,96768768532615),(1755,12765628834750780792858),(1758,596757829582484924594896044208),(1760,1135009371282956318),(1761,15503441950),(1770,8634058125027780444298),(1777,8486340029207381065789),(1781,7822360836893427728552),(1782,10671497351),(1786,120408268595339),(1790,1058449279075877039),(1794,8855148803289835233310),(1797,981871590655615111),(1798,8080516174183870578843),(1801,1769641),(1802,8375664084311025746090),(1803,1053941280395296874),(1804,810742502202146832),(1806,8486430115490425069607),(1809,1135039059975954544),(1810,11437373169657520111647),(1814,8633913996085943459883),(1819,1035926881885814886),(1827,12617900177),(1830,12322888959833724805134),(1831,113812943659143),(1834,792729753027199111),(1838,1058470171944280203),(1845,96217939001489),(1851,8597218666330316988586),(1854,1135039063197180016),(1858,1286289),(1865,1035948325181448397),(1869,1135039062123438192),(1872,117110606110860),(1873,1802385),(1874,2072757),(1891,1053944579600900150),(1896,1135035759562022942),(1898,7600896314764337471503),(1899,8855364976073895190575),(1901,12550799517),(1902,1135026962529476624),(1904,12550774929),(1906,981886985562972214),(1907,981883686357368922),(1919,981897980947685454),(1922,837765199746654367),(1923,120407194738827),(1930,1135035758622498832),(1931,981886983012835344),(1933,1974492),(1940,1794193),(1941,100949475365900790123339790),(1948,1080982671650783376),(1958,91277847339953085911261201),(1960,16980459677),(1965,1080983769819603056),(1970,1053968767246000158),(1976,7637740263871517638790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574514 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x50c36380b5005d 0xc02280fb002e 0x3c4607886c805f 0x217c42d87d7016a) (w 0x2d4049802f10ca 0x11407d8031002e 0x90442d404f8006 0x2d4027802f10be)) (q (w 0x1140188003002e 0x4d412b8278805f 0x391c14e83071502 0x71c76a404f9a8e) (w 0x1bf40d0804f033a 0x42c1c9807502be 0xdc03980fb01a6 0x50c36380b50126))) (q (q (w 0x1140188c0f002e 0x1c02027c02f0006 0x18e4dc8ea513c6 0x19644b83411149) (w 0x19403f801f017d 0x1fec026812900c6 0x42c0b38393009e 0xbc03980d3006e)) (q (w 0x1b1c018804501f6 0x5c04981430342 0x12a00fc003016a 0x273c0ce829f035e) (w 0xc60c1801e805f 0x30da022c049003d 0x14841738d29084e 0x12e224807312ae)))) (q (q (q (w 0x121404d8029094d 0x25d45e88d810902 0x3fc01284b90a3e 0x2d4049819b048a) (w 0x12c509803101f6 0x50c00b8003003e 0x1ec1304025808a 0x114012885710be)) (q (w 0x7c0258a13016a 0x960a180170006 0xe4c03a8049005d 0x1cc06980370216) (w 0x6840258a13004a 0x2d400b80930286 0xc01880fb003e 0x2cfc10688f68007))) (q (q (w 0xa7413f82950552 0x2be200bc265013a 0x258c055877d0272 0x1d4155835e803f) (w 0xeec02e801e804b 0x4b41c3401f92c6 0x6f403a82830372 0x8940af89d904e6)) (q (w 0x1df411c8f708053 0xcc410e831e805f 0x22e443b8de3127a 0x746a7871e8063) (w 0xad40ef8f04803b 0x1365638616808b 0x1d4a027c0991915 0x134661405d9a9e))))) (q (q (q (q (w 0xa7c6b58388809b 0x21c1c3407f816a 0x23e14f807f167e 0x28204ec29f0261) (w 0x3a941a840a1811a 0x2fe752828a815b 0x13202ec23900b9 0x67402289330a4a)) (q (w 0x229c7528bce809b 0x7b401440cd8006 0x351471b819d01ab 0x28e44538ea5011e) (w 0x196032887081af 0x2ca071c0b50691 0x1f84040828d03da 0x3963ed87e50f56))) (q (q (w 0x5440ce8ea50141 0x303c3d680730972 0x267c3fc80031002 0x8f2074c003100a) (w 0x76425c819d00c6 0x1fe460787ad00e6 0x20042ad899f0006 0x3a405a80930006)) (q (w 0x18e00188051012 0x13fc4ad811901bd 0x21ec607808481bf 0xbc01c8962810b) (w 0x147c1138ba48073 0xfc40c940e989f2 0x2d44f1823901f3 0x3b5c0ed889e81f7)))) (q (q (q (w 0x10cc07d819d009a 0x3a942918b531c26 0x148408d8c0c81f7 0x2e944d085190b6a) (w 0x12e460780fb0986 0x17207dc1651652 0x3cac0ce807516b6 0x238c45187cb02a2)) (q (w 0x2d40b4897701f6 0x1cc074899f0972 0x209202ecc0f00c6 0x5440ce89e31372) (w 0x1747ad8eff1e2e 0x3a44cf84b9181e 0x2fa02ecea500e6 0x65435540bf93c6))) (q (q (w 0x158c009803b020a 0x2f40c282230ac2 0x2784040812b04be 0x1acc3ba80bf033a) (w 0x250421d816902b6 0x231446a893d1136 0x1f0c43b88d1104e 0x1bc25c8c0f00ba)) (q (w 0x2d44cf807301d2 0x1bc15280388027 0x2d400988ed11ea 0x278c004401380c6) (w 0x3a944ac84ff01be 0x37e6db88ce8013 0xe6c206825d0cd9 0x30d428f8b651382)))))) (q (q (q (q (q (w 0x2207dc28909f2 0x2603180fb1ea2 0x3b9c081c43b042d 0x2b470b836f1c32) (w 0x2b64f189b9017e 0x27640148b090411 0x27847a6410782be 0x7b470e898d119e)) (q (w 0x2b40ce8085020e 0x2d4049815f13b2 0x37a042cc0f0d8e 0x12e2056c8b9127a) (w 0x4407d8009010a 0x260318013133e 0x4e70289cf05e1 0x31626280c50a3d))) (q (q (w 0x3caa004c10f0011 0x3ca43d683950386 0x20242ad84b90cae 0xc3fc88051002) (w 0x25bc534810100e6 0x1fd44058c531222 0xc40288010b8e 0x19fc67881e881bf)) (q (w 0xd341e4410980be 0x30402b821d0f9e 0x78c292819d011a 0x12e432b89bb06e6) (w 0x1ff408487f900e6 0x314c2ad891101be 0x200440588090b8e 0x15e00187f5100a)))) (q (q (q (w 0x21fc438855b06e5 0x2d32060c87b10ee 0x6746fa80df9a9e 0x12e4060811996ba) (w 0x46e47681651652 0x37e6fa8b5d01bd 0x88c095411d80ae 0x36c1d48ed70322)) (q (w 0x2ca42ad890106e6 0x1bf40f6825102ca 0x8206dc8ed02be 0xbc40c880b9021a) (w 0x1f1c0a689331c9a 0x94444f8aed0226 0x1f2a010c6fd03da 0x8406d88a302a2))) (q (q (w 0x2ca40b4897702be 0x3ca4010c8ed02ca 0x15dc05a811d033a 0xa94039811b0972) (w 0x2408e40b980ae 0x6240cf825881b7 0x2ec10283bd04c6 0x97c12580b30fe2)) (q (w 0x1f0c4f0843b0102 0x27640b489770d66 0x56c3ca877502be 0x3ca4462882711a2) (w 0x1f846f180db033a 0x2e446a889b11ae 0x1cc02088ed0236 0x36e0048057054a))))) (q (q (q (q (w 0x6740a88f291641 0x388c57a80df81be 0x1cc25c80db19c2 0x36e0048057054a) (w 0x1c41cd83631d41 0x393c5618d9f1a76 0x23411c8a350072 0x5e05a8017005e)) (q (w 0x12fc04d81111699 0x33c41db8be318be 0x34ac58f805f0cfe 0x15c038c0730073) (w 0xffa04dc00901b6 0x13c088800d01ea 0x16c0ff8b4d19e2 0x8e404689b91a9e))) (q (q (w 0x36c02b800d816a 0x30c136404f8012 0xe9447788991b22 0x1a94480855b0e22) (w 0x2ca40ad879502be 0x13444f405b82ca 0x3d64c181651652 0x3d402d804d1145)) (q (w 0x7b47518e8509d2 0x15c2bb80b50042 0x594594819d0182 0x1cc25c898311da) (w 0xc627480308043 0x5a43a58ea31d0a 0x56c3ca815f0d4a 0x1004395806a80b7)))) (q (q (q (w 0x8141de80150076 0x92c10f81b30446 0x2f405987f10176 0x20421d812b05b6) (w 0x235c02d87c313c2 0x234446288b91136 0x25dc35980b50042 0x57c35289d902d2)) (q (w 0x674060815b0eea 0x23b40b28b29009e 0x36c03984b91306 0x1f3a00ac09b0012) (w 0x200c3fe818d00be 0x1d2c00187f51016 0x1e540af86a502d2 0x2d404986c702b6))) (q (q (w 0x2cec0ac403b854a 0x262c03980250372 0x1b1c0af89d900be 0x2d400f819d0126) (w 0x7a2012c2a50076 0x10cc29085230986 0x2024401855b04d6 0x6aa01dc8051002)) (q (w 0x1d543a9855b0876 0x74007898f103a 0x41a007cdf51a9e 0x3c0ce80c103da) (w 0x2d7436381651652 0x353c31e82e4801f 0x67409981ab1bea 0x8a42cf82550876))))))) (q (q (q (q (q (q (w 0x233c46b8de30f86 0x3c46888d51136 0x3ca403984b90082 0x56c3ca877516ba) (w 0x24c012803b0d8e 0x672007c003016a 0x154063401d853a 0xa74088812f0302)) (q (w 0x351c73580991d0a 0x5cc247404f95ee 0x212421d83a51672 0x237c0f987c5113a) (w 0x1b1c46388dd11b2 0x10ec01140558eea 0x1f3445287111186 0x10cc5f781d68047))) (q (q (w 0x8c2cf81ab0266 0x56c3ca87750ab6 0x63409187e48047 0x21ec45e88e50e3e) (w 0x40c3e5406b81c2 0x1ac01188a31182 0x1d2c6a7804f00aa 0x1e540af86a502d2)) (q (w 0x1b1c0b28b2902b6 0x24c01d80730972 0x2272011c003016a 0x7b401481f306e6) (w 0x2ca4011819d0182 0x12e400786c702ca 0x2d4049803b00e6 0x672011c0250006)))) (q (q (q (w 0x6344db87e1064e 0x22e444d88cf11ae 0x1d2c011887711a2 0x1e540af86a502d2) (w 0x1b1c0b3876702b6 0x3c01280b50126 0x43c0048015001f 0x2451c80cc8013)) (q (w 0x284c06b8878802b 0x8c06a82bc8047 0x28e404e819d1426 0x9dc2748c288047) (w 0xcd4037859d015a 0x21dc45c889b119e 0x1d9c04e819d0046 0x284c0b481670e96))) (q (q (w 0x24c00a80e7128e 0x2451c80b5008e 0x1cc3778956802b 0x13e00480258892) (w 0x15614f8b3f0141 0x39340f48a6b0971 0xa0c034843308a6 0x1540ce89cf05e2)) (q (w 0x25dc3fc88010092 0x1560018a4f02d2 0x240018dc1009e 0x122428d404f802a) (w 0x325c052851f00c2 0x2cd41068a8104fe 0x1a41c4838708a6 0x1fc047808d0472))))) (q (q (q (q (w 0x18602480b5053e 0x1a643883f30f6d 0x36443ed834d063d 0x1a402688a5112e) (w 0x13a44928c770866 0x2ca425c8f1b0306 0x1cc4bb874b0f2a 0x1640b4815b02ca)) (q (w 0x175402280250092 0x260a026c061033a 0xc2026c04d00b2 0x164018cf1b0306) (w 0x56c3a586a50f2a 0x338446b816902be 0x1840ce804d14be 0x54004804f004a))) (q (q (w 0x12e02c804a809f 0x1ff40c681830f9d 0x1d2c352879500b2 0x3d9406c815f02b6) (w 0x1fd4400880b1006 0x1a605a80930006 0x12dc00280eb0769 0x9a2002c4ff12b6)) (q (w 0x21d443c8db70e7e 0xf5c22e81ac80d7 0xb645e283190186 0x237c3f188bb029e) (w 0xdcc2ae806b0052 0x338c0f680050972 0x13a40478065033a 0x3c6c4538183185e)))) (q (q (q (w 0x8b43a581670bb2 0x56c3ca815f0d4a 0x12c50981651652 0x16405a809300d2) (w 0x22e40c682f6800b 0x1443b88cf11ae 0x1a943ca800580b2 0x8b40af815b0e96)) (q (w 0x13c049804b1426 0x43c00a8009016a 0x5601981ba8013 0x672019c2370339) (w 0x7c40ce404f8152 0x1a6052819c80cb 0x672035c2650161 0x9fc0ce407f84f6))) (q (q (w 0x26e14d819c811f 0x672050c29f0339 0x8d40ce40a58502 0x2b613288f48153) (w 0x672058c2990339 0x2ac0ce40998132 0x2ee13a819c8157 0x67205ec2930339)) (q (w 0x2bcc0ce40c3922e 0x3561328b40818f 0x67206cccb70339 0x34fc0ce40db99f2) (w 0x3ae69d819c81c3 0x67207acd4f0339 0x9f40ce41039ac2 0x436537819c820f)))))) (q (q (q (q (q (w 0x672088c9eb0339 0x1c540ce41139aee 0x47e181819c823b 0x672090c2651bd5) (w 0x38540ce41239caa 0x4b6706819c8253 0x672097c9b50339 0x39740ce413193c6)) (q (w 0x4d6723819c8267 0x67209cc26506b5 0x23dc0ce41479cee 0x536643819c8297) (w 0x6720a9c9b90339 0xd240ce41579866 0x5866fe819c82b3 0x6720b9c61b0339))) (q (q (w 0x11c40ce417b89b2 0x60615d819c82fb 0x6720c4c3eb0339 0x81c0ce418f8efe) (w 0x64e307819c8323 0x6720ccc1990339 0x2db40ce4027804e 0x68611c819c8337)) (q (w 0x672067c0cf0339 0x99409b4095812a 0x236046819c826f 0x112071c0e30339) (w 0xbc0ce404584ca 0x68e0f0819c805f 0x67200fc01f0339 0x2fc0ce41a59bea)))) (q (q (q (w 0x5e00b819c817f 0x82006c00d0339 0x2740ce402184ca 0x186030819c813b) (w 0x1c5a069c07301a5 0x6767838b5d1bda 0x41a00fc2a5003d 0x40c043801d0132)) (q (w 0x26409a82a9167e 0x61c1244087803a 0x9402b40998316 0xc6e1899f021e) (w 0x1cc01280388317 0x50c0c582a5133e 0x12c087800e8073 0xe601c899f0286))) (q (q (w 0xc6e1804700c5 0x370402a80568317 0xe40c58dc30006 0x21da02ac10f0006) (w 0x17405f405780ba 0x126404c8bc4817f 0x1fc40c280b305ea 0x226c468893d0102)) (q (w 0x39446289e11172 0xe4607805d0616 0x24074806f01a6 0x5a43a58977017e) (w 0x15e02b815f13b2 0x3a402b805d1281 0x98c0c3825880af 0x158c12580b3033e))))) (q (q (q (q (w 0xb6c21d80810ac2 0x67408c89e10f86 0x27640ad87950eea 0x235c462882702be) (w 0x226c3f08de311a2 0x46c02088d511ae 0x2403980390172 0x32020c05500ae)) (q (w 0x17600480d30182 0x1aa40828309027d 0x70436486cb032a 0x158c1d381b10e56) (w 0x2043f88223043e 0x27843e1812b05b6 0x22e444d88d100b6 0x209c46288d511ae))) (q (q (w 0xc05a800d0042 0x56c3ba800901a6 0x57c352816912ee 0x594594804100ba) (w 0x3601c805500ae 0x2bd467080df1305 0xe402b800d1c46 0x3600480d300aa)) (q (w 0x1e543a586a50061 0x235c0ad816902be 0x11c02c804d1306 0x43c0a18055001a) (w 0x4407d8084801b 0x34c006803900c6 0x35c46740098012 0x2451c80cd0046)))) (q (q (q (w 0x2d400680930072 0x1e54002800e8013 0x1a940b4874b02b6 0x2d4006809302be) (w 0x1608781430012 0x26002800305d1 0x1b1c05682a5002d 0x14004814311da)) (q (w 0x1744050803e8013 0x14001880314a2 0x940e6400d8012 0x14001800d1b86) (w 0x9452f400d8012 0x24002804700c2 0x12c509400d801a 0x360a1800c801f))) (q (q (w 0x140068143001d 0x1ed2002c10f0012 0x3b94004c1d9181e 0x38c4cf885b01d2) (w 0x21ac43388630ab6 0x1405a80030fe6 0x1fcc1528070801b 0x3400280b50006)) (q (w 0x76479487b4801f 0x110c00187f301c6 0x156c007885b001a 0x14431886b10ce) (w 0x13c418f400f816a 0x114007885f029e 0x56c3a5879501c6 0x21b4221834d042a)))))))) (q (q (q (q (q (q (q (w 0x215c43382d5001a 0xc3f980430fae 0x3605a800510c6 0x9dc599812114b9) (w 0x28e42d782fd1876 0x11246788b8e801f 0x1402182a5007a 0x13a407b4017816a)) (q (w 0x10cc1ea85210b2e 0x216c0408e4d0522 0x5a43ca8977002e 0x21b4221834d02b6) (w 0x2a942ea8045001e 0x3402487b502b2 0x1fcc02187d710ae 0x2d400288630006))) (q (q (w 0xe2403a8102801b 0x10ec42f80b117ca 0x1ed442d80fb1952 0x25dc043801f0262) (w 0x3b1c0b4801110ce 0x2d400187f30596 0x216a007c00d000a 0x3b1c007899f0012)) (q (w 0x21ac433855b001a 0x2605a800510c6 0xd340d58c811649 0x219c2ad800910da) (w 0x218c02187d710ae 0x56c3ca886510d6 0x2d400682cb1d8e 0x94c1684009800a)))) (q (q (q (w 0xa3c558826707b2 0x38b401481e7029e 0x27400c885f0952 0x28e405380e717a2) (w 0x10c3eb886110ae 0x1e3443280030fe6 0x3b1c0af86a502d2 0xe00280b510b6)) (q (w 0x21b40c6805910bd 0x1a94004804b0006 0x5a40af87950e96 0x219476382cb02b6) (w 0x10c3eb8857001a 0x43c05a800510c6 0xf0c28640038286 0x255c2908743124a))) (q (q (w 0x171c40240058892 0x20340b440099002 0x16546ea83b6801b 0x461908002801f) (w 0xc5200bc1970005 0x1940c4814d07de 0x2c0c058807f025a 0x64401982bf1416)) (q (w 0x13c0e9401f8006 0xfa40d182c70586 0x69c0018033031e 0xd4c0014021882a) (w 0x9611880028047 0xa014c0330005 0x5dc00140318436 0xe60b580028067))))) (q (q (q (q (w 0xa01ec1750005 0xcec001403f82e2 0x11619b80028083 0xa023c16d0005) (w 0x58c001404986ae 0x13619f80028097 0xa02ac3450005 0x2a400140578456)) (q (w 0x1761aa800280b7 0xa030c3390005 0x284400140639412 0x1be5b0800280cb) (w 0xa038cb450005 0x337c00140858146 0x24e0888002810f 0xa04cc2c10005))) (q (q (w 0x4a4001409d828a 0x29e09680028147 0xa054cee10005 0x2d7c00140b98cba) (w 0x30609c8002817f 0xa066cb750005 0x11ec00140d78a2e 0x38e5e6800281bf)) (q (w 0xa073c1570005 0xafc00140e982c2 0x3ee2df800281ef 0xa081c3b10005) (w 0x2cbc001410582aa 0x46616280028223 0xa08dc3cf0005 0x60400141219416)))) (q (q (q (w 0x4b60c480028253 0xa098c18f0005 0x64c00141398322 0x5160cc8002827f) (w 0xa048c0910005 0x9c001414d9932 0x53e6a48002804f 0x3b20aac19b0005)) (q (w 0x33c00140ed8022 0x55e4f78002819f 0xa0accedb0005 0x14c0014095812a) (w 0xe033800280a7 0x52a000c0110001 0x19e04c8011818e 0x55401882430205))) (q (q (w 0x26e04d817a8133 0x2ae45828a310735 0x84410c40c7809e 0x26c0638007045e) (w 0xd42ca409b80e6 0x7440278066818f 0x19e042814d00aa 0x219c039877b0971)) (q (w 0x13c0634103900a 0x134043803102fa 0x5865638092818f 0x4c406d8015001d) (w 0xa00ac0730156 0x36e0d0812d00d2 0x58e460865111d5 0x5600a8145005d)))))) (q (q (q (q (q (w 0x2e403280f11039 0xbe023803f0282 0x5605580150375 0x2ae0a580eb0245) (w 0x2e60bf83ad0735 0x27604e82210265 0x4b401680eb00fd 0xa4001814d013a)) (q (w 0xb602d80988007 0x1bc0708cc50015 0x15404281d1029a 0xb6001852d005a) (w 0xb402b811b0155 0x16c05d812880b7 0x1bc07581b480b7 0xb402d8055029a))) (q (q (w 0x16e0a38096805b 0x3ac011c0231991 0xb5c107808e8133 0x54c55d408f94ee) (w 0x36f204ec0570236 0xb3204bc0970ada 0x3cc5d086ad0292 0x5a43518019027a)) (q (w 0x1fe45b8829081d7 0x1d450980eb1002 0x6416b808f012e 0x4c4033408f8de6) (w 0x21b441a885a80cf 0x33204bc8650fae 0x53406f806f198a 0x217c021809680df)))) (q (q (q (w 0x214070806e812f 0x2740168055029a 0x1d4079811c805b 0xd405240118022) (w 0xd609880d90b2a 0x5040798075027d 0x1f82037c02d002e 0x12427887e5042a)) (q (w 0x5a408b8ad3063e 0x2b3a042c3470052 0x14c052c1210162 0x78c03f812f04b6) (w 0x31ec74d855b0a82 0x279c59480850cfa 0x1afc36086a3144a 0x84016814100de))) (q (q (w 0x4e42928029004e 0x28fc0704053802e 0x14c0748087009a 0x2c45e740538052) (w 0x78c046812100fe 0x156c0b789110a82 0x20044028009151a 0x5c09c852500a6)) (q (w 0x2601480270042 0x24010c0a100b5 0x382c00740098052 0x1dec03a8043001f) (w 0x64098814101e6 0x86410880aa8087 0x55402780b9045e 0x14b401980731d26))))) (q (q (q (q (w 0xb4004804100ae 0x1a8c0398042809f 0x10e02080c902d2 0x156c1d082830251) (w 0x40c02188011012 0x1a8c3ba8017009e 0x504363816902b6 0x2401680410192)) (q (w 0xcc04d81548087 0x23a027c04100ae 0x13c00b83130176 0xb402b804300e6) (w 0x852021c0090a5a 0xdbc00881730d46 0x3dc4fa811f0162 0xcc05380170242))) (q (q (w 0x24021802d0282 0x176c278824e8023 0x9ac1d0880b0f9e 0x1ff42ad80170092) (w 0x40c07988011006 0x1d435187750f2a 0xd41a3816902b6 0x1b1c00880c7056e)) (q (w 0x24098802d0282 0x10c0108043004e 0x3cc3bd807a8013 0x7e00b801e8023) (w 0xaa405880af0219 0x23409080a31606 0x58400b8029027e 0x39c004802d003e)))) (q (q (q (w 0xec09a8010803f 0x5a435180190122 0x18403980c91426 0x2400f81410082) (w 0xb40538011805a 0x5cc1228bce8043 0x8400e80b1017a 0x48403980190122)) (q (w 0x2400f8a130282 0x4602c8011005a 0x9143bd8c0f012d 0x640b4874b0d46) (w 0x1f3c0c1803a803b 0x1ff400b880b01e2 0x1cc00e88030ff2 0x7c5098011056e))) (q (q (w 0x2601681410012 0x28c58180b10711 0x4e4014808d0242 0x19a008c01701ce) (w 0x17c0074017813a 0x1cc03083870176 0x294094400f8202 0x40400780c70092)) (q (w 0x44098801701ee 0x1540a98830801f 0x41402e811b013a 0x55404c8386802f) (w 0xdb200ec03300c2 0x4d4237878f008a 0x30c19e401f86e2 0x13dc34e807518ee))))))) (q (q (q (q (q (q (w 0x1e34085801b0726 0xdc06981690076 0x2540a0800f1426 0x7409080330122) (w 0x240398011003e 0xe1a00fc0170072 0x7c064804501c2 0x44019801d0242)) (q (w 0x184276401d802e 0x564070804c803f 0x41a010c04b0092 0x840a980cd017a) (w 0x49403a801f0242 0x5a401d86a30216 0x254048801d056e 0x2401b80d300e6))) (q (q (w 0x504008800f1426 0x1c7a004c10f002e 0x187c40e8717047a 0x2b7c03a80690226) (w 0xf407181a50372 0xc15280730032 0xe02c8009007a 0x3e00180150011)) (q (w 0x74c03481450375 0x68406d8093008e 0x4600780030012 0xc4031815500a9) (w 0x2406781b900d2 0x36dc6408216802b 0x1943aa881d0e2e 0x504039801901ea)))) (q (q (q (w 0x1d2c0048047007e 0x3c0088a1302d2 0x4400182b7002a 0x2632001c143016a) (w 0x3447028b6f08ca 0x5bc4d889cf0256 0x1b43e64009815a 0x3e436880b11ae)) (q (w 0x4612686d501d9 0x562ea81ed0379 0x8c66380a91dcd 0xac03540178f7e) (w 0x1c5a00ec1b9036e 0x20744e881f904d2 0x1d54017898e803f 0x235a010c047007e))) (q (q (w 0x74c661402782f2 0xa601f803d039e 0x228a015c1571699 0xb646a88e302a2) (w 0x37b40108b510181 0x2cb43e140218006 0xbe3e3898d0f76 0x2012019c1510fb5)) (q (w 0x1eb43fc880102a2 0x2a401180cc806b 0x156c14b4039998e 0xc63d8a7502c6) (w 0x156c0fb403b816a 0x3b7463d8a75051a 0x53a01fc0b50006 0x45403181cf0062))))) (q (q (q (q (w 0xea01ec03d036e 0xc76e8e9b0102 0x121c1468a3a8077 0x3c5476880271cfa) (w 0x2392013c0b50006 0x3e05a8003001e 0xabc02e80250099 0xc1c09389cb15ba)) (q (w 0xf3408c80dd067a 0x1a7463b8ba50c46 0x270c00d84f709ea 0x4440118ba10d82) (w 0x2d400c8059021e 0x1cc04882a5139e 0xbb200dc0031e52 0x21ac431843b051a))) (q (q (w 0xc42d87b510ce 0x1cc00c8059021e 0xd2012c0b51e52 0xa944e780250036) (w 0x1640018143004e 0x3ca403980190122 0x1f0a00dc67d016a 0x2b6c47e40278196)) (q (w 0x1eec2ad83a503ba 0x1cc00c810f0f96 0xc0f680b51e52 0xd40df8032806b) (w 0x1cc00c8003139e 0x16404580b5006e 0x3ca400d8143004e 0xb743fc40338222)))) (q (q (q (w 0xdc04581430066 0x44402c80030036 0x2d479480730032 0x327c012401b854a) (w 0x308a012c2a5016a 0x9400d80590026 0xc79482a5139e 0x2e9470984ac8067)) (q (w 0x253408284f700ba 0x42c5d083930282 0x5a435180250066 0xa944e7801b01de) (w 0x44479480730032 0x6e01180b50006 0x9600d8e850071 0x1ab4085865113e1))) (q (q (w 0xa3401f8a5b0876 0x640878e9b02c6 0x2d40a18a750cfa 0x2445468edd00fa) (w 0xc00d802500e6 0x229c03880cc8067 0xd600d80230306 0xe7410581a918ed)) (q (w 0xfc47e81510866 0x58c14680370ab6 0x29d403e8e9b0066 0x50c5468edd18f6) (w 0x24400d8003056e 0x2d401280730032 0x2632019c035021e 0x22408580010286)))))) (q (q (q (q (q (w 0x64075807d1702 0xc00d813702be 0x2d401280730066 0x4240094001806a) (w 0xc3f981431002 0x1cc048801b016a 0x4e0198035004a 0x8740a080df01c9)) (q (w 0x75400483930292 0x4dc0af89d9139e 0xd401980030036 0x4c00080370216) (w 0x2d401280730032 0x167c00840098286 0xc6c12787490106 0xd1c10080b3002a))) (q (q (w 0xe241c280d50506 0x4ec18382cf0392 0x13a401381ed1c4a 0x3c004867f00be) (w 0x401b810b0286 0x276437e89e70026 0xcc09b815f02ce 0x1cc0488019006a)) (q (w 0x605a8003004a 0x27c63b8ba50ffd 0x13dc34e80fd00ba 0x8c07d80d7007a) (w 0x260008063017e 0x2a400b86511075 0x8c05b8c0f198e 0x10ec01d400f8012)))) (q (q (q (w 0x6400080c50286 0x2474d8edd016a 0x4600780730122 0x441058b1f0055) (w 0x2415b800100c6 0x3e2008c0730122 0x1c400289250016 0x2440088f1b114e)) (q (w 0x50c0078073018a 0x405f8023056e 0x330c01040058012 0x2a40058abb1606) (w 0x8c607898b198e 0x140048001017e 0x6401787ca801f 0xc07781651652))) (q (q (w 0x31405a8073000a 0x460a18001001e 0x18040ae82f30019 0x92c20e839f033e) (w 0x7940f5843b0fe2 0xbc405988d71136 0x29a40b48977051a 0x3ce425482df02de)) (q (w 0x23fc05f809119e2 0xb400481d502ca 0x7140a180190022 0x1cc002815f13b2) (w 0x400780c5016a 0xa9a006c00301de 0xcb425080510aba 0x2bb444f892b06e6))))) (q (q (q (w 0x25dc0e2800d11a2 0xb7c59481690f1a 0xfdc0b288ff0952 0x2446788f39174a) (w 0x276400481d5017e 0xb400280ef02be 0x2d403980190022 0x400780c50286)) (q (w 0x3fc1d1400d8006 0x1dc0dd889b1036 0x6403a808100f2 0x12a416f81690f1a) (w 0x2e941fb816511fe 0x2fc0488cf11e72 0x2764004814303aa 0x1cc00280ef02be))) (q (q (w 0x400780c5016a 0x218a004c0110006 0x3442d88671e56 0x640a180110012) (w 0xc077816912ee 0x2605a8073000a 0x7400f80290ea9 0x50c038800b000e)) (q (w 0x8c0018009114e 0x64002800100c6 0xe05a800f00e6 0x13402a878f05a5) (w 0x55c01881cf03a6 0x314001867f163e 0x8063001e 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574514 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3975,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z970,(R u34 Z1924 34),(R u123 Z2954 123)⟩,⟨⟨Z310,Z4064,Z310,Z310⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2148 98),(R u63 Z3240 63)⟩,⟨Z524,Z1370,Z2363,Z3589⟩,⟨Z669,(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2721,Z3848⟩⟩,⟨⟨⟨Z113,Z3996,Z113,Z113⟩,Z1032,Z1984,(R Z3016 u114 114)⟩,⟨⟨Z341,(R Z4111 u57 57),Z341,Z341⟩,Z1218,(R Z2195 u59 59),Z3335⟩,⟨Z555,Z1447,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3670⟩,⟨Z724,Z1752,Z2756,Z3882⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4020,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1072,Z2040,(R Z3092 u59 59)⟩,⟨⟨Z386,Z4131,Z386,Z386⟩,Z1271,(R u112 Z2266 112),Z3463⟩,⟨Z618,(R (R Z1496 u95 95) u125 125),(R Z2616 u59 59),Z3724⟩,⟨(R (R (R Z800 u12 12) u32 32) u48 48),(R u98 Z1826 98),(R Z2804 u114 114),Z3910⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4042,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1119 82),(R Z2088 u57 57),Z3199⟩,⟨⟨(R u65 Z440 65),(R Z4162 u57 57),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1323 82),(R Z2324 u111 111),Z3536⟩,⟨Z648,Z1536,Z2664,Z3789⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1881,Z2883,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3979,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z985 18),(R u98 Z1938 98),Z2977⟩,⟨⟨Z317,Z4091,Z317,Z317⟩,Z1188,(R u98 Z2158 98),(R u63 (R Z3247 u59 59) 63)⟩,⟨Z530,Z1398,(R u112 Z2370 112),Z3595⟩,⟨Z680,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2732,Z3860⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4006,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1048,(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z345,Z4116,Z345,Z345⟩,(R u96 Z1226 96),Z2223,Z3349⟩,⟨(R u76 Z593 76),Z1466,(R Z2513 u57 57),Z3684⟩,⟨Z742,Z1766,Z2768,Z3886⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4026,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1081 18),(R u112 Z2045 112),(R u123 Z3105 123)⟩,⟨⟨(R Z401 u80 80),Z4145,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1283,Z2281,Z3469⟩,⟨Z622,Z1507,(R u123 Z2628 123),Z3738⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1836 98),(R u63 Z2814 63),(R Z3915 u57 57)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4047 u57 57),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1135,Z2100,Z3222⟩,⟨⟨(R u65 Z449 65),(R Z4166 u57 57),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1331 82),Z2329,Z3542⟩,⟨Z653,(R u96 Z1541 96),Z2680,Z3806⟩,⟨Z926,Z1892,(R (R Z2906 u119 119) u128 128),Z3959⟩⟩⟩,⟨⟨⟨⟨Z88,Z3983,Z88,Z88⟩,(R u82 Z1007 82),(R u98 Z1948 98),Z2997⟩,⟨⟨Z328,Z4099,Z328,Z328⟩,Z1201,Z2170,Z3317⟩,⟨(R u76 Z539 76),(R u96 Z1425 96),(R u63 Z2396 63),Z3632⟩,⟨Z703,(R u34 (R u1 Z1669 1) 34),(R (R Z2747 u119 119) u125 125),Z3864⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4010,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1058,(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z349,(R Z4121 u57 57),Z349,Z349⟩,Z1236,Z2252,Z3375⟩,⟨(R u76 Z601 76),Z1471,(R (R Z2539 u97 97) u114 114),Z3691⟩,⟨Z750,Z1791,Z2782,Z3899⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4031 u57 57),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1089 18),(R u112 Z2052 112),(R u63 Z3127 63)⟩,⟨⟨Z406,Z4154,Z406,Z406⟩,(R u18 Z1293 18),Z2299,Z3488⟩,⟨Z630,Z1520,(R u123 Z2635 123),Z3756⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1840 98),(R u63 Z2821 63),Z3941⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4053,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1154,(R Z2114 u97 97),(R (R Z3226 u125 125) u128 128)⟩,⟨(R (R Z483 u2 2) u12 12),Z1347,Z2339,Z3560⟩,⟨Z658,Z1551,(R Z2696 u114 114),Z3817⟩,⟨Z949,(R Z1900 u97 97),(R Z2911 u128 128),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3991,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1011 82),Z1971,Z3004⟩,⟨⟨Z334,Z4106,Z334,Z334⟩,(R u96 Z1213 96),Z2185,Z3327⟩,⟨(R u76 Z545 76),(R u96 Z1433 96),(R u63 Z2402 63),Z3641⟩,⟨(R Z718 u80 80),(R u98 Z1739 98),(R Z2751 u125 125),Z3875⟩⟩,⟨⟨⟨Z141,Z4015,Z141,Z141⟩,Z1065,Z2018,(R u123 Z3068 123)⟩,⟨⟨Z372,Z4127,Z372,Z372⟩,Z1262,Z2257,Z3427⟩,⟨(R (R u76 Z613 76) u80 80),Z1481,(R u34 (R u18 Z2561 18) 34),Z3718⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1799,Z2793,Z3904⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4036,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1109 82),Z2060,(R u63 Z3140 63)⟩,⟨⟨(R u1 Z424 1),Z4158,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1308 18),Z2309,Z3517⟩,⟨Z638,(R u96 Z1530 96),Z2647,Z3774⟩,⟨(R u82 Z903 82),Z1866,Z2859,Z3945⟩⟩,⟨⟨⟨Z306,Z4060,Z306,Z306⟩,(R Z1176 u95 95),(R u34 Z2125 34),(R u63 Z3235 63)⟩,⟨(R u76 Z497 76),(R Z1363 u59 59),(R u112 Z2358 112),Z3577⟩,⟨Z664,(R u63 Z1571 63),Z2704,Z3828⟩,⟨Z964,(R u34 Z1910 34),Z2946,Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3976,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z972 18),(R u98 Z1932 98),Z2958⟩,⟨⟨Z314,Z4079,Z314,Z314⟩,Z1182,(R u98 Z2151 98),(R u63 Z3244 63)⟩,⟨Z525,(R u123 Z1387 123),(R u112 Z2367 112),Z3591⟩,⟨Z670,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2722,Z3849⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3997,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1037,Z1988,(R Z3017 u114 114)⟩,⟨⟨Z342,Z4112,Z342,Z342⟩,(R u96 Z1222 96),(R Z2196 u59 59),Z3337⟩,⟨Z556,Z1452,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3680⟩,⟨Z726,Z1754,Z2761,Z3883⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4022,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1074,Z2041,(R Z3093 u59 59)⟩,⟨⟨Z392,Z4132,Z392,Z392⟩,Z1274,(R u112 (R u76 Z2267 76) 112),Z3464⟩,⟨Z619,(R (R Z1497 u95 95) u125 125),(R Z2619 u59 59),Z3733⟩,⟨(R (R (R Z802 u12 12) u32 32) u48 48),(R u98 Z1827 98),(R Z2805 u114 114),Z3912⟩⟩,⟨⟨⟨Z244,Z4044,Z244,Z244⟩,(R u82 Z1120 82),(R Z2089 u57 57),Z3200⟩,⟨⟨(R u65 Z443 65),Z4163,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1325 82),(R (R Z2325 u111 111) u125 125),Z3538⟩,⟨Z650,(R u96 Z1538 96),Z2665,Z3791⟩,⟨Z917,Z1882,Z2884,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3980,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z997 82),(R u98 Z1942 98),Z2978⟩,⟨⟨Z318,Z4093,Z318,Z318⟩,Z1189,(R u98 Z2160 98),(R u63 Z3265 63)⟩,⟨Z531,Z1403,(R u112 Z2371 112),Z3596⟩,⟨Z687,(R u34 (R u1 Z1663 1) 34),Z2733,Z3861⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4007,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1051,(R Z2006 u111 111),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z346,Z4118,Z346,Z346⟩,(R u96 Z1228 96),Z2226,Z3351⟩,⟨(R u76 Z594 76),Z1467,Z2525,Z3686⟩,⟨Z747,Z1778,Z2776,Z3896⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4028,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1082 18),(R u112 Z2046 112),(R u123 Z3107 123)⟩,⟨⟨(R Z403 u80 80),(R Z4147 u57 57),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1285,Z2294,Z3471⟩,⟨Z625,Z1509,(R u123 Z2629 123),Z3739⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),(R u63 Z2815 63),Z3916⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4048,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1141,Z2109,Z3223⟩,⟨⟨(R u65 Z450 65),Z4167,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1332 82),Z2335,Z3543⟩,⟨Z654,(R u96 Z1542 96),Z2690,Z3808⟩,⟨Z934,Z1893,(R (R Z2907 u119 119) u128 128),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3984,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z1008 82),(R u98 Z1949 98),Z2998⟩,⟨⟨Z329,Z4101,Z329,Z329⟩,(R u96 Z1210 96),Z2172,Z3318⟩,⟨(R u76 Z541 76),(R u96 (R u76 Z1426 76) 96),(R u63 Z2398 63),Z3635⟩,⟨Z704,(R u34 (R Z1729 u2 2) 34),(R (R Z2748 u119 119) u125 125),Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4011 u57 57),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1059,Z2011,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z350,Z4122,Z350,Z350⟩,Z1247,(R u76 Z2253 76),Z3397⟩,⟨(R u76 Z607 76),Z1473,(R u34 (R u18 Z2551 18) 34),Z3697⟩,⟨Z761,(R Z1794 u97 97),Z2783,Z3900⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4032,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1094 18),(R u112 Z2054 112),(R u63 Z3128 63)⟩,⟨⟨(R u1 Z417 1),(R Z4155 u57 57),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1297 18),Z2300,Z3491⟩,⟨Z632,(R u96 Z1527 96),Z2636,Z3763⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1841 98),(R u63 Z2823 63),Z3942⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4054,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1155,(R Z2115 u97 97),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u76 Z486 76),Z1349,(R Z2351 u48 48),Z3572⟩,⟨Z659,(R u63 Z1566 63),(R Z2697 u114 114),Z3823⟩,⟨Z950,(R Z1901 u97 97),(R u123 Z2940 123),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3993,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1012 82),Z1979,Z3010⟩,⟨⟨Z335,Z4108,Z335,Z335⟩,Z1215,Z2188,Z3328⟩,⟨(R u76 Z546 76),(R u96 (R u76 Z1437 76) 96),(R u112 Z2472 112),Z3652⟩,⟨(R Z719 u80 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2752 u119 119) u125 125),Z3879⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z4016,(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,Z1069,Z2021,Z3071⟩,⟨⟨Z377,Z4128,Z377,Z377⟩,Z1264,(R u76 Z2258 76),Z3452⟩,⟨(R (R u76 Z614 76) u80 80),Z1490,Z2594,Z3719⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u34 Z1800 34),Z2794,Z3906⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4038,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1113 82),Z2064,Z3177⟩,⟨⟨(R u1 Z426 1),(R Z4159 u57 57),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1316 82),Z2311,Z3521⟩,⟨Z645,Z1532,Z2652,Z3784⟩,⟨(R u82 Z906 82),Z1867,Z2875,Z3949⟩⟩,⟨⟨⟨Z307,Z4061,Z307,Z307⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2131 34),(R u63 Z3236 63)⟩,⟨(R u76 Z498 76),(R Z1364 u59 59),(R u112 Z2359 112),Z3578⟩,⟨Z666,(R u63 Z1572 63),Z2710,Z3829⟩,⟨Z965,(R u34 Z1911 34),Z2947,Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3977,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z974 18),(R u98 Z1936 98),(R Z2963 u125 125)⟩,⟨⟨Z315,Z4081,Z315,Z315⟩,Z1185,(R u98 Z2154 98),(R u63 Z3245 63)⟩,⟨Z528,(R Z1388 u95 95),(R u112 Z2368 112),Z3593⟩,⟨Z671,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2724,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3998,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1038,Z1991,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z343,Z4113,Z343,Z343⟩,(R u96 Z1223 96),(R u123 Z2199 123),Z3339⟩,⟨Z557,Z1464,Z2488,Z3682⟩,⟨Z735,Z1763,Z2762,Z3884⟩⟩,⟨⟨⟨Z194,Z4023,Z194,Z194⟩,Z1076,(R u112 Z2042 112),(R Z3094 u59 59)⟩,⟨⟨Z398,Z4141,Z398,Z398⟩,Z1280,(R u112 (R u76 Z2268 76) 112),Z3465⟩,⟨Z620,(R (R Z1499 u95 95) u125 125),(R Z2620 u59 59),Z3735⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),(R u63 Z2808 63),Z3913⟩⟩,⟨⟨⟨Z249,Z4045,Z249,Z249⟩,Z1129,Z2091,Z3201⟩,⟨⟨(R u65 Z446 65),Z4164,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1328 82),(R (R Z2326 u111 111) u125 125),Z3539⟩,⟨Z651,(R u96 Z1539 96),Z2678,Z3792⟩,⟨Z922,Z1886,Z2901,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3981,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z998 82),(R u98 Z1943 98),(R Z2990 u57 57)⟩,⟨⟨Z319,Z4095,Z319,Z319⟩,Z1192,(R u98 Z2161 98),(R u63 Z3266 63)⟩,⟨Z532,(R (R Z1420 u12 12) u32 32),Z2380,Z3613⟩,⟨Z694,(R u34 (R u1 Z1666 1) 34),Z2736,Z3862⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4008,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1052,(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z347,Z4119,Z347,Z347⟩,Z1231,Z2231,Z3353⟩,⟨(R u76 Z595 76),Z1469,(R (R Z2537 u97 97) u114 114),Z3688⟩,⟨Z748,Z1779,Z2778,Z3897⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4029,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1083 18),Z2047,(R Z3123 u128 128)⟩,⟨⟨(R Z404 u80 80),Z4149,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1288,Z2295,Z3473⟩,⟨Z627,Z1510,Z2630,Z3741⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1838 98),(R u63 Z2817 63),Z3917⟩⟩,⟨⟨⟨Z289,Z4049,Z289,Z289⟩,Z1151,(R Z2111 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z452 65),Z1337,Z2337,Z3553⟩,⟨Z656,Z1545,Z2692,Z3810⟩,⟨Z935,Z1894,(R (R Z2909 u119 119) u128 128),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3985,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1009 82),Z1958,Z3001⟩,⟨⟨Z331,Z4103,Z331,Z331⟩,Z1211,Z2175,Z3323⟩,⟨(R u76 Z543 76),(R u96 Z1427 96),(R u63 Z2399 63),Z3637⟩,⟨Z715,(R u98 Z1735 98),(R Z2749 u119 119),Z3873⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4012 u57 57),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1063,Z2014,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z351,Z4123,Z351,Z351⟩,(R Z1259 u57 57),(R u112 Z2254 112),Z3415⟩,⟨(R u76 Z611 76),Z1478,(R u34 (R u18 Z2557 18) 34),Z3706⟩,⟨(R (R Z771 u80 80) u95 95),(R Z1795 u97 97),Z2787,Z3901⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4033,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1103 82),(R u112 Z2055 112),(R u63 Z3138 63)⟩,⟨⟨(R u1 Z420 1),Z4156,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1299 18),Z2302,Z3495⟩,⟨Z633,(R u96 Z1528 96),(R u123 Z2640 123),Z3765⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,(R u63 Z2824 63),Z3943⟩⟩,⟨⟨⟨Z300,Z4055,Z300,Z300⟩,Z1158,Z2117,(R u63 Z3232 63)⟩,⟨(R u76 Z488 76),Z1355,(R u112 Z2356 112),Z3574⟩,⟨Z660,(R u63 Z1568 63),(R Z2699 u114 114),Z3826⟩,⟨Z961,(R Z1903 u97 97),(R u123 Z2941 123),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3994,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1023,Z1982,(R Z3013 u114 114)⟩,⟨⟨Z336,Z4109,Z336,Z336⟩,(R u96 Z1216 96),(R Z2191 u59 59),Z3331⟩,⟨Z550,(R u96 Z1438 96),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3665⟩,⟨(R Z720 u80 80),Z1746,Z2753,Z3880⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4017,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1070,(R Z2037 u48 48),Z3085⟩,⟨⟨Z378,Z4129,Z378,Z378⟩,Z1267,(R u112 Z2261 112),Z3456⟩,⟨(R (R u76 Z616 76) u80 80),(R Z1494 u95 95),Z2598,Z3721⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1802 34),Z2799,Z3907⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4039,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1114 82),Z2065,Z3182⟩,⟨⟨(R u65 Z434 65),Z4160,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1319 82),Z2320,Z3524⟩,⟨Z646,Z1533,Z2655,Z3786⟩,⟨(R u82 Z907 82),Z1875,Z2880,Z3950⟩⟩,⟨⟨⟨Z308,(R Z4062 u57 57),Z308,Z308⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2134 34),(R u63 Z3238 63)⟩,⟨(R Z510 u66 66),(R Z1366 u59 59),Z2361,Z3579⟩,⟨Z667,(R u63 Z1573 63),Z2718,Z3830⟩,⟨Z966,(R u34 Z1912 34),(R u123 Z2952 123),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3978 u57 57),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z983 18),(R u98 Z1937 98),Z2965⟩,⟨⟨Z316,Z4083,Z316,Z316⟩,Z1186,(R u98 Z2157 98),(R u63 Z3246 63)⟩,⟨Z529,Z1394,(R u112 Z2369 112),Z3594⟩,⟨Z675,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2726,Z3858⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4005,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1046,Z1997,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z344,Z4114,Z344,Z344⟩,(R u96 Z1225 96),(R Z2218 u111 111),Z3341⟩,⟨Z564,Z1465,(R Z2512 u57 57),Z3683⟩,⟨Z739,Z1764,Z2767,Z3885⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4024,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1077 18),Z2043,(R Z3096 u59 59)⟩,⟨⟨(R Z400 u80 80),Z4143,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1282,Z2276,Z3467⟩,⟨Z621,Z1500,(R u123 Z2622 123),Z3737⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),(R u63 Z2811 63),Z3914⟩⟩,⟨⟨⟨Z262,Z4046,Z262,Z262⟩,Z1130,Z2096,Z3221⟩,⟨⟨(R u65 Z447 65),(R Z4165 u57 57),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1329 82),(R (R Z2328 u111 111) u125 125),Z3540⟩,⟨Z652,(R u96 Z1540 96),Z2679,Z3803⟩,⟨Z924,Z1887,Z2904,(R Z3958 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3982,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1000 82),(R u98 Z1944 98),Z2992⟩,⟨⟨Z320,(R Z4097 u57 57),Z320,Z320⟩,Z1198,Z2166,(R u63 Z3269 63)⟩,⟨(R Z533 u12 12),(R u96 Z1421 96),(R u63 Z2394 63),Z3620⟩,⟨Z695,(R u34 (R u1 Z1668 1) 34),Z2745,Z3863⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4009,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1053,(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z348,Z4120,Z348,Z348⟩,Z1235,(R u112 Z2250 112),Z3372⟩,⟨(R u76 Z599 76),Z1470,(R (R Z2538 u97 97) u114 114),Z3689⟩,⟨Z749,Z1790,Z2781,Z3898⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4030,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1087 18),(R u112 Z2051 112),(R u63 Z3126 63)⟩,⟨⟨(R Z405 u80 80),Z4153,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u18 Z1290 18),Z2297,Z3475⟩,⟨Z628,Z1519,(R u123 Z2634 123),Z3745⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1839 98),(R u63 Z2820 63),Z3940⟩⟩,⟨⟨⟨Z293,Z4051,Z293,Z293⟩,Z1153,(R Z2112 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨Z455,Z1341,Z2338,Z3559⟩,⟨Z657,Z1546,(R Z2695 u114 114),Z3816⟩,⟨Z937,Z1898,(R (R Z2910 u119 119) u128 128),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3986,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1010 82),Z1962,Z3003⟩,⟨⟨Z332,Z4104,Z332,Z332⟩,Z1212,Z2179,Z3325⟩,⟨(R u76 Z544 76),(R u96 (R u76 Z1432 76) 96),(R u63 Z2401 63),Z3639⟩,⟨Z716,(R u98 Z1736 98),(R (R Z2750 u119 119) u125 125),Z3874⟩⟩,⟨⟨⟨Z139,Z4014,Z139,Z139⟩,Z1064,Z2017,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z353,Z4125,Z353,Z353⟩,(R Z1260 u57 57),(R u112 (R u76 Z2256 76) 112),Z3417⟩,⟨(R (R u76 Z612 76) u80 80),Z1479,(R u34 (R u18 Z2560 18) 34),Z3716⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R Z1796 u97 97),Z2788,Z3902⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4034,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1107 82),(R u112 Z2057 112),(R u63 Z3139 63)⟩,⟨⟨(R u1 Z423 1),Z4157,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1303 18),Z2307,Z3496⟩,⟨Z634,(R u96 Z1529 96),(R Z2643 u119 119),Z3773⟩,⟨(R u82 Z902 82),Z1854,(R u63 Z2826 63),Z3944⟩⟩,⟨⟨⟨Z303,Z4059,Z303,Z303⟩,Z1161,(R u34 Z2119 34),(R u63 Z3234 63)⟩,⟨(R u76 Z489 76),Z1358,(R u112 Z2357 112),Z3575⟩,⟨Z663,(R u63 Z1569 63),Z2700,Z3827⟩,⟨Z962,Z1905,(R u123 Z2942 123),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3995,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1025,Z1983,(R Z3015 u114 114)⟩,⟨⟨Z340,Z4110,Z340,Z340⟩,(R u96 Z1217 96),(R Z2193 u59 59),Z3333⟩,⟨Z551,(R u96 (R u76 Z1439 76) 96),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3666⟩,⟨(R Z723 u80 80),Z1751,Z2755,Z3881⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4018,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1071,(R u112 Z2039 112),Z3086⟩,⟨⟨Z385,(R Z4130 u57 57),Z385,Z385⟩,Z1268,(R u112 (R u76 Z2262 76) 112),Z3462⟩,⟨(R (R u76 Z617 76) u80 80),(R (R Z1495 u95 95) u125 125),(R Z2615 u59 59),Z3722⟩,⟨Z779,Z1824,(R Z2802 u114 114),Z3908⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4040,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1115 82),Z2077,Z3198⟩,⟨⟨(R u65 Z437 65),Z4161,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1322 82),(R (R Z2323 u111 111) u125 125),Z3525⟩,⟨Z647,Z1535,Z2656,Z3787⟩,⟨(R u82 Z910 82),Z1880,Z2881,Z3951⟩⟩,⟨⟨⟨Z309,Z4063,Z309,Z309⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2145 98),(R u63 Z3239 63)⟩,⟨Z512,(R Z1367 u59 59),Z2362,Z3586⟩,⟨Z668,(R u96 Z1643 96),Z2719,Z3832⟩,⟨Z967,(R u34 Z1922 34),(R u123 Z2953 123),Z3973⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
