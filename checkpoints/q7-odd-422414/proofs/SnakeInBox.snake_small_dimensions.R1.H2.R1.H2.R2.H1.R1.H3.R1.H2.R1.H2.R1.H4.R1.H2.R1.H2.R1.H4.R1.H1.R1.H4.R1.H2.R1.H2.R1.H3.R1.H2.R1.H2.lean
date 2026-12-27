import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2400953 : Store4 := (node (node (node (node (node (lf 155655) (lf 516151) (lf 3342691) (lf 155655)) (node (lf 2080612379) (lf 16711885015) (lf 105564793733166) (lf 2080612379)) (node (lf 385067) (lf 7449927727) (lf 385067) (lf 385067)) (node (lf 7852204085) (lf 3227907) (lf 7852204085) (lf 7852204085))) (node (node (lf 43432789811215) (lf 12953518256) (lf 3539321) (lf 43432789811215)) (node (lf 86441664369572614550798358) (lf 778319) (lf 136352327729216) (lf 86441664369572614550798358)) (node (lf 1433647) (lf 8121131093) (lf 1433647) (lf 1433647)) (node (lf 93696104730989123407855638) (lf 3522847) (lf 93696104730989123407855638) (lf 93696104730989123407855638))) (node (node (lf 44531361898509) (lf 100949364644899552838074382) (lf 95667175669776) (lf 44531361898509)) (node (lf 10625473221738958618640) (lf 15571148966) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 62125695688745) (lf 113643749955258445145505848) (lf 62125695688745) (lf 62125695688745)) (node (lf 66524816023593) (lf 3359031) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 47832446984199) (lf 5839151123) (lf 136349643374616) (lf 47832446984199)) (node (lf 126455515512999) (lf 1630363545496207402) (lf 126455515512999) (lf 126455515512999)) (node (lf 132503030849681) (lf 974959) (lf 132503030849681) (lf 132503030849681)) (node (lf 1414164371881738282) (lf 3293511) (lf 1414164371881738282) (lf 1414164371881738282)))) (node (node (node (lf 4764852231) (lf 4228309023) (lf 3539307) (lf 4764852231)) (node (lf 2080595979) (lf 5570650139) (lf 105565330604086) (lf 2080595979)) (node (lf 1417261) (lf 111225898279995991999184976) (lf 1417261) (lf 1417261)) (node (lf 16443187381) (lf 3350935) (lf 16443187381) (lf 16443187381))) (node (node (lf 43433863536651) (lf 12027736546106405347334) (lf 3391869) (lf 43433863536651)) (node (lf 87421510402190) (lf 6375989279) (lf 1966192) (lf 87421510402190)) (node (lf 91277957943849737030778894) (lf 16645005492) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101167352135846) (lf 3309861) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 114910844559503) (lf 13960339598) (lf 117657408552976) (lf 114910844559503)) (node (lf 1482921) (lf 66528037642313) (lf 1482921) (lf 1482921)) (node (lf 62126769446957) (lf 136905574121656) (lf 62126769446957) (lf 62126769446957)) (node (lf 106115288719529) (lf 3391803) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 118209782161559) (lf 1761367) (lf 113260167282716) (lf 118209782161559)) (node (lf 3825606697) (lf 925805) (lf 3825606697) (lf 3825606697)) (node (lf 132504104607913) (lf 909375) (lf 132504104607913) (lf 132504104607913)) (node (lf 1548349) (lf 3244369) (lf 1548349) (lf 1548349)))) (node (node (node (lf 11275534473) (lf 96718788228421268288241696) (lf 3457393) (lf 11275534473)) (node (lf 1286173) (lf 1558297153620230170) (lf 126456051843126) (lf 1286173)) (node (lf 90673421238059478307651596) (lf 132506789224625) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 31339772796967) (lf 3547567) (lf 31339772796967) (lf 31339772796967))) (node (node (lf 43433863667727) (lf 5436448843) (lf 3408255) (lf 43433863667727)) (node (lf 18144022470681) (lf 1769680) (lf 131955220676686) (lf 18144022470681)) (node (lf 96768768688294) (lf 7986798679) (lf 96768768688294) (lf 96768768688294)) (node (lf 1515577) (lf 3326247) (lf 1515577) (lf 1515577))) (node (node (lf 3422773267) (lf 62127843434513) (lf 86871619387416) (lf 3422773267)) (node (lf 30239724216359) (lf 136904835915945) (lf 30239724216359) (lf 30239724216359)) (node (lf 106114751783085) (lf 7852630077) (lf 106114751783085) (lf 106114751783085)) (node (lf 106115288703129) (lf 3350935) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 1253401) (lf 103367511432038389123694614) (lf 100066161770526) (lf 1253401)) (node (lf 15637749927) (lf 925807) (lf 15637749927) (lf 15637749927)) (node (lf 3691421747) (lf 1056881) (lf 3691421747) (lf 3691421747)) (node (lf 499741) (lf 3490135) (lf 499741) (lf 499741)))) (node (node (node (lf 5033385995) (lf 106115490054320) (lf 3252619) (lf 5033385995)) (node (lf 18144022454295) (lf 761885) (lf 113262583201856) (lf 18144022454295)) (node (lf 12685025453) (lf 132506722107568) (lf 12685025453) (lf 12685025453)) (node (lf 65424767508503) (lf 3359007) (lf 65424767508503) (lf 65424767508503))) (node (node (lf 113811198713999) (lf 1695823) (lf 3539327) (lf 113811198713999)) (node (lf 35736342749209) (lf 57731273252903) (lf 136353804124246) (lf 35736342749209)) (node (lf 1450033) (lf 66528306077753) (lf 1450033) (lf 1450033)) (node (lf 66524816023607) (lf 3457327) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 30238650343447) (lf 132505178595473) (lf 113259898847256) (lf 30238650343447)) (node (lf 100617059377319) (lf 136355080093864) (lf 100617059377319) (lf 100617059377319)) (node (lf 97318524493969) (lf 1711438234393477180) (lf 97318524493969) (lf 97318524493969)) (node (lf 136902151184553) (lf 3178821) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 972878684850667656) (lf 1777753) (lf 117658348077086) (lf 972878684850667656)) (node (lf 1400875) (lf 909415) (lf 1400875) (lf 1400875)) (node (lf 12215287987) (lf 8657969217) (lf 12215287987) (lf 12215287987)) (node (lf 532543) (lf 3318163) (lf 532543) (lf 532543))))) (node (node (node (node (lf 141838208024582) (lf 516143) (lf 3457383) (lf 141838208024582)) (node (lf 237595) (lf 14564384921) (lf 1425454) (lf 237595)) (node (lf 352267) (lf 7449731119) (lf 352267) (lf 352267)) (node (lf 12416622771) (lf 3260675) (lf 12416622771) (lf 12416622771))) (node (node (lf 43433863553039) (lf 178126521466952) (lf 3187075) (lf 43433863553039)) (node (lf 86441664369572614550798350) (lf 778271) (lf 1687630) (lf 86441664369572614550798350)) (node (lf 91277957943850287122169894) (lf 8121131061) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 93696104730989123407757334) (lf 3293473) (lf 93696104730989123407757334) (lf 93696104730989123407757334))) (node (node (lf 44532435656719) (lf 1704143) (lf 105562780467216) (lf 44532435656719)) (node (lf 434217) (lf 1892518) (lf 434217) (lf 434217)) (node (lf 35737416622097) (lf 136905641238745) (lf 35737416622097) (lf 35737416622097)) (node (lf 66524816023577) (lf 3424567) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 84023517546404981246148614) (lf 1522263958689046546) (lf 86871887822876) (lf 84023517546404981246148614)) (node (lf 126456052383911) (lf 1630363545496010794) (lf 126456052383911) (lf 126456052383911)) (node (lf 106114751766673) (lf 974943) (lf 106114751766673) (lf 106114751766673)) (node (lf 1414164371881738266) (lf 3359055) (lf 1414164371881738266) (lf 1414164371881738266)))) (node (node (node (lf 92919001391241) (lf 35738222010401) (lf 3285391) (lf 92919001391241)) (node (lf 2080595979) (lf 1558297154291384394) (lf 1490998) (lf 2080595979)) (node (lf 7315234859) (lf 111225898279995991999184944) (lf 7315234859) (lf 7315234859)) (node (lf 12685058197) (lf 3449251) (lf 12685058197) (lf 12685058197))) (node (node (lf 25840603750407) (lf 7047028807) (lf 3416479) (lf 25840603750407)) (node (lf 10671571094) (lf 14832836817) (lf 2031736) (lf 10671571094)) (node (lf 97318524510351) (lf 8121147495) (lf 97318524510351) (lf 97318524510351)) (node (lf 101167352135830) (lf 3326245) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 936845489248239752) (lf 1695886) (lf 131951059927056) (lf 936845489248239752)) (node (lf 1482925) (lf 66528037642281) (lf 1482925) (lf 1482925)) (node (lf 35737416572945) (lf 136905573990584) (lf 35737416572945) (lf 35737416572945)) (node (lf 106115288719513) (lf 3473723) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 118209782210711) (lf 48934106587207) (lf 117658213859356) (lf 118209782210711)) (node (lf 11879653543) (lf 7584194637) (lf 11879653543) (lf 11879653543)) (node (lf 132504104607889) (lf 778303) (lf 132504104607889) (lf 132504104607889)) (node (lf 532541) (lf 3277139) (lf 532541) (lf 532541)))) (node (node (node (lf 1812062219) (lf 96718788228421268288176160) (lf 3482023) (lf 1812062219)) (node (lf 121508719730843) (lf 1810525) (lf 131953610063926) (lf 121508719730843)) (node (lf 11879686315) (lf 132506990739664) (lf 11879686315) (lf 11879686315)) (node (lf 31339772796951) (lf 3383707) (lf 31339772796951) (lf 31339772796951))) (node (node (lf 81605370723237347941498886) (lf 6241755211) (lf 3441023) (lf 81605370723237347941498886)) (node (lf 18144022470673) (lf 23757373539) (lf 136353267253326) (lf 18144022470673)) (node (lf 96768768688270) (lf 7986798647) (lf 96768768688270) (lf 96768768688270)) (node (lf 35737953558581) (lf 3457325) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 99516339658901) (lf 12396576851988690042896) (lf 100065759117336) (lf 99516339658901)) (node (lf 30239724199943) (lf 136905372803241) (lf 30239724199943) (lf 30239724199943)) (node (lf 97318524526737) (lf 1711438234930479196) (lf 97318524526737) (lf 97318524526737)) (node (lf 136902151184565) (lf 3375425) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 31338296188951) (lf 1769687) (lf 105563719991326) (lf 31338296188951)) (node (lf 12416589993) (lf 7584211047) (lf 12416589993) (lf 12416589993)) (node (lf 3691405331) (lf 1056833) (lf 3691405331) (lf 3691405331)) (node (lf 106115557138589) (lf 3359067) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 1171471) (lf 106115490054320) (lf 3375481) (lf 1171471)) (node (lf 18144022454287) (lf 6241755165) (lf 117660629778496) (lf 18144022454287)) (node (lf 15906250925) (lf 2007219) (lf 15906250925) (lf 15906250925)) (node (lf 65424633258023) (lf 3408159) (lf 65424633258023) (lf 65424633258023))) (node (node (lf 113811198828687) (lf 100949364644900102929465414) (lf 83572547584016) (lf 113811198828687)) (node (lf 35736342749201) (lf 108203214782563847118569510) (lf 131956831289446) (lf 35736342749201)) (node (lf 35737416622125) (lf 113643749955258445950943320) (lf 35737416622125) (lf 35737416622125)) (node (lf 66524279136297) (lf 3522863) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 47830836387863) (lf 16174948497) (lf 117657945423896) (lf 47830836387863)) (node (lf 127005875314855) (lf 136355549880488) (lf 127005875314855) (lf 127005875314855)) (node (lf 132503030849705) (lf 1056887) (lf 132503030849705) (lf 132503030849705)) (node (lf 9150418326558640242840) (lf 3227973) (lf 9150418326558640242840) (lf 9150418326558640242840))) (node (node (lf 972878684850651272) (lf 66526426882133) (lf 126454441230366) (lf 972878684850651272)) (node (lf 3154485291) (lf 909391) (lf 3154485291) (lf 3154485291)) (node (lf 1482805) (lf 3162371) (lf 1482805) (lf 1482805)) (node (lf 4362592311) (lf 3514795) (lf 4362592311) (lf 4362592311))))) (node (node (node (node (lf 1543626759) (lf 516127) (lf 3391851) (lf 1543626759)) (node (lf 2080595987) (lf 16711884953) (lf 126455514972206) (lf 2080595987)) (node (lf 1409195) (lf 1974385) (lf 1409195) (lf 1409195)) (node (lf 12685058227) (lf 3293443) (lf 12685058227) (lf 12685058227))) (node (node (lf 25840603750411) (lf 56630687899719) (lf 3219847) (lf 25840603750411)) (node (lf 86441664369572614550765582) (lf 6376054863) (lf 1753174) (lf 86441664369572614550765582)) (node (lf 91277957943850287122169870) (lf 1675405039931916340) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 93696104730988573316399126) (lf 3178789) (lf 93696104730988573316399126) (lf 93696104730988573316399126))) (node (node (lf 44533509398543) (lf 13960339598) (lf 1179664) (lf 44533509398543)) (node (lf 160532187676712) (lf 1908841) (lf 160532187676712) (lf 160532187676712)) (node (lf 62126769446959) (lf 136905641107641) (lf 62126769446959) (lf 62126769446959)) (node (lf 106115288719541) (lf 3522871) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 100615985504407) (lf 6241820755) (lf 105563585773596) (lf 100615985504407)) (node (lf 3288670247) (lf 1630363544824922154) (lf 3288670247) (lf 3288670247)) (node (lf 132504104607917) (lf 974911) (lf 132504104607917) (lf 132504104607917)) (node (lf 1414164371881672730) (lf 3457359) (lf 1414164371881672730) (lf 1414164371881672730)))) (node (node (node (lf 10201727113) (lf 35737953509409) (lf 3375473) (lf 10201727113)) (node (lf 253979) (lf 1558297154291384346) (lf 113261912113206) (lf 253979)) (node (lf 4094042157) (lf 111225898279995991998988336) (lf 4094042157) (lf 4094042157)) (node (lf 16443220149) (lf 3482023) (lf 16443220149) (lf 16443220149))) (node (node (lf 43432789794823) (lf 7047094345) (lf 3359103) (lf 43432789794823)) (node (lf 10671571086) (lf 1802456) (lf 117661569302606) (lf 10671571086)) (node (lf 97318524477583) (lf 8121147479) (lf 97318524477583) (lf 97318524477583)) (node (lf 101167352037526) (lf 3211559) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 3422740499) (lf 1712209) (lf 136349106503696) (lf 3422740499)) (node (lf 12081004712) (lf 136905372803303) (lf 12081004712) (lf 12081004712)) (node (lf 62126769446953) (lf 136904768684216) (lf 62126769446953) (lf 62126769446953)) (node (lf 136902151184567) (lf 3506491) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 100066162573463) (lf 47834326425623) (lf 131951865233436) (lf 100066162573463)) (node (lf 12416524455) (lf 7584194605) (lf 12416524455) (lf 12416524455)) (node (lf 8855234388183685070992) (lf 14093888997944969642046) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 499765) (lf 3359063) (lf 499765) (lf 499765)))) (node (node (node (lf 2885804043) (lf 96718788228421268019740704) (lf 3309941) (lf 2885804043)) (node (lf 121508719730837) (lf 761941) (lf 136351656640566) (lf 121508719730837)) (node (lf 12684992683) (lf 132506990739632) (lf 12684992683) (lf 12684992683)) (node (lf 65424767508531) (lf 3244303) (lf 65424767508531) (lf 65424767508531))) (node (node (lf 96217938927759) (lf 6241787981) (lf 3473791) (lf 96217938927759)) (node (lf 35736342749213) (lf 1892455) (lf 126458199326806) (lf 35736342749213)) (node (lf 96768768655502) (lf 7986667575) (lf 96768768655502) (lf 96768768655502)) (node (lf 35737953558569) (lf 3359023) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 12080873621) (lf 16174948559) (lf 105563317338136) (lf 12080873621)) (node (lf 56628540203047) (lf 136355549880550) (lf 56628540203047) (lf 56628540203047)) (node (lf 132503030849709) (lf 1711438234930479164) (lf 132503030849709) (lf 132503030849709)) (node (lf 136901614280857) (lf 3522881) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 48932092911641) (lf 14497276054) (lf 1294366) (lf 48932092911641)) (node (lf 15637815465) (lf 7584211023) (lf 15637815465) (lf 15637815465)) (node (lf 1378131176279400466) (lf 8658034801) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 106115557073053) (lf 3391835) (lf 106115557073053) (lf 106115557073053)))) (node (node (node (lf 25839664226311) (lf 12953551032) (lf 3424633) (lf 25839664226311)) (node (lf 18144022421519) (lf 1810588) (lf 126456722931776) (lf 18144022421519)) (node (lf 15906349229) (lf 1999026) (lf 15906349229) (lf 15906349229)) (node (lf 65424633258007) (lf 3473695) (lf 65424633258007) (lf 65424633258007))) (node (node (lf 95668115996815) (lf 100949364644900102929465358) (lf 85771570872336) (lf 95668115996815)) (node (lf 18143888220177) (lf 1900775) (lf 136354877866086) (lf 18143888220177)) (node (lf 62125695688749) (lf 113643749955258445950943288) (lf 62125695688749) (lf 62125695688749)) (node (lf 66524279136281) (lf 3162419) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 47832447000599) (lf 131955422773392) (lf 126454038577176) (lf 47832447000599)) (node (lf 127005875364007) (lf 7315480619) (lf 127005875364007) (lf 127005875364007)) (node (lf 106114751783057) (lf 1056863) (lf 106114751783057) (lf 106114751783057)) (node (lf 9150449853405299277976) (lf 3293509) (lf 9150449853405299277976) (lf 9150449853405299277976))) (node (node (lf 1269787) (lf 66526426882121) (lf 131951999451166) (lf 1269787)) (node (lf 368683) (lf 909359) (lf 368683) (lf 368683)) (node (lf 3825639475) (lf 3187075) (lf 3825639475) (lf 3825639475)) (node (lf 4362592303) (lf 3162467) (lf 4362592303) (lf 4362592303))))) (node (node (node (node (lf 2617368583) (lf 4228309039) (lf 3457387) (lf 2617368583)) (node (lf 2080595987) (lf 136354006220952) (lf 131953073193006) (lf 2080595987)) (node (lf 1425579) (lf 62129722695729) (lf 1425579) (lf 1425579)) (node (lf 12685090997) (lf 3326211) (lf 12685090997) (lf 12685090997))) (node (node (lf 43432789794827) (lf 56630687948871) (lf 3375485) (lf 43432789794827)) (node (lf 86441664369572064459407374) (lf 6376054815) (lf 1884262) (lf 86441664369572064459407374)) (node (lf 91277957943850287122137102) (lf 16712114357) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 101717107859607) (lf 3195173) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 44533509529617) (lf 13960339598) (lf 113259361976336) (lf 44533509529617)) (node (lf 1417385) (lf 66528037642343) (lf 1417385) (lf 1417385)) (node (lf 62125695688721) (lf 136904835801273) (lf 62125695688721) (lf 62125695688721)) (node (lf 101717107974297) (lf 3359035) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 118208171548823) (lf 7852499029) (lf 1277980) (lf 118208171548823)) (node (lf 7046766631) (lf 1941613) (lf 7046766631) (lf 7046766631)) (node (lf 106114751733905) (lf 909407) (lf 106114751733905) (lf 106114751733905)) (node (lf 1414164371210584090) (lf 3490127) (lf 1414164371210584090) (lf 1414164371210584090)))) (node (node (node (lf 11275468937) (lf 96718788228421268288241712) (lf 3441009) (lf 11275468937)) (node (lf 1278107) (lf 1558297154291318810) (lf 117659958689846) (lf 1278107)) (node (lf 7315365933) (lf 111225898279995991730552880) (lf 7315365933) (lf 7315365933)) (node (lf 1499191) (lf 3514795) (lf 1499191) (lf 1499191))) (node (node (lf 43433863536647) (lf 647243) (lf 3383707) (lf 43433863536647)) (node (lf 10671538318) (lf 1802448) (lf 126457662455886) (lf 10671538318)) (node (lf 96218744414351) (lf 8121147447) (lf 96218744414351) (lf 96218744414351)) (node (lf 100617260679318) (lf 3309863) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 5570224147) (lf 62127843434569) (lf 85772107743256) (lf 5570224147)) (node (lf 1368103) (lf 132506789404841) (lf 1368103) (lf 1368103)) (node (lf 62126769446929) (lf 7852630109) (lf 62126769446929) (lf 62126769446929)) (node (lf 136901614297241) (lf 3522875) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 117659959279767) (lf 103367511432038939215052822) (lf 136349911810076) (lf 117659959279767)) (node (lf 11342766217) (lf 1941676) (lf 11342766217) (lf 11342766217)) (node (lf 1466419) (lf 1056889) (lf 1466419) (lf 1466419)) (node (lf 499757) (lf 3424599) (lf 499757) (lf 499757)))) (node (node (node (lf 2885902347) (lf 106115557171377) (lf 3342709) (lf 2885902347)) (node (lf 1302559) (lf 761933) (lf 1572928) (lf 1302559)) (node (lf 15906218155) (lf 132506990543024) (lf 15906218155) (lf 15906218155)) (node (lf 65424767508519) (lf 3211543) (lf 65424767508519) (lf 65424767508519))) (node (node (lf 113810124972175) (lf 7315628109) (lf 3506559) (lf 113810124972175)) (node (lf 18144022437905) (lf 57731273482279) (lf 131955757547606) (lf 18144022437905)) (node (lf 96218677297294) (lf 2039929) (lf 96218677297294) (lf 96218677297294)) (node (lf 35737953558553) (lf 3408175) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 1237015) (lf 14027448465) (lf 1245208) (lf 1237015)) (node (lf 10847144912192706764806) (lf 131957033582760) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 106114751783081) (lf 1711438234930348092) (lf 106114751783081) (lf 106114751783081)) (node (lf 106115288604825) (lf 3547567) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 972878684850667668) (lf 1761430) (lf 113260301500446) (lf 972878684850667668)) (node (lf 8560118009301034123400) (lf 7584210991) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12282405043) (lf 8658034753) (lf 12282405043) (lf 12282405043)) (node (lf 103915929829532) (lf 3490139) (lf 103915929829532) (lf 103915929829532)))) (node (node (node (lf 25840603766799) (lf 12953551024) (lf 3449251) (lf 25840603766799)) (node (lf 17044242358287) (lf 778327) (lf 131954281152576) (lf 17044242358287)) (node (lf 15906218125) (lf 2007157) (lf 15906218125) (lf 15906218125)) (node (lf 93696104730989123407855654) (lf 3490079) (lf 93696104730989123407855654) (lf 93696104730989123407855654))) (node (node (lf 113261375783055) (lf 100949364644900102929432590) (lf 86871082516496) (lf 113261375783055)) (node (lf 35736342700049) (lf 15571148966) (lf 136355548954736) (lf 35736342700049)) (node (lf 35737416622121) (lf 113643749955258445950812216) (lf 35737416622121) (lf 35737416622121)) (node (lf 66524816023605) (lf 3309875) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 47832447049751) (lf 5839167571) (lf 131951596797976) (lf 47832447049751)) (node (lf 100067236446375) (lf 1630363545496207434) (lf 100067236446375) (lf 100067236446375)) (node (lf 132504104607919) (lf 1056831) (lf 132504104607919) (lf 132504104607919)) (node (lf 3422904347) (lf 3342661) (lf 3422904347) (lf 3422904347))) (node (node (lf 2080612379) (lf 66526426882073) (lf 136350046027806) (lf 2080612379)) (node (lf 3154468875) (lf 7449927759) (lf 3154468875) (lf 3154468875)) (node (lf 4094074931) (lf 3195139) (lf 4094074931) (lf 4094074931)) (node (lf 4362592287) (lf 3309923) (lf 4362592287) (lf 4362592287))))))
set_option maxRecDepth 65536 in
private def p2400953 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12060a3814f0901 0x120422081450885 0xbcc17a84ae8883 0x12ec17b84848903) (w 0xbcc1808486890b 0x10bc1cc4485890a 0xf4a257c3d30733 0xe441ea44c1885e)) (q (w 0x107420f840e87ab 0x107621783b4881f 0xcee163832b0675 0xe4e1c9842d06d9) (w 0x10b2261c42f0835 0x10bc1e344c5885e 0x100e1c68402878f 0xed2262c4c50835))) (q (q (w 0x130c1e043b58982 0x131e07882da8987 0x1326216842f0819 0x48a265c3910741) (w 0x107420644cd81aa 0x134621b836c899f 0xe841b683910871 0x134e02b81aa8743)) (q (w 0x12d6195832d0969 0x135617882f90975 0x12d425e83310971 0x135e04680a2896b) (w 0x136619683350929 0x136425c832f091d 0xcac19784908973 0x125419984bc8923)))) (q (q (q (w 0x40409244918922 0x136e12b824889b3 0x5d41d284230779 0x6e40cf43bd818a) (w 0x137e0f5820e89bb 0xd520c4c1890651 0x13861b7832303da 0x138e0a082cb0615)) (q (w 0xf4a272c18302f1 0x10641ed44e7878e 0x13a60fc821287b7 0x8821f2c41307c9) (w 0xfec1f344eb82d2 0xe2e1c583c287cf 0xf321e1c42f07e5 0x10ac1e443f3871e))) (q (q (w 0xfda277c39b09db 0xf0c21343f387e6 0x88408c81f68787 0xe241ef44f1843a) (w 0x13d61d5822309e7 0xee2219c43306d9 0x10bc1e044f7871a 0xfbe20f83ee8783)) (q (w 0x10d21f6c42f07d9 0xee61b683b90826 0x49c1ddc3910775 0x13e60a8821e883f) (w 0x10a227dc0dd035d 0xe3c1cf44298856 0xe7e0a880cc871f 0x13f614182850971))))) (q (q (q (q (w 0xe2606283890755 0x86a1cfc157073d 0x10bc1f143ab82be 0x10be21583f487c7) (w 0x15227fc165043d 0x11f202ac18b012a 0x1304216409585e2 0xaea216c36d0426)) (q (w 0xb6418a42bb858e 0x10de1fd84368983 0x10421d0c3a10149 0xbf4243438d871a) (w 0x103c1a0441185e2 0x7c408081e4881f 0x31c06581da8a03 0x140e177831483b7))) (q (q (w 0xd02282c18703ed 0x139c0f145078836 0x108c1bd44e78422 0x31400183a50a13) (w 0x143608081288a17 0x143e09283b50425 0xdee1be837b0005 0xdf60d184c30681)) (q (w 0xeda261c1130209 0x11821e4c3c90856 0x86a230c1b70372 0x31c064816903ee) (w 0xe461c883ce8a23 0xd021e7c3c7084d 0x103c1874513858e 0x14560dc8472881f)))) (q (q (q (w 0x145e24b81b90955 0x4ca203c413080d 0x4ca28cc1150232 0x404171451b81d6) (w 0x101621584048a3b 0x49228fc39103c1 0x50c22544cf899e 0x50e0908145090e)) (q (w 0xd761b1835d0a25 0x12821b1c2e906b1 0xba41864487837a 0x11960f884648a27) (w 0xc4c18b80f505b1 0x107e20f84208a43 0xd32210c27f067d 0x101c171452381ea))) (q (q (w 0xade15b830a8a4b 0x91612b80370489 0x90a293c03b0495 0x107c1ae452984aa) (w 0xd761b5836701aa 0xb0c15e80f101bd 0x6f41ae84a706cf 0xa0424584570956)) (q (w 0x9cc035806704f2 0x92c00d848304ee 0x120c29484a9028e 0x129412284450a4e) (w 0x4e4110429f853e 0x8840c3821e86bb 0xc28483d8883f 0x61410e43d98446)))))) (q (q (q (q (q (w 0x5c40b9850a8a13 0x14b615084a28a57 0x11aa27ac4f50189 0x574099452f8106) (w 0xa9c02d80a08a63 0x10ae215839a8a67 0xcfe1b684c5067d 0xa2c262c42f0861)) (q (w 0xba416f428b86da 0x814050453585e2 0x10ac1fa4537811a 0xfd6046828f0a6e) (w 0x94c11183db07d1 0x98412f83d884a7 0x8bc040828e84bf 0xc4c08d82ee8103))) (q (q (w 0x2cc22743138632 0x4402543d98876 0x12e28d81368023 0xfc21edc0eb01c1) (w 0xfa6137836d086e 0x88a215c43106d9 0x109c1aa43df87be 0xfc61fd83f08863)) (q (w 0xfa602f820907d1 0x79c21bc3910871 0xf5c1e2443b86da 0xdb40d08439078b) (w 0x113e07081a887af 0xdb228dc05f0141 0x36c15f44c98992 0x131c16142d185a2)))) (q (q (q (w 0x2340f344c7857a 0xb5e07882d683cf 0xec21eec3dd0445 0xfda111c22309e6) (w 0x10dc1b643b187f6 0x131414643f783c6 0x89c11d428d86da 0x10de01080a287f7)) (q (w 0x14da19dc3750675 0xdd427144c58546 0x137e0fc84de89c7 0x146a0fdc1fb09b9) (w 0xcd41f444dd8412 0xe161c2800287d3 0xa1c3c3870005 0xe04001437f86fe))) (q (q (w 0xe1c180028703 0x3121c1c3a50189 0xea406243a5874e 0x4461d98110818b) (w 0xdb21d3c43906d9 0x104c088436d886a 0xea621183fc8223 0xe921bfc42506fd)) (q (w 0x10641c043a5884a 0xe20580028703 0xf821d1c3f90745 0xfe41c243b387f2) (w 0xf761fc83dc870b 0x138a1c3c3d1070d 0xdcc26f43d185ee 0x7ee19781fa87c3))))) (q (q (q (q (w 0x14021fcc2a709b9 0xa8c1fa43fd8406 0xa9e15383e887eb 0xfa613e827b07b9) (w 0xfee17c822f07f5 0x46c06382d90631 0xf4a08dc52105de 0x132418642ef8726)) (q (w 0x6c03e80ac8817 0x10660fa821e8827 0x13d2177c2ef0429 0xba4205442381fa) (w 0x13441c780a08817 0x10d60f4821e884b 0xf5410844398272 0x134e0b784d289bb))) (q (q (w 0xbae17682eb09e9 0x88410e811902d9 0xc46188822085db 0xd2a264c4c90611) (w 0x8bc14544df863e 0x19c13a428b85f6 0x13ce0b5821e89c7 0x13d611a82330475)) (q (w 0x8ce11b823305bd 0x85211bc18d0651 0x7041f0421587a6 0x7ac21642df829a) (w 0x7040a6820e8a03 0xd5c191832105d6 0x15403d451b86b2 0x6c0564055843a)))) (q (q (q (w 0x14de0f582108a43 0x14e60a4814d0711 0x87229dc17d0779 0x1054192453d839a) (w 0x17c26243dd87ba 0x14fe08e821e882b 0x37a2a0c165062e 0xfcc0f240df81d6)) (q (w 0x150e0b781a887e7 0xaf22a2c39103c9 0x7641a64547859a 0x152603280ae869b) (w 0x152e191832105d5 0x12321abc4df06ad 0x70c24a44df85f6 0x15361f1823e892b))) (q (q (w 0xe0a289c2f10a25 0x37a2a7c13b027e 0x58409940df825a 0x12c07181368aa3) (w 0x4d426181368aa7 0x155608281308987 0xaba0b0c1610269 0x58c20c455784ae)) (q (w 0x15660f9821c8833 0x28a2adc08307f9 0xf3c1b1455d8546 0xdf21e7c1f107fa) (w 0xaf416182c5019e 0x31c0aa84c086fb 0x144c08084ce82ab 0x157e06e81ac899f))))))) (q (q (q (q (q (q (w 0x7822b0c3c903c9 0xeec09143c98792 0xed61da81228ac7 0x48c0f080cf0a85) (w 0x7822a1c3bb0722 0x7b6100817103da 0x10fa2b2c01b015d 0x111a2b3c0230062)) (q (w 0x159e2b38477003e 0x15a623b807f08d1 0x15ae23e807f08d9 0xe9a184c3710611) (w 0x15b60f5851f8a3e 0x15be09881150209 0x72c100c2010915 0x3b40714571892e))) (q (q (w 0x2bc01d80e08ae7 0x3cc076813081c3 0x15c60fc85708aeb 0x8042bbc06b04ed) (w 0x15ee2b981308af3 0xe261c484010565 0x111211dc22f0475 0xa74156457d806a)) (q (w 0x16060ec82208aff 0x15d22c1c2d70691 0xc2a2bac0c7020a 0x8bc1474585858e) (w 0x16260e682208b0f 0x13261b882e90991 0xefc06b80c302e9 0x1c0288385075e)))) (q (q (q (w 0x48c09281e103ca 0x83c1e9841d078e 0x792061c10105fa 0x10741e381250026) (w 0xbf410780c307a6 0x40417040138202 0x95c01c82468187 0x91e0e681a882eb)) (q (w 0x23a170c5770949 0x9e415680ad0126 0x115c13f84aa8127 0xefe08e84c0875f) (w 0x8842c5c1cd075d 0xec01a825d02be 0x24e13c82b10126 0xb84049858b0439))) (q (q (w 0x24e10284750402 0x125a2c5c1c90441 0x1292049c1f90126 0x24c241458d84ee) (w 0x57400740938406 0xab4110805502ae 0x9e42418571092e 0x156049820303f2)) (q (w 0x11d203dc00f00f5 0x96c2b34093840a 0x149c251458f84aa 0x136617e84d88b23) (w 0xd8a289c3710a25 0xa84040436386e2 0xfee15083fa8103 0x135a154c2a9086d))))) (q (q (q (q (w 0xdc41e744378546 0x135e0fe850e879f 0x15b2280c1f90a01 0xbc4264450f83f2) (w 0x133e17e84ce8993 0xdf22a1c2030a85 0x81421b437d865e 0x30e17e80c2886f)) (q (w 0x1402145c2a10515 0xdcc287450186e6 0x133e1b884ce8a1f 0xce1c083950065) (w 0x4121c0c25d055d 0xe560988117822e 0x125a2b6c1c50199 0x165620f859383f2))) (q (q (w 0xc5406e858905b1 0x80408a811d0262 0x87c2c98595019a 0x164c100858b0b26) (w 0x165e10184828b2b 0x37416b45958b2a 0x125a16bc3490352 0x166610081f90b12)) (q (w 0x160a2cdc0dd0585 0x149c24c458381ba 0x167e16d82be8b3b 0x86407b81150199) (w 0xd403282d5001a 0x6b40d4817708ea 0x106a006c131026a 0xd0412882270a9a)))) (q (q (q (w 0x15f416384a3094a 0x12a425385270af2 0xd941af84ab08ea 0x154102836b06d2) (w 0x6c400d85990b2a 0x16642ca8205001a 0x8042c982c3026a 0x3de1108592801b)) (q (w 0x97410cc2870561 0x384057803504bb 0x36406e85710af2 0x3dc0d385950b32) (w 0x360498201001a 0x120a06cc0650155 0x1642006c203001a 0x3862cb844504a2))) (q (q (w 0x7e4070815d092d 0x2ba070c597001a 0x38423a40f7806a 0x5dc0d440e1840a) (w 0x5dc19382d68407 0xd941af840e840b 0x3409c805506d2 0x734255428781c2)) (q (w 0x165a16ac2010b26 0xb5e0fc80930b3a 0xfec1f1840d0a25 0xd06070800d0272) (w 0x126a1f1c5790125 0x7e416b83e30682 0xb5c2cd849c85af 0xb5e2cb820103f2)))))) (q (q (q (q (q (w 0x80425582050199 0x55c0a882d5060a 0x816006859705ae 0xb56006839f0b2d) (w 0x4b60d6812d015d 0x24c10082d5038a 0x80216ac597001a 0x24c2cb800d025a)) (q (w 0x6bc06e849c825b 0x7741438183058e 0x4b40d8857101e6 0x3410081f905aa) (w 0x4b610283370b2e 0x165c04982270b21 0xd9420683ed04de 0x1541b5812d00ae))) (q (q (w 0x8042cb80dd094e 0x77616384a680ab 0xda41af8055061e 0x37410280e10272) (w 0x12941008597001a 0x24c100812d00d6 0xa1c0d8820280ab 0x33402a8201040a)) (q (w 0x165c2c9815702a2 0x167c10281dd001a 0xcdc2c9815700aa 0x165c0068305040a) (w 0x164c0af84a880ab 0x3602a800d0b2e 0x167a02ac0690355 0xa64237409381ba)))) (q (q (q (w 0x4b6163833c81c3 0x6a20eec2d90a05 0x8bc1fa41f981ba 0x17c02c845a8403) (w 0x20c04684628407 0x8ee17d823a840b 0x80c229805b091d 0xa1e2b183a68407)) (q (w 0xb56006837106d9 0xfda16bc05f0345 0x51410942d9801a 0x50c220849e8683) (w 0x30e17480c28287 0xbbe0dc832f05dd 0x15421afc15d043d 0xbfc11f4369806a))) (q (q (w 0xfcc147423f844e 0xf8e067859e86d7 0x28e046801f0145 0x6041928539082d) (w 0xf261e4812287db 0xe221f9c3ff0565 0x1c06b43f58646 0xd52003c123024a)) (q (w 0xc2a092c30b0672 0x2b219cc33d06a2 0xbc42054351806a 0x226044837a87ef) (w 0xc5a1ffc2850695 0x15141d3440b84b6 0xd6416e828e881f 0xb760fa80cc851f))))) (q (q (q (q (w 0x8840fa81d70199 0x74410e4441843e 0x1104247c1f308b7 0x1104247839e8883) (w 0x15d40f982dc8883 0xb5216ec21f0442 0x74c1a5448f871a 0x6540f141d3864e)) (q (w 0x66c0f0449b8422 0x10741e3800d0246 0x6540cb83c88337 0x340cd83d307c2) (w 0x27c0d2419583d6 0x214044409f8252 0x7bc06980d10706 0x10ec0f081ed013e))) (q (q (w 0xe9c1c883c50776 0x40428f4085801a 0xe12044c00d05fa 0x11e2012c02b004a) (w 0x4040f0402b8406 0x784028853a813f 0x1362068c00d03ca 0x65e1dd800d0aca)) (q (w 0x61e0c281870351 0x66e17b81450a01 0x14720d2c031086d 0x13620f0c303045e) (w 0x113a1c2c1010ac2 0xf260e682cd02be 0x107617d82f10961 0x10ee230849508a5)))) (q (q (q (w 0x113e230848708a9 0x9a4101805d08a1 0xc0c17b84b080bb 0x1156046842488a7) (w 0x6b2230c08308d1 0xe5c03140ef81de 0x13b41e9849a80c7 0x1521cbc39b0732)) (q (w 0xf7202ac1c702ee 0x51417741c7845a 0xd2a177c37705ee 0x11ea1a5c1d5064e) (w 0xa2a1bbc47f0656 0x140a135c23b04d6 0x1e2145c315023a 0x9e403b40ef81de))) (q (q (w 0x79e08081e680ef 0xd4a08ec11d0629 0x44c06643158786 0x11dc05184468227) (w 0xd4e2ad846e8147 0x5b606480cb02d9 0x12fa1ccc32d0965 0x2921e1c493065e)) (q (w 0x13aa02dc05b003e 0xe6425643dd8392 0xcb42ad846a8733 0xcb425f447786a6) (w 0xc42b44479896e 0x86a052c0a50142 0x33210dc165023a 0x125610e848783e6)))))))) (q (q (q (q (q (q (q (w 0x141a052c00d0149 0x12b6163849b8726 0x31c0b482cf0a05 0xc6e18d8348859f) (w 0xf8e08083e3050d 0x9d21fec4ed07f9 0x3d415f427580d2 0x150c1d342bf81b6)) (q (w 0xbb415f822089d7 0x1e4077800e8a0f 0x3be0f08468801f 0x4760b2811d043d) (w 0x12a4163800d0935 0x13fa28ec4a70956 0x8c25944ff83ea 0xec23a451f889a))) (q (q (w 0x50e09081428a77 0x115a033c06708ad 0x63c02e454580ca 0x78e00681e280bb) (w 0x13620f2c00d03c9 0xa9411f44d9801a 0x8ee150823a847f 0x108216bc33505ad)) (q (w 0xb4c1e44421865a 0x15361ba85848793 0x133a1c2c00d0709 0x341b544cf801a) (w 0x6561b0819486d7 0x103a177c20705dd 0xa94135440f801a 0x4e0fe801284d7)))) (q (q (q (w 0xb5a152c3790a35 0xbcc2a642098412 0xa86150858685af 0x79a04fc00d013d) (w 0xdc41fb41e7801a 0x8c196844887ef 0x162a224c3990a3e 0x16c23e416782ce)) (q (w 0x16e006845f0896 0x10f2275c10109d5 0xf64228451b816e 0xf64058851a87b3) (w 0x147e12d82188a37 0x6140c683c90691 0x2dc23e418d839a 0x16e225845f00b6))) (q (q (w 0x88a1e4c1c90439 0x144c17180070462 0xc8400682e90202 0x101c16582c70592) (w 0x126c19f838d09ee 0x9341fb400785aa 0x1e00382790562 0x12f417482b70185)) (q (w 0x10340808287000e 0x1e21584050726 0xe22111c2e905ad 0xba406183d109c2) (w 0xe4c213840d0463 0x1a15bc42b080a 0x8a2165c18f07c6 0x9bc1d982b90456))))) (q (q (q (q (w 0x8c00e80e7018a 0xa1c24d832300ae 0x9fc210819709b2 0x117c02d844b0202) (w 0xe3c16584bf096e 0xe9c20d83ef09ee 0xe4c219836d09a2 0x16e128823e803b)) (q (w 0x4240b1800d0039 0x6c40e581390ada 0x761e4821f043a 0x39e252832d0955) (w 0x760908411003a 0x87c0e281650199 0x761e4801d043a 0x13aa0b1c1010a85))) (q (q (w 0x8a609c81e9001a 0x12d210bc01d042e 0x404091422b857e 0x33c23b83cb09ee) (w 0x48e06681f3030e 0x4e410b83650456 0x1a0c3c01d0232 0x3415b4007801a)) (q (w 0x63c1a98007056a 0x15b40fa81090362 0x3421584ed0392 0x1e00e81870442) (w 0x136403e85210ad5 0x7d4003810103ca 0x13b40e481e90ada 0x341b684f70856)))) (q (q (q (w 0x1e00e81870442 0x79427080510779 0x109c17480890202 0x3421584ed0726) (w 0x63c0a0813d0956 0x1c254801d03d2 0x14bc14c83ce800f 0x20c1e7405188d6)) (q (w 0xcb423780e10213 0x3340fa847900a2 0x8840e4841f000e 0x484208801d030e) (w 0x48c1148220800f 0x7411081390232 0x146006800707ba 0x1182070c3bf03b9))) (q (q (w 0x404207852f04d6 0xa4c006836d07ca 0xb1424d8279055a 0x33427f811d06a6) (w 0x13b410c824d04aa 0x1c1ee81e90856 0x72c0e281b1001a 0x8f200ec01d00a2)) (q (w 0xe6422483e5045e 0x11dc12682550796 0x33428f84ff0432 0x1440e281cb003a) (w 0x1e17e800707ba 0x120425d82ff0961 0x14611184a6803b 0x12b2049c1570125)))))) (q (q (q (q (q (w 0x4e4028411d85e6 0x93426440518442 0x48e08e82790562 0x1440d884a7058e) (w 0x12ac25a8393081a 0x7d427c4051801a 0x14602884a8830f 0x72e06e856f043d)) (q (w 0x135402841f38126 0x146003848303e6 0x57c1d5851101c1 0x33429f84c081c3) (w 0x57c07081c50392 0x774078855483e7 0x13fc0f940f18a06 0x1c241815f01e2))) (q (q (w 0x57c0e541dd80a2 0x14400381dd0906 0x3840fa80f0800f 0x146241815f0756) (w 0x4e425382230951 0x72e141827481c3 0x1354254848f01c1 0xba41ae82d681c3)) (q (w 0x13540068393081a 0xcac25341dd894e 0x3820eec1dd03e7 0x77411084bb0656) (w 0x6c4006812281c3 0x38625382c701c2 0x382091c1890639 0x38625584a903e6)))) (q (q (q (w 0x42623182990211 0x103a0c4c0310709 0x42423e41dd886a 0x7d614e85568213) (w 0x1fc05283fd0735 0x2c40c48458814b 0x11b203fc07f014a 0x58c20480ef05d2)) (q (w 0x15c0fa810900fe 0x5dc02a816d0356 0x7a409c811903ee 0x10442bb821d0442) (w 0x69c13b40558906 0x29616d82c100ff 0x1c02a80b18392 0x454282405581c2))) (q (q (w 0x24c110821f0262 0x156070805501ba 0x38400380b10a0d 0x59c05284948127) (w 0x38400380930832 0x156070859b00aa 0x159a049c1c50ab1 0x29600d858f0492)) (q (w 0x4418b811f0a09 0x13cc0b5825b0442 0x1f409c81dc8023 0x40403580ab032e) (w 0x1362058c00d074e 0x13cc10f8139014a 0x154046840f03d2 0x341d383bb0202))))) (q (q (q (q (w 0x2c423a80070162 0xbf425584a70656 0x28a058c0070906 0xdac1c7822f0a52) (w 0x156c1028299079a 0x28e231810103e2 0xef41d6800101ad 0x4340bf80e5074a)) (q (w 0x13640f381e50252 0x13dc04682fd0202 0x61cd839d09da 0x2f405140d7886e) (w 0x28e2318451087e 0x294051851b01ad 0xad40c781cb0022 0x460068483059e))) (q (q (w 0x4427f80930199 0x1c05882cf0aee 0x1fc1ca401180aa 0x1c02880f102aa) (w 0x154008815f0242 0x92a003c0110b36 0x2f421f4011807a 0xf628d83d908c6)) (q (w 0x692028c1570441 0x156018800d0002 0x1fe24b81c308ad 0x84a034c0690949) (w 0xbe42534093876a 0x27e0b7809e8147 0x11d2052c0cb0651 0x17401540b18546)))) (q (q (q (w 0x17614084aa8057 0x2c6296829f0161 0x2f6272850902f1 0x88410f81db0a09) (w 0x51c00d84ce81af 0x396227848881c3 0x15c23a82010945 0xdbc1b884be81df)) (q (w 0x426058845481e3 0xd8a086c00d0a6d 0xdf208ac5130872 0x2e424b411f837a) (w 0x1c23a80ef028f 0x1472035c0b100d6 0xcbc0de811f0236 0xdbc22b806b0916))) (q (q (w 0x3415582810506 0x17417d827900ae 0xa4c251827304ee 0x5a42c0406b8162) (w 0xccc1dc812881df 0xd5a08dc0b101aa 0xc54150411f8362 0x148c2c0412985d2)) (q (w 0x8c222415583b2 0x58e17481e08047 0x14d2028c1d700a1 0x514107416b845e) (w 0x2ce059844482db 0xaa20bfc1fd0681 0x2c414641898176 0x6c40b784e6834f))))))) (q (q (q (q (q (q (w 0x6be06e855f035e 0x29a050c0b10141 0x2c413740a78162 0x70e0588270837b) (w 0x8f20e2c0b10521 0x2c412041c98162 0x75e05883a08397 0xe4a0ecc0b107ad)) (q (w 0x2c41d341db8162 0x79e058843283bb 0x13420fac0b10855 0x2c41b642018162) (w 0x84e0588424840b 0x140210bc0b109e9 0x2c428742198162 0x8a605882d88447))) (q (q (w 0xa3a115c0b105a9 0x2c4044423d8162 0x8fe05883f68113 0x10b20cdc0b10335) (w 0x2c404242418162 0x9ae0588286810b 0xbba137c0b1081d 0x2c408e42718162)) (q (w 0x9d6058851c823b 0x1a143c0b10935 0xb4c1a640078162 0xa361f881bc8163) (w 0xae101802b08e1 0x80e0e681650441 0xc74147c1770199 0x7341a482d30406)))) (q (q (q (w 0xd2418882ae8407 0x80e101831d09ca 0x80c148c373092d 0xa440b480cc8407) (w 0x86c14841698a06 0xd141a1832702d2 0x15fa0b4c2ad0406 0x2c4066829109fe)) (q (w 0xc72058c29103a6 0x121c10e84f1030a 0xd1c110821d02ca 0xa4407783130686) (w 0x2c60b480b10556 0xe5a0b2c3710951 0x139a0b4c36506b6 0x4320c2c19d0332))) (q (q (w 0x7720ccc437095e 0x74e053819d8996 0x76c1ea84270549 0xdcc00681eb03ba) (w 0x86e21481f48407 0x79214ec42f0389 0x392085c10f0216 0x9cc25240e58876)) (q (w 0x8560ed8214821f 0x146214fc4ef03c9 0x53c18642a38036 0x2e605c8532854b) (w 0x72a0e1c3f10385 0x9b61f380a704da 0x29a040c08108cd 0x13740ee42a98062))))) (q (q (q (q (w 0xade29282048557 0x10c215cc4070409 0xafe174837103b6 0x802098c0e30261) (w 0x8bc15b42c187ce 0xc0426642b785f6 0xb2e11781c4858b 0x142a10dc21b06b1)) (q (w 0x79400a800501fa 0x8041c782130aba 0xb3e00681f509da 0x44a16ac2c107f5) (w 0x87c10e80f381e6 0x89c14682008227 0x7ac10d428d85fe 0xa4400681f48437))) (q (q (w 0xae615c82e485b3 0x86c1aa82670649 0xb6e0ed842703d6 0xa46148800d0401) (w 0x128a0cec19d086d 0xc9c18e42e38486 0x574110417782ee 0xbbe19884a685cb)) (q (w 0x74a17cc5470951 0x162400341d3801a 0x160c193839e861b 0x55c0a8828f048e) (w 0x55e00381cd061a 0x3ac06681190a79 0x1c0e68221000e 0x1c0e682ec861b)))) (q (q (q (w 0x32618684db0192 0xc360e683db0441 0xc340e680db05d9 0x107c024824281b7) (w 0x12600380c901b6 0x59c11081190199 0x73406d853d0092 0x4641474049800e)) (q (w 0x7340b3853d0442 0xc6a064c007048e 0x32411082ed01ea 0x1c0e68049048e) (w 0x32612b82428093 0x5940ab80490945 0x36e1b784aa8093 0x128c024825505c5))) (q (q (w 0x84c26982288093 0x55e169831881eb 0x5fa086c3730219 0x81c162416786f2) (w 0x2e60ff80b882ff 0x4720ffc2f30575 0x34084411d8656 0x46e180811a8213)) (q (w 0xa320ccc3730331 0x3410d42478662 0x24e0fe80928437 0x20fec2fb05a9) (w 0xdd419c4001801a 0x9d626a8274851b 0x7fa0d7c00d035d 0xdd408e41ff8656)))))) (q (q (q (q (q (w 0x46e103811a823b 0xafa103c3730435 0xdc4094421b85e2 0x7f619881fc8253) (w 0x87a147c51508e1 0x1a0a8c1510a32 0x5dc066400781b6 0x14f40e682210232)) (q (w 0x91c2534177800e 0xb44252804904f2 0x88407581ad00ae 0x5dc0aa8281039a) (w 0x1260068165000e 0x16e19882c100b5 0x88408c818d0199 0x1c0e6853d01de))) (q (q (w 0x23416540078092 0x3ae147847e8093 0x124c24f81b9097d 0x11ec096847e81df) (w 0x4b61c7855c8233 0x12c20aac1b90219 0x55a0bbc47d0062 0x73c1ff415782b6)) (q (w 0x11d4059846682b7 0x63611781c88167 0x125a0e4c38f04d9 0x9ba05ac467016a) (w 0x72414e41cd8202 0x3411782d90522 0x94415241c98062 0xf4c0c883e084db)))) (q (q (q (w 0x6540ed808904d6 0x5fa0cac1eb0202 0xf9c0e5428f8202 0xa7605d84448523) (w 0x1c24b42a5892e 0x127c0a185128577 0x43425784c4857f 0xb1617784a48583)) (q (w 0x8560a282f70429 0xd52165c2fb08d1 0xfca168c20f060e 0x40426c817f004a) (w 0x9408d82b282ff 0x5041c180c50752 0x404061817f027a 0x5f402682ce804b))) (q (q (w 0xaac11482130296 0x30e0f5800d0432 0x28209ec01b0495 0x30c2458169030a) (w 0x30e0f58373001a 0x2aa0a0c32f0955 0xa04252414b80fa 0x151c2554169866a)) (q (w 0xccc253417d865e 0xab20bec17d02ff 0x5a40a0418580d6 0x5a419a810e82d3) (w 0x14e420b82da82d3 0xe4417481ed059f 0xb4e00682f103ba 0x682167c00d059d))))) (q (q (q (q (w 0x5c408682290132 0x7741e283d50366 0xc2a04cc1eb001a 0xe340f682d3038e) (w 0x99c0ee83910456 0x8d400681eb0436 0x71e17882e9040e 0x8d40e3822d0845)) (q (w 0xf8411f830b036a 0x7741ea822b071a 0x340f5821b04ce 0x6d617882e9040e) (w 0xba418280f1059e 0x15c0a541c785e2 0x2640d0822908fe 0xf140e381b302e2))) (q (q (w 0x3418280f103ba 0x71204cc1eb05e2 0xec40438213009e 0x60c27d404f8402) (w 0x35e00380d6810f 0x1362078c08d014d 0x5bc0fc414b8286 0xcf4106830e8307)) (q (w 0x7ac08f810c8343 0xbf40808084823f 0x5c40b98024810b 0x81404283bb080e) (w 0x12ca012c2fd03ba 0x115a042c44d0042 0x2c406d41c780b2 0x36e29484a28163)))) (q (q (q (w 0x2b2058c0b102c9 0xa04139408f811e 0x3c601880f082cb 0xac2096c12d0401) (w 0xa0c08741f9850a 0x834143420784d2 0x1034164824f061e 0x492116c0b103b6)) (q (w 0x83c0df81c105d6 0x4961ef85390162 0x2c418180310259 0x4b61f084728063) (w 0x8720b6c0b102d9 0x6c0cc41c1846e 0x8de0f581e2843b 0x8c251423f811a))) (q (q (w 0x83e058820e8047 0xd62127c0b10679 0x2c410842d38162 0xb5605884e88423) (w 0x7620ebc0b103ad 0x2c415341d98162 0x76e05881da854f 0x79a0eec0b103b9)) (q (w 0x2c40fa41e78162 0x806058820083eb 0x84a102c0b10409 0x2c426b42138162) (w 0x4e058801285b7 0x8f2114c0b10451 0x2c4044423d8162 0x90605882408113))))))))) (q (q (q (q (q (q (q (q (w 0x9ba135c0b104d5 0x2c413a426f8162 0xa1e058828684eb 0x422049c0b10125) (w 0x2c40d741098162 0x46e058811a835f 0x91a0d3c0b1034d 0x2c415c42478162)) (q (w 0xade05882b68573 0x74a0fec0b103f9 0x2c407a41d38162 0x16e058805a81eb) (w 0x9b2155c0b10555 0x2c408c426d8162 0x676058819c8233 0x8520e6c0b10399))) (q (q (w 0x2c40da42158162 0xb4605882d0836b 0xb3a0cac0b10329 0x2c402742cf8162) (w 0x68605881a0809f 0x9208fc0b1023d 0x6dc15540258162 0x6de2bb848a8163)) (q (w 0xa640f8823d03c9 0xbc424941f18106 0xbae142834a847b 0x842176c145092d) (w 0xa6416542ef8372 0x7741ea820e8533 0xb2e0f58464841f 0xbc41b1842903e9)))) (q (q (q (w 0xc1e14184e285ef 0x8520e1c1c30401 0x85623e847301d6 0xc2e0f4807d0399) (w 0x107c11085750199 0x90413383ec861b 0xbc410d82f70556 0xbbe0f582ee861f)) (q (w 0x22e013808b0ab9 0x115a050c29f0141 0x2820a3c475028e 0xbbc25f40a1811a) (w 0xdea14fc49f0926 0x342014c02f0052 0xe4416a821101d2 0x2c2017c00d07aa))) (q (q (w 0x1ac15740b1801a 0x114c0bb81d281a3 0x3410940e988fa 0x49e006812682ef) (w 0x29a108c00d0ab9 0x340d140a7801a 0x67e006819e8347 0x7620ebc00d03ad)) (q (w 0x340ed41d9801a 0x77600681dc83b7 0x7d20f3c00d03cd 0x3410041f5801a) (w 0x81600682048403 0x9aa109c00d0481 0x3408e4241801a 0x9ae0068286823b))))) (q (q (q (q (w 0x91a0d3c00d034d 0x3410d4247801a 0xa1e00682b88437 0x7f215bc00d056d) (w 0x3407a41fd801a 0x16e006805a81eb 0x672155c00d0555 0x34168419d801a)) (q (w 0x65600681948573 0x3c2027c00d009d 0x3401240f1801a 0xc60068030804b) (w 0x622092c00d0249 0x340b64189801a 0x8b6006822c82db 0x70a10ac00d0429))) (q (q (w 0x3415441c3801a 0xb4600682f68553 0x83a16ac00d0a19 0x34187420f801a) (w 0x22e006808a85df 0xa7a050c00d0141 0xbec0c6400d801a 0x9b617a826c831b)) (q (w 0x16a05ec0070179 0xddc08c405b85fe 0x72617d81c88233 0x7da063c0c701c5) (w 0x5741af841f05ba 0x112c012843e83ef 0xbd62618482853f 0x64e114819302ed)))) (q (q (q (w 0x42e0f7810b05a5 0x43c1748335056d 0xc74194834305f2 0x32c12581790946) (w 0xaf41618105025e 0x32e24580f906ce 0x15c03481470141 0x1c170858d08ea)) (q (w 0x32c2cd810680d3 0x32e06d84a88143 0x1b2087c2f105f6 0x1b613b82730506) (w 0x115c24b845b0225 0x9bc05b80bb03d2 0x23422280f9033a 0x1a40f582ba8227))) (q (q (w 0x44c198817f0916 0x11d405084a701f2 0x92c01c801b0a4e 0x28405184a3020e) (w 0x17c03684a48073 0x9ba034c097031e 0x1c24b811383d6 0x5dc034848b025f)) (q (w 0xe417f80f9011a 0x12aa0bcc0a1094e 0xcac252827782ca 0x5e415bc4a70662) (w 0x31c26141798142 0x31e0508107020a 0x125c056807d0225 0x3e415b80c7000e)))))) (q (q (q (q (q (w 0x284253803905fe 0x5e423a80c78036 0xb942b981348227 0x1bc03c417982ba) (w 0x3b428b8165050a 0x33c07181a30016 0x1bc03b82468017 0x334029806d094a)) (q (w 0xa32029c15302b2 0x75410784ab058e 0x12a406680530362 0x58409c815302b2) (w 0x51c05a800b026a 0x11d42458179092e 0xe2c0ed841b081a 0x129c17f82b703ce))) (q (q (w 0xbfc07c82b7025e 0x41c05084a70072 0x8404e809b088a 0xe408980c708ea) (w 0xa44100400b8036 0x14e17f8331044e 0x19c25580bf02a9 0x70a033c165036e)) (q (w 0x129411380530512 0x2ac222805700ce 0x1f4046847506a2 0x76c1e981eb04de) (w 0x125c25382ff056e 0x4ac21a826e80cf 0xbfc233808f0106 0x2c03382b7094e)))) (q (q (q (w 0x3e405081070072 0x1b40c3810480db 0x41c01c800b00ce 0x29a036c0f90142) (w 0x1b423a808d00d2 0xe3c03380070916 0xbfc00582b70402 0x28425381070072)) (q (w 0x21c2af400b81f2 0xb41bf80628073 0x18e0458437098a 0xa0409181c10639) (w 0x14aa033c0bd04e6 0x78c13780fb01fe 0x4ca036c1dd0722 0x1be005815d006a))) (q (q (w 0x1de23a80b70889 0x1e610083b10541 0x20e09a80f3026d 0x111418380bf08ad) (w 0x120a043c067092e 0x914068408f86d2 0x47426384a68137 0xa0402e84a900fe)) (q (w 0x26c12d827304f2 0x1760438067060e 0x1740338207028d 0x19e152847480bb) (w 0xa1a043c2b9049d 0x2c200bc0170032 0x33c0d1401983d6 0x2860ab84828137))))) (q (q (q (q (w 0x11b2055c3a30181 0x20c2af40b185e2 0x2d60f582ee8107 0xba060c2cf0369) (w 0x4cc241402f8276 0x37401c8082818f 0x84402b801b0073 0x20e100838f02ee)) (q (w 0x122a068c057035d 0x15424140dd8b36 0x37615a817d01ba 0xfac131805f0915) (w 0xa8402782650006 0x120c01c822f0092 0x69402b801b005a 0x22c0468109033a))) (q (q (w 0xb64100842f071e 0xcb403c400381ba 0xabc14984ab011a 0x17425282a504b6) (w 0x6c40c140038006 0xe6c27682c1047e 0x2340f580d1098a 0xe17d80028073)) (q (w 0x126425981550919 0xe601c84828093 0x1e612182590021 0x10da068c0030945) (w 0x166c03c40018002 0x87203cc0d1012e 0x125c125848b0a2e 0x90a03cc0d100f2)))) (q (q (q (w 0x1e415284a304b2 0x20c24140038006 0x4f40ce40318062 0xc620e803080f3) (w 0xcbc01cc0550071 0x15625f82b50786 0xc40ee83d50019 0x12c4046841d00aa)) (q (w 0xad401c40318006 0x122a01cc4a3031e 0x5aa02ac4ab065e 0x13c1c384010566) (w 0x22c0ce802d045e 0xb6420281dd0996 0x107401c80550946 0xc600182b50062))) (q (q (w 0x166c00d80010905 0xc40c782b50496 0x6c07281988003 0x12e4139824b09fa) (w 0x1e2000c0010062 0xc254403985e2 0x125c00080310072 0xc602e80e68003)) (q (w 0x166c24181c90945 0x174252808d0062 0x33c16140318002 0x12a404c81b90412) (w 0x7741e284a50916 0xc420e805d0972 0xa72001c0030002 0x125c00180010192))))))) (q (q (q (q (q (q (w 0xe2cd84828003 0xba018c2f1097d 0x774080821903d6 0x3bc0dc8098805f) (w 0xaac0d880f48073 0x13c0f984aa809f 0x13e00081eb011a 0x5400280630065)) (q (w 0x8440e68193009a 0x30c0bb822904de 0x4340728071011a 0x8041c7826903d6) (w 0x424881db07a6 0xfe42454005809e 0xe3c00284a5011a 0x402784910402))) (q (q (w 0x1624b80010146 0x5600d822f00a5 0x9c123827d04bd 0x714029809d005a) (w 0x8bc10b805d094a 0x17425282270542 0xb611a8308804f 0x4741a7820d05ad)) (q (w 0x9f411640338676 0x21a026c05d094a 0x129a027c1bf0646 0xf9c01340558002) (w 0xb8c013c2010762 0x17425a82a504b6 0x23401384a280c7 0x17425a80550956)))) (q (q (q (w 0xef2013c001000a 0x13c112827d054e 0xb7c11f82030216 0xf4c0d3826103d6) (w 0xe440ed84270836 0x68203cc4b503ba 0x9f41298309069e 0x1e414b82950066)) (q (w 0x106c20680bb094a 0x8e402e84b503b6 0x18c01384a9058e 0x1402a84ab011a) (w 0x125c00080a30002 0x1608b83168003 0xab414181c70989 0x5040358201071e))) (q (q (w 0xce02f8108804f 0x1c01384a50972 0x1292013c0070916 0xce01381650066) (w 0xcd425282810309 0x11a2013c033004e 0x9c245403383e2 0x1c2454027800e)) (q (w 0x136c12a829e80ab 0x422031c0970492 0x129402f80070972 0xa0c22b406b80aa) (w 0x75a02cc27300b2 0x1ac02a8059027a 0x9e02a8141004e 0x129402f83350211))))) (q (q (q (q (w 0x9e013816500aa 0x10bc27681f10161 0x14a426340558852 0x10bc276803280d7) (w 0xe6c17d80338852 0xca041c41500f3 0x13141cd842f0102 0xa6404184a500b2)) (q (w 0xbf4241815f05ba 0x1c035841d09be 0x10440134033804e 0x92c06f82c280b3) (w 0x10541cd805505ba 0x9c02c8007047a 0x1660b284a480ab 0x9c20e803300aa))) (q (q (w 0x115a013c0330a8e 0x3a2019c44100ee 0x17c04b808d004a 0x15602e84a5066a) (w 0x74c00d801f00c5 0x122c02f8335011a 0x1044241805d094a 0x120c02a8007004e)) (q (w 0x7e00380270916 0x5d404b84410165 0x4f40e94055804e 0x154019803c80c7) (w 0x9c00f8175012e 0x111405b84568067 0xa9c004852a80ab 0x68c03d81bb04f2)))) (q (q (q (w 0x40c07e8137019e 0x62c0f2822901f2 0x74422d808503d2 0x54406681f705d6) (w 0x14404681d30036 0xe440f3838b00be 0x174252833503ba 0x2600380270916)) (q (w 0x9c16e815d00a9 0xd7c15181f680a3 0x144046803d03a6 0x7c019841d0012) (w 0x122c02f8335012e 0x9c02e84a5000e 0xce0038366803f 0x9540048079014d))) (q (q (w 0x14642a080d70036 0x2341458505059a 0x57c16e8221043e 0x1c245805f0066) (w 0x7c013805d094a 0x7e03481768013 0x1c245817f0146 0x18a013c08d0012)) (q (w 0x9c02e84a500be 0x1c245817f0146 0x7a013c08d0012 0x14c4222401f811a) (w 0x2c15480210906 0x9c25140218036 0x129402f81d30042 0xe3c046801f00ba)))))) (q (q (q (q (q (w 0x122c051817f0402 0x87a004c0070012 0x6c09c80ad0616 0x7741dd82d50482) (w 0x10408840218202 0x9e11884d903de 0x1c0af857b0441 0xf60af830c8067)) (q (w 0x452010c0d50041 0xe04222829304a2 0x149c03780418946 0x12a425380210906) (w 0x76c206842708ea 0x1460bf800909aa 0x8601980210905 0x129c065800b05fe))) (q (q (w 0xc140bf800908ea 0x48401f403380a2 0x14609b8482807f 0x120a02ac1210909) (w 0xec2414035806a 0x18e0a984828077 0x120a034c1210821 0x154c241406b8a4e)) (q (w 0x1e6090836680ef 0x120a03dc57d0905 0x14ec241408182ea 0x21607b84828107) (w 0x120a025c04b0905 0x48400840878262 0x1be03784828023 0x129201ec03d0905)))) (q (q (q (w 0x2423a408b80ba 0x111412680e0813b 0x90c12580cb00d6 0x27611c809d048a) (w 0x1e418e80a50079 0x1c01980bd098e 0xf602084a88067 0x12a401e816300dd)) (q (w 0x2423a809d0946 0x10140ed8427081a 0x9dc252833503ea 0x129a01ec033066e) (w 0xcd401e85470042 0x2c23a8277094a 0x43c0048033066e 0xaaa003c0070916))) (q (q (w 0x6c08d400983d6 0x1b403e81df0152 0x68c02b80610043 0x7741e280d503f6) (w 0xc040dc820f027e 0x18409f80208067 0x68c107819f00ae 0x8618081dd078a)) (q (w 0x13c2a5802d0249 0x106c0a682030232 0x9f41c6842907a6 0xb640ed820f04f6) (w 0xbcc163811d0456 0xb623981eb08f6 0x125a01ec19b08f9 0x2040334041800e))))) (q (q (q (q (w 0x1b6003841d00cf 0x1be02b809b05e9 0x43201ac085006a 0x2060ed83d30072) (w 0x2204dc0d30345 0x63c0404009812a 0x20602080070282 0xee01d806f015d)) (q (w 0xc40aa83d30782 0xe40048081083a 0x63c00380010282 0x2d422f40098082) (w 0xa4c08f40318032 0x109c1e98285055a 0x104018806f83b6 0xc60878009066e))) (q (q (w 0x24018833500b1 0x40a082148013 0xc6004818f000e 0x9624f802508e5) (w 0x1c012801f0079 0xc200fc00900d2 0x7c19a84a502ca 0xafc16b8026803f)) (q (w 0xba408081430886 0x9140b18048804b 0x81400f84a1004a 0x7741dd8427081a) (w 0xf4c00681f5080a 0x63c003806903b6 0x9c404c401f8012 0x76c1e9800d003e)))) (q (q (q (w 0x24034818f000e 0x10405a84a88013 0x5a4004800d866e 0xf7c164826a8013) (w 0x99c1fa823307d2 0x52410d8539018a 0x7ac0278363056a 0x11f4016812d05be)) (q (w 0x4075847f08e6 0xb642148405031e 0x76c20d83d3000e 0x7e004808b066a) (w 0xab40ec82850055 0x304149818102e2 0x7ac17482d30436 0x7c19b84a9092e))) (q (q (w 0x1c03682d90852 0x22c19a805d031e 0xf1401a80258012 0x24045833503ba) (w 0x22c19a803a804f 0x312015c0250012 0x13c0a4814f0156 0x2440f583e105be)) (q (w 0x109c20d83d3012e 0xa6c092402d80e2 0x53c223843d009a 0x86c027820f04ce) (w 0xac01682cb05a2 0x63c01c8025004e 0xf4c0208099000e 0x76c213841b081a)))))))) (q (q (q (q (q (q (w 0x22c19a81dd078a 0x1ac12e402b8012 0x9402e802b004e 0x104003818f0072) (w 0xbc4004808b066a 0x18c06640278952 0x1ec063804b02f6 0xba413680c1088a)) (q (w 0x94005806b0946 0x10340208027066e 0x24045833503b6 0xbc425440258952) (w 0x5141f04025804a 0x22c19a81db07a6 0x10401280690012 0x14ac030809a804f))) (q (q (w 0x153c1d482b3002e 0xcc0e6813b027e 0x7ac0ca81ed0446 0xe40138101097e) (w 0xf140c78007003e 0x22c19a81dd0722 0x10401280690012 0x9c0d981b4802f)) (q (w 0x240458335028a 0x5c19b8041004a 0xa416a40098952 0x2242a781730322) (w 0x6cc0ee83bb0426 0x2840028086802f 0x9540fe8458800b 0x14252845d049a)))) (q (q (q (w 0x4e4255827700de 0x1040aa80190432 0x76c1e98009031e 0x554255400582fe) (w 0x36a00cc1db07a6 0x1040f5810d002e 0x76c1e98009000a 0x5403b400582fe)) (q (w 0x63c00580db094e 0x5600480050116 0x5e003800108e9 0x11d402f80f101b5) (w 0x5fc0ee84cb0012 0x7e00a80050116 0xa3c0f5820d0041 0xeec253808b01aa))) (q (q (w 0x140bf804103ba 0x16087801f002a 0x104004817d0031 0x6c023818c802b) (w 0x36c04780c7088a 0x6e41f081390016 0x8041f381db07a6 0x2400a801702fa)) (q (w 0x1e200ac4ab0082 0xbe40028015031e 0x43c0048005060a 0x19a004c48b000b) (w 0x594162401580d6 0x6c04180a3033a 0x6603580170496 0x5400c80030011))))) (q (q (q (q (w 0xddc01e4015800e 0x54003800108e6 0x6c01b814a8033 0x154002802e803f) (w 0x12d2010c0150082 0x640028021036e 0x12ac13f82748033 0x1f40e6820b0a8a)) (q (w 0x22c02a80af015a 0x11d4020805d096a 0x6400380150002 0x7741dd801f0012) (w 0x11d402a805d096a 0x1c00a80010032 0x8e406d84c70a52 0x4412b82e28033))) (q (q (w 0xb6a008c0150472 0xbc020401f8036 0x540348015000a 0x4040f5801e8043) (w 0x104254824b028a 0x36c00a802106c2 0x73c00740158472 0x2fc22b8545050a)) (q (w 0x122c0208245088a 0x5400c8011000a 0x460328084801f 0x33c1e3809f0351) (w 0x4c04983d30362 0x56080814502ce 0x129419880b50081 0x12a400b833702ca)))) (q (q (q (w 0xcdc16280b4802f 0x12ec24e800102ca 0x5e003801708f6 0x7fc00d80cf00a1) (w 0x129c113822f0396 0xb8425484ab0946 0x8141f284030016 0x2400b800f003a)) (q (w 0x642bb84b48033 0xadc00680170012 0x12a415b819a8013 0x260038009092e) (w 0xc20e81eb0029 0xad424584970952 0x3c00280070012 0xc7c14981288013))) (q (q (w 0x234142815b055a 0x1c23a81470002 0x12a400280090916 0x772006c00f0946) (w 0x19400882ed032e 0x3c20e84a9000e 0xcb4002848b001a 0xa00ac0090116)) (q (w 0x9d40f583d302da 0x541d7807f03b6 0xcb420e84a9092e 0x122c007808b0956) (w 0x560038009000a 0xfc02d8003094d 0x2fc22b85490036 0x5e251808b088a)))))) (q (q (q (q (w 0x49c1db84ed046d 0x1f400d80cf02de 0x152417681ad0356 0x73c032801101b2) (w 0x93411d4011892e 0x15c12382790562 0x662518227010a 0xf8403a80730379)) (q (w 0xfc41e98019028a 0x81410081db07ca 0x22c25382b7044e 0x102200cc0170946) (w 0x4c0b181b10a86 0xc0a281eb0202 0x115c2518019056a 0x3400b80150022))) (q (q (w 0x122c254800f083a 0x240038497000a 0x115c12d81f88013 0x132c0c480b9088a) (w 0x2340b281dd094a 0x2400384970002 0x128c25382ff056e 0x10c10c400d801e)) (q (w 0x8bc0fe8053008a 0x2c004808f088a 0x15dc2528007092e 0x14245800d08ea) (w 0x128c25382ff056e 0x104c029400b801e 0x40411781eb04de 0x11d42bb84a50016)))) (q (q (w 0x129c15b82ff001a 0x1c24b80050916 0x102a005c00f0946 0x90417380230272) (w 0x101c08081e105aa 0xcb40ee82050776 0xc0c067847505c2 0xc16180010956)) (w 0x122c251800b0a8e 0x1c002800f0012 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2400953 : (runProg 5 (evenMask 217) (s2400953,get4 s2400953 0) p2400953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h57 h80 h97 h112 h125
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u48 := (R u112 Z2435 112)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u121 := (R u97 (R Z4098 u57 57) 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u126 := (R u127 (R u125 (R u121 Z3151 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3161 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3162 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3163 121) 125) 127)
  have u29 := (R u97 (R Z4052 u93 93) 97)
  have u45 := (R (R u97 Z4084 97) u109 109)
  have u53 := (R (R u97 Z4094 97) u117 117)
  have u62 := (R (R u97 Z4102 97) u126 126)
  have good : Claims4 f s2400953 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u63 (R u29 Z1566 29) 63),Z3774,(R u1 Z9 1)⟩,⟨(R u45 Z622 45),(R u112 Z2255 112),Z4019,(R u45 Z622 45)⟩,⟨(R u53 (R u29 Z1038 29) 53),(R u63 Z2824 63),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨(R u18 Z1303 18),Z3321,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z309,(R (R (R Z1657 u80 80) u95 95) u128 128),Z3864,Z309⟩,⟨Z747,(R u63 (R u45 Z2396 45) 63),Z4077,Z747⟩,⟨Z1129,(R u62 Z2977 62),Z1129,Z1129⟩,⟨Z1364,Z3467,Z1364,Z1364⟩⟩,⟨⟨Z357,Z1984,Z3900,Z357⟩,⟨(R Z799 u48 48),(R (R (R Z2645 u99 99) u119 119) u123 123),(R Z799 u48 48),(R Z799 u48 48)⟩,⟨Z1189,Z3096,Z1189,Z1189⟩,⟨Z1412,Z3572,Z1412,Z1412⟩⟩,⟨⟨Z532,(R u45 Z2077 45),Z3938,Z532⟩,⟨(R (R Z966 u67 67) u81 81),(R (R u53 Z2722 53) u61 61),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨Z1218,(R u63 Z3241 63),Z1218,Z1218⟩,⟨(R (R u29 Z1469 29) u61 61),Z3649,(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u63 Z1572 63),Z3809,(R u1 Z101 1)⟩,⟨(R u29 Z632 29),(R u45 Z2294 45),Z4035,(R u29 Z632 29)⟩,⟨Z1076,Z2880,Z1076,Z1076⟩,⟨(R u82 Z1329 82),Z3328,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z316,(R Z1769 u33 33),Z3874,Z316⟩,⟨(R (R Z772 u80 80) u111 111),(R u63 Z2402 63),(R u97 Z4096 97),(R (R Z772 u80 80) u111 111)⟩,⟨Z1155,(R (R (R Z3017 u106 106) u114 114) u126 126),Z1155,Z1155⟩,⟨(R (R Z1389 u95 95) u123 123),Z3495,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z389,(R (R (R Z2009 u99 99) u111 111) u119 119),Z3907,Z389⟩,⟨(R u82 Z907 82),Z2664,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1197,(R (R Z3119 u123 123) u128 128),Z1197,Z1197⟩,⟨Z1425,Z3591,Z1425,Z1425⟩⟩,⟨⟨Z548,Z2170,Z3949,Z548⟩,⟨(R u18 Z981 18),(R u62 (R u53 Z2755 53) 62),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1226,(R u63 Z3245 63),Z1226,Z1226⟩,⟨Z1500,Z3691,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z1629,Z3829,(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z671,(R (R u45 Z2302 45) u61 61),Z4044,Z671⟩,⟨Z1100,Z2904,Z1100,Z1100⟩,⟨Z1343,Z3339,Z1343,Z1343⟩⟩,⟨⟨Z320,(R u34 Z1906 34),Z3882,Z320⟩,⟨Z778,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z4110,Z778⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 Z3035 63),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1394,Z3506,Z1394,Z1394⟩⟩,⟨⟨(R u1 Z423 1),Z2021,Z3919,(R u1 Z423 1)⟩,⟨Z922,Z2682,Z922,Z922⟩,⟨Z1210,(R u62 Z3195 62),Z1210,Z1210⟩,⟨Z1432,Z3613,Z1432,Z1432⟩⟩,⟨⟨Z565,Z2196,Z3964,Z565⟩,⟨(R u82 Z1000 82),(R u63 (R u53 Z2808 53) 63),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u29 Z1236 29),(R u63 (R u62 Z3266 62) 63),(R u29 Z1236 29),(R u29 Z1236 29)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z3722,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z1653 u80 80) u95 95),Z3854,(R u1 Z212 1)⟩,⟨Z725,(R u62 (R u45 Z2339 45) 62),Z4067,Z725⟩,⟨(R u82 Z1113 82),(R (R Z2910 u119 119) u128 128),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1351,Z3460,Z1351,Z1351⟩⟩,⟨⟨Z336,Z1958,Z3886,Z336⟩,⟨Z783,Z2604,Z4122,Z783⟩,⟨Z1182,Z3086,Z1182,Z1182⟩,⟨Z1401,Z3540,Z1401,Z1401⟩⟩,⟨⟨Z518,Z2047,Z3928,Z518⟩,⟨Z948,(R (R Z2697 u100 100) u114 114),Z948,Z948⟩,⟨Z1214,(R u62 (R Z3201 u61 61) 62),Z1214,Z1214⟩,⟨Z1438,Z3632,Z1438,Z1438⟩⟩,⟨⟨(R Z616 u80 80),Z2223,Z3970,(R Z616 u80 80)⟩,⟨Z1023,(R u63 (R u53 Z2817 53) 63),Z1023,Z1023⟩,⟨(R (R (R Z1282 u73 73) u81 81) u93 93),(R u63 Z3273 63),(R (R (R Z1282 u73 73) u81 81) u93 93),(R (R (R Z1282 u73 73) u81 81) u93 93)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z3756,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u63 (R u29 Z1568 29) 63),Z3789,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u112 Z2256 112),(R u97 Z4021 97),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u53 (R u29 Z1043 29) 53),(R u63 Z2826 63),(R u53 (R u29 Z1043 29) 53),(R u53 (R u29 Z1043 29) 53)⟩,⟨(R u82 Z1316 82),Z3323,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z310,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3866,Z310⟩,⟨Z748,(R u63 (R u45 Z2398 45) 63),(R u97 Z4080 97),Z748⟩,⟨Z1151,(R u62 Z2978 62),Z1151,Z1151⟩,⟨Z1366,Z3473,Z1366,Z1366⟩⟩,⟨⟨Z362,(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),Z3903,Z362⟩,⟨(R u18 Z891 18),(R (R (R (R Z2646 u99 99) u113 113) u119 119) u123 123),(R u18 Z891 18),(R u18 Z891 18)⟩,⟨Z1190,Z3111,Z1190,Z1190⟩,⟨Z1413,Z3575,Z1413,Z1413⟩⟩,⟨⟨Z536,(R (R Z2088 u33 33) u57 57),Z3940,Z536⟩,⟨(R (R Z967 u67 67) u81 81),(R (R u53 Z2724 53) u61 61),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨Z1222,(R u63 Z3242 63),Z1222,Z1222⟩,⟨(R (R u29 Z1470 29) u61 61),Z3680,(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩⟩⟩,⟨⟨⟨Z184,Z1618,Z3823,Z184⟩,⟨(R u45 Z633 45),(R (R u45 Z2297 45) u61 61),(R u97 Z4037 97),(R u45 Z633 45)⟩,⟨(R u18 Z1083 18),Z2881,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u82 Z1331 82),Z3333,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z317,(R u34 Z1802 34),Z3875,Z317⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u112 Z2472 112),(R u97 Z4100 97),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1158,(R u63 Z3023 63),Z1158,Z1158⟩,⟨(R (R Z1390 u95 95) u123 123),Z3496,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R Z405 u80 80),(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),Z3914,(R Z405 u80 80)⟩,⟨(R u82 Z910 82),Z2665,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1199,(R (R Z3120 u123 123) u128 128),Z1199,Z1199⟩,⟨Z1426,Z3594,Z1426,Z1426⟩⟩,⟨⟨Z557,Z2172,Z3950,Z557⟩,⟨(R u82 Z997 82),(R u62 Z2767 62),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1228,(R u63 Z3246 63),Z1228,Z1228⟩,⟨(R u62 (R u29 Z1504 29) 62),Z3703,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1630,Z3830,(R u1 Z205 1)⟩,⟨Z707,Z2329,Z4046,Z707⟩,⟨(R u82 Z1103 82),(R (R Z2906 u119 119) u128 128),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1344,Z3341,Z1344,Z1344⟩⟩,⟨⟨Z323,(R u34 Z1910 34),Z3883,Z323⟩,⟨Z779,(R (R (R (R Z2512 u17 17) u33 33) u50 50) u57 57),Z4112,Z779⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 Z3036 63),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1395,Z3531,Z1395,Z1395⟩⟩,⟨⟨Z497,(R Z2033 u48 48),Z3923,Z497⟩,⟨Z934,Z2691,Z934,Z934⟩,⟨Z1211,(R u62 (R Z3198 u61 61) 62),Z1211,Z1211⟩,⟨Z1433,Z3614,Z1433,Z1433⟩⟩,⟨⟨Z571,(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),Z3966,Z571⟩,⟨(R u82 Z1007 82),(R u63 Z2811 63),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u29 Z1247 29),(R u63 (R u62 Z3268 62) 63),(R u29 Z1247 29),(R u29 Z1247 29)⟩,⟨Z1538,Z3733,Z1538,Z1538⟩⟩⟩,⟨⟨⟨Z300,(R (R Z1654 u95 95) u128 128),Z3858,Z300⟩,⟨Z726,(R u62 Z2349 62),Z4068,Z726⟩,⟨(R u82 Z1115 82),(R u125 (R u121 Z2945 121) 125),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1356,Z3462,Z1356,Z1356⟩⟩,⟨⟨Z346,Z1979,Z3895,Z346⟩,⟨Z785,Z2619,Z4154,Z785⟩,⟨Z1184,Z3092,Z1184,Z1184⟩,⟨Z1403,Z3543,Z1403,Z1403⟩⟩,⟨⟨Z519,(R u112 Z2057 112),Z3929,Z519⟩,⟨Z952,(R (R Z2699 u100 100) u114 114),Z952,Z952⟩,⟨Z1215,(R u63 Z3233 63),Z1215,Z1215⟩,⟨Z1444,Z3635,Z1444,Z1444⟩⟩,⟨⟨(R Z617 u80 80),Z2226,Z3975,(R Z617 u80 80)⟩,⟨(R u29 Z1025 29),(R u63 (R u53 Z2820 53) 63),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z1288,Z3317,Z1288,Z1288⟩,⟨(R u63 Z1560 63),Z3763,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u63 (R u29 Z1569 29) 63),Z3803,(R u1 Z99 1)⟩,⟨(R u29 Z630 29),(R u112 Z2268 112),Z4028,(R u29 Z630 29)⟩,⟨(R (R (R (R Z1074 u69 69) u81 81) u93 93) u117 117),Z2859,(R (R (R (R Z1074 u69 69) u81 81) u93 93) u117 117),(R (R (R (R Z1074 u69 69) u81 81) u93 93) u117 117)⟩,⟨(R u82 Z1319 82),Z3325,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z314,Z1754,Z3868,Z314⟩,⟨Z749,(R u63 Z2399 63),(R u97 Z4082 97),Z749⟩,⟨Z1153,(R (R Z2989 u50 50) u57 57),Z1153,Z1153⟩,⟨Z1367,Z3488,Z1367,Z1367⟩⟩,⟨⟨Z363,(R (R (R Z2006 u99 99) u101 101) u111 111),(R u97 Z3905 97),Z363⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2647,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1191,Z3113,Z1191,Z1191⟩,⟨Z1421,Z3579,Z1421,Z1421⟩⟩,⟨⟨Z544,(R u34 Z2122 34),Z3946,Z544⟩,⟨(R u18 Z971 18),(R (R u53 Z2726 53) u61 61),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1223,(R u63 Z3243 63),Z1223,Z1223⟩,⟨(R (R u29 Z1471 29) u61 61),Z3684,(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z1623,Z3826,(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R u45 Z2299 45) u61 61),Z4038,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u18 Z1087 18),Z2883,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u82 Z1332 82),Z3335,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z318,(R u34 Z1811 34),Z3880,Z318⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z4103,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1161,(R u63 Z3024 63),Z1161,Z1161⟩,⟨(R (R Z1392 u95 95) u123 123),Z3500,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z420 1),Z2011,Z3916,(R u1 Z420 1)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2678,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1200,(R (R Z3122 u123 123) u128 128),Z1200,Z1200⟩,⟨Z1427,Z3595,Z1427,Z1427⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z2185,Z3957,(R (R Z559 u67 67) u73 73)⟩,⟨(R u82 Z998 82),(R u62 Z2768 62),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1231,(R u63 (R Z3247 u61 61) 63),Z1231,Z1231⟩,⟨(R u62 (R u29 Z1507 29) 62),Z3716,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1631,Z3848,(R u1 Z206 1)⟩,⟨Z716,(R u62 (R u45 Z2335 45) 62),Z4048,Z716⟩,⟨(R u82 Z1107 82),(R (R Z2907 u119 119) u128 128),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1345,Z3385,Z1345,Z1345⟩⟩,⟨⟨Z334,(R u34 Z1916 34),Z3884,Z334⟩,⟨Z780,Z2594,Z4118,Z780⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z3037 63),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1399,Z3536,Z1399,Z1399⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R u112 Z2045 112),Z3925,(R (R (R Z510 u66 66) u73 73) u106 106)⟩,⟨Z935,(R (R Z2694 u100 100) u114 114),Z935,Z935⟩,⟨Z1212,(R u62 (R Z3199 u61 61) 62),Z1212,Z1212⟩,⟨Z1436,Z3619,Z1436,Z1436⟩⟩,⟨⟨Z584,(R (R (R Z2219 u105 105) u111 111) u123 123),(R u97 Z3968 97),Z584⟩,⟨(R u82 Z1009 82),(R u63 Z2814 63),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1259 u17 17) u57 57),(R u63 Z3269 63),(R (R Z1259 u17 17) u57 57),(R (R Z1259 u17 17) u57 57)⟩,⟨Z1540,Z3735,Z1540,Z1540⟩⟩⟩,⟨⟨⟨Z306,(R (R (R Z1655 u80 80) u95 95) u128 128),Z3860,Z306⟩,⟨Z729,(R (R (R (R Z2380 u102 102) u106 106) u109 109) u126 126),Z4073,Z729⟩,⟨(R u82 Z1120 82),(R (R u121 (R (R Z2962 u105 105) u113 113) 121) u123 123),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1357,Z3464,Z1357,Z1357⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1982,Z3896,(R (R Z347 u67 67) u69 69)⟩,⟨Z788,(R (R (R (R Z2641 u99 99) u113 113) u119 119) u123 123),Z4156,Z788⟩,⟨Z1186,Z3093,Z1186,Z1186⟩,⟨Z1404,Z3553,Z1404,Z1404⟩⟩,⟨⟨Z522,(R (R Z2060 u100 100) u102 102),Z3934,Z522⟩,⟨Z961,(R u53 Z2710 53),Z961,Z961⟩,⟨Z1216,(R u63 Z3235 63),Z1216,Z1216⟩,⟨Z1446,Z3639,Z1446,Z1446⟩⟩,⟨⟨Z618,Z2231,Z3977,Z618⟩,⟨(R u53 (R u29 Z1032 29) 53),(R u63 (R u53 Z2821 53) 63),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨(R u18 Z1290 18),Z3318,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u63 Z1562 63),Z3765,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u63 Z1571 63),Z3806,(R u1 Z100 1)⟩,⟨(R u45 Z631 45),(R (R Z2273 u100 100) u106 106),Z4030,(R u45 Z631 45)⟩,⟨(R (R (R (R Z1075 u69 69) u81 81) u93 93) u117 117),Z2872,(R (R (R (R Z1075 u69 69) u81 81) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u81 81) u93 93) u117 117)⟩,⟨(R u82 Z1325 82),Z3327,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z315,Z1763,Z3873,Z315⟩,⟨Z750,(R u63 Z2401 63),(R u97 Z4092 97),Z750⟩,⟨Z1154,(R u121 Z2995 121),Z1154,Z1154⟩,⟨Z1375,Z3489,Z1375,Z1375⟩⟩,⟨⟨Z373,(R (R (R Z2008 u101 101) u111 111) u119 119),Z3906,Z373⟩,⟨(R u82 Z906 82),Z2652,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1192,Z3117,Z1192,Z1192⟩,⟨Z1423,Z3589,Z1423,Z1423⟩⟩,⟨⟨Z545,(R u34 Z2134 34),(R u97 Z3948 97),Z545⟩,⟨(R u18 Z974 18),Z2753,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1225,(R u63 Z3244 63),Z1225,Z1225⟩,⟨(R (R u29 Z1473 29) u61 61),Z3686,(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z1628,Z3828,(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R (R (R (R Z669 u69 69) u73 73) u93 93) u109 109),(R (R u45 Z2300 45) u61 61),Z4039,(R (R (R (R Z669 u69 69) u73 73) u93 93) u109 109)⟩,⟨(R u18 Z1094 18),Z2884,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1341,Z3337,Z1341,Z1341⟩⟩,⟨⟨Z319,(R u53 (R u45 Z1866 45) 53),Z3881,Z319⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z4108,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1167,(R u63 Z3025 63),Z1167,Z1167⟩,⟨(R (R Z1393 u95 95) u123 123),Z3505,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z421 1),Z2017,Z3918,(R u1 Z421 1)⟩,⟨Z917,Z2680,Z917,Z917⟩,⟨Z1202,(R u62 Z3194 62),Z1202,Z1202⟩,⟨Z1430,Z3596,Z1430,Z1430⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z2195,Z3959,(R (R Z564 u67 67) u73 73)⟩,⟨(R u82 Z999 82),(R (R (R (R Z2804 u102 102) u114 114) u117 117) u126 126),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1235,(R u63 (R u62 Z3265 62) 63),Z1235,Z1235⟩,⟨(R u62 (R u29 Z1509 29) 62),Z3719,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1643,Z3849,(R u1 Z211 1)⟩,⟨Z724,(R u62 (R u45 Z2337 45) 62),(R u97 Z4066 97),Z724⟩,⟨(R u82 Z1109 82),(R (R Z2909 u119 119) u128 128),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1350,Z3424,Z1350,Z1350⟩⟩,⟨⟨Z335,(R u34 Z1922 34),Z3885,Z335⟩,⟨Z782,Z2598,Z4120,Z782⟩,⟨(R (R Z1181 u95 95) u119 119),Z3071,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1400,Z3538,Z1400,Z1400⟩⟩,⟨⟨Z512,(R u112 Z2046 112),(R u97 Z3927 97),Z512⟩,⟨(R Z941 u17 17),(R (R Z2696 u100 100) u114 114),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1213,(R u62 (R Z3200 u61 61) 62),Z1213,Z1213⟩,⟨Z1437,Z3620,Z1437,Z1437⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),Z3969,(R Z614 u80 80)⟩,⟨Z1021,(R u63 Z2815 63),Z1021,Z1021⟩,⟨(R u121 Z1265 121),(R u63 Z3271 63),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z1551 u93 93) u126 126),Z3739,(R (R Z1551 u93 93) u126 126),(R (R Z1551 u93 93) u126 126)⟩⟩⟩,⟨⟨⟨Z308,(R (R (R Z1656 u80 80) u95 95) u128 128),Z3861,Z308⟩,⟨Z735,(R u63 (R u45 Z2394 45) 63),Z4075,Z735⟩,⟨(R u82 Z1121 82),Z2965,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1363,Z3465,Z1363,Z1363⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1983,Z3897,(R (R Z349 u67 67) u69 69)⟩,⟨Z794,(R (R (R Z2642 u113 113) u119 119) u123 123),Z4163,Z794⟩,⟨Z1187,Z3094,Z1187,Z1187⟩,⟨Z1407,Z3560,Z1407,Z1407⟩⟩,⟨⟨Z531,(R u45 Z2065 45),Z3936,Z531⟩,⟨(R (R Z964 u67 67) u81 81),(R (R u53 Z2721 53) u61 61),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨Z1217,(R u63 Z3236 63),Z1217,Z1217⟩,⟨(R u29 Z1464 29),Z3641,(R u29 Z1464 29),(R u29 Z1464 29)⟩⟩,⟨⟨(R u29 Z621 29),Z2233,Z3979,(R u29 Z621 29)⟩,⟨(R u29 Z1037 29),(R u63 Z2823 63),(R u29 Z1037 29),(R u29 Z1037 29)⟩,⟨(R u18 Z1293 18),Z3319,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u63 Z1563 63),Z3773,(R u63 Z1563 63),(R u63 Z1563 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2400953 ok2400953)
