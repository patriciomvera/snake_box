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
private def s1689675 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 106115288719513) (lf 15772246187) (lf 12885450816)) (node (lf 7674638247921714299016) (lf 1026937276964864194) (lf 2072795) (lf 7674638247921714299016)) (node (lf 87421510402190) (lf 132505178595533) (lf 3514795) (lf 87421510402190)) (node (lf 15906349229) (lf 121510733439131) (lf 13087522846) (lf 15906349229))) (node (node (lf 13355835527) (lf 12550824107) (lf 9298226494919463764140) (lf 1876163)) (node (lf 1237015) (lf 14027399367) (lf 16980549821) (lf 1237015)) (node (lf 1859747) (lf 133605361377491) (lf 3457393) (lf 1859747)) (node (lf 62126769446929) (lf 1810641) (lf 12885426211) (lf 62126769446929))) (node (node (lf 15944059559947) (lf 139101174472877) (lf 16443662515) (lf 16242131034)) (node (lf 7895918115861830975622) (lf 120410416439435) (lf 3178789) (lf 7895918115861830975622)) (node (lf 100617059360903) (lf 1761367) (lf 3473789) (lf 100617059360903)) (node (lf 133603213631667) (lf 1612345848116297766) (lf 13087653934) (lf 133603213631667))) (node (node (lf 96217938911371) (lf 1441187618913452080) (lf 9298262528114529304756) (lf 96217938911371)) (node (lf 120409073901723) (lf 1504246261309063182) (lf 3408207) (lf 120409073901723)) (node (lf 96218878664843) (lf 66526426882073) (lf 128653061865496) (lf 96218878664843)) (node (lf 101717107957911) (lf 136904835915945) (lf 16241836086) (lf 101717107957911)))) (node (node (node (lf 1597575) (lf 136902151184553) (lf 68726792478797) (lf 119859653066816)) (node (lf 10403111059) (lf 56630687948871) (lf 1990843) (lf 10403111059)) (node (lf 10671562897) (lf 16174948557) (lf 3457383) (lf 10671562897)) (node (lf 97318524477583) (lf 1810525) (lf 10604027934) (lf 97318524477583))) (node (node (lf 7305658333200028598407) (lf 1548349) (lf 1657386792527921200) (lf 1982531)) (node (lf 100615582834835) (lf 15638077641) (lf 3162371) (lf 100615582834835)) (node (lf 1482915) (lf 8929206032956583854226) (lf 3252619) (lf 1482915)) (node (lf 132503030849705) (lf 133606435250403) (lf 14362632278) (lf 132503030849705))) (node (node (lf 918828892453732493) (lf 9298023808193998979228) (lf 1099011914909499570) (lf 1982565)) (node (lf 10330573028832560988168) (lf 1679437) (lf 3424553) (lf 10330573028832560988168)) (node (lf 8486285992611741450374) (lf 1540279456911376406) (lf 10939924496) (lf 8486285992611741450374)) (node (lf 1482805) (lf 127558852821190) (lf 15369355310) (lf 1482805))) (node (node (lf 113810124955783) (lf 106115490054320) (lf 1693419988130267192) (lf 113810124955783)) (node (lf 8043618171440365453450) (lf 114912858267791) (lf 3539279) (lf 8043618171440365453450)) (node (lf 129204361715851) (lf 14564384969) (lf 102265050841116) (lf 129204361715851)) (node (lf 101167352135846) (lf 8855486620552901755048) (lf 13087752250) (lf 101167352135846)))) (node (node (node (lf 1335443) (lf 9150449853405299277976) (lf 139104396091627) (lf 128655746220096)) (node (lf 14161240211) (lf 127007486173319) (lf 1135040162709586106) (lf 14161240211)) (node (lf 1581215) (lf 8855378520966094717072) (lf 3441003) (lf 1581215)) (node (lf 96768768688270) (lf 14832853205) (lf 131951999451166) (lf 96768768688270))) (node (node (lf 11476770955) (lf 68723839311901) (lf 132507057856689) (lf 126457662455886)) (node (lf 100615985488019) (lf 58829979623499) (lf 3547567) (lf 100615985488019)) (node (lf 1876141) (lf 7852433429) (lf 3449251) (lf 1876141)) (node (lf 132503030833297) (lf 860261) (lf 15704342563) (lf 132503030833297))) (node (node (lf 43432789811215) (lf 532511) (lf 13724918087123332661300) (lf 16242229350)) (node (lf 50029725442067) (lf 14832738507) (lf 3178821) (lf 50029725442067)) (node (lf 12416524455) (lf 118211661586583) (lf 13087408144) (lf 12416524455)) (node (lf 12685058227) (lf 1908841) (lf 138550143057966) (lf 12685058227))) (node (node (lf 7600842263877932630150) (lf 1663171) (lf 136905641238713) (lf 7600842263877932630150)) (node (lf 10478164998020038557708) (lf 113813011087502) (lf 3408215) (lf 10478164998020038557708)) (node (lf 7315267629) (lf 16711885001) (lf 138548935098396) (lf 7315267629)) (node (lf 1515577) (lf 59930565173323) (lf 12483076154) (lf 1515577)))) (node (node (node (lf 4764803079) (lf 12685107379) (lf 139104396091565) (lf 138551351017536)) (node (lf 15944596496403) (lf 8486466154191170060422) (lf 1711436585663037500) (lf 15944596496403)) (node (lf 864778000343957648) (lf 12470386349580669698066) (lf 3285391) (lf 864778000343957648)) (node (lf 62126769446959) (lf 16980353229) (lf 11678277678) (lf 62126769446959))) (node (node (lf 11476885643) (lf 139101174472891) (lf 132506990739632) (lf 131955757547606)) (node (lf 118208171532423) (lf 129206509478091) (lf 3522845) (lf 118208171532423)) (node (lf 100617059377319) (lf 16443449557) (lf 3375485) (lf 100617059377319)) (node (lf 102816619602099) (lf 1908965) (lf 16644333688) (lf 102816619602099))) (node (node (lf 87420906365063) (lf 450607) (lf 134706483601589) (lf 16913416316)) (node (lf 102815008776339) (lf 15906480269) (lf 3342661) (lf 102815008776339)) (node (lf 15637815465) (lf 118211594469526) (lf 16241524752) (lf 15637815465)) (node (lf 16443187381) (lf 66528037642281) (lf 113261912113206) (lf 16443187381))) (node (node (lf 44533509398537) (lf 1679555) (lf 136905573990584) (lf 44533509398537)) (node (lf 1288046537603203086) (lf 62127843434513) (lf 3391835) (lf 1288046537603203086)) (node (lf 11611234445) (lf 1558296054712647706) (lf 100066161770526) (lf 11611234445)) (node (lf 66524279021593) (lf 15906726091) (lf 131953878499386) (lf 66524279021593))))) (node (node (node (node (lf 1138823) (lf 136902151184567) (lf 1062978719843958954) (lf 13087801408)) (node (lf 1204243) (lf 1630279) (lf 2072763) (lf 1204243)) (node (lf 10671595665) (lf 14027448521) (lf 3359079) (lf 10671595665)) (node (lf 8707709976289488486540) (lf 14832853195) (lf 113260301500446) (lf 8707709976289488486540))) (node (node (lf 11208417415) (lf 12550824091) (lf 9298240007367613317292) (lf 15436636262)) (node (lf 47830433718291) (lf 14564270279) (lf 16980484285) (lf 47830433718291)) (node (lf 10773348927599370633250) (lf 120410953375891) (lf 3482023) (lf 10773348927599370633250)) (node (lf 106114751783085) (lf 1777873) (lf 12886237248) (lf 106114751783085))) (node (node (lf 24740957921293) (lf 9298023808194401697948) (lf 134706483585203) (lf 15436914790)) (node (lf 31337759301653) (lf 129206509461643) (lf 3227941) (lf 31337759301653)) (node (lf 127005875364007) (lf 1540279456911474758) (lf 3539325) (lf 127005875364007)) (node (lf 133602945163411) (lf 1612345848116068390) (lf 113261375242286) (lf 133602945163411))) (node (node (lf 113810124955787) (lf 12953559225) (lf 9298276040562678857908) (lf 113810124955787)) (node (lf 8043492070650799079562) (lf 1504246261309030414) (lf 3440975) (lf 8043492070650799079562)) (node (lf 129204361732267) (lf 66526426865689) (lf 16241590296) (lf 129204361732267)) (node (lf 101717107859607) (lf 136905372803273) (lf 138550679928886) (lf 101717107859607)))) (node (node (node (lf 1204363) (lf 7084382990303170461848) (lf 68727060930637) (lf 12885729344)) (node (lf 12013723795) (lf 56630687883271) (lf 1925339) (lf 12013723795)) (node (lf 1302681) (lf 132505178579089) (lf 3506535) (lf 1302681)) (node (lf 96218744414351) (lf 51133398294557) (lf 15369224222) (lf 96218744414351))) (node (node (lf 22541666230281) (lf 35738222026781) (lf 1657386792527724592) (lf 1982659)) (node (lf 100615985504407) (lf 15638143177) (lf 3350935) (lf 100615985504407)) (node (lf 1417385) (lf 1744981) (lf 3375481) (lf 1417385)) (node (lf 106114751783057) (lf 8634112179769926238370) (lf 14631067738) (lf 106114751783057))) (node (node (lf 1171471) (lf 532539) (lf 2007157) (lf 1982693)) (node (lf 14563877015) (lf 7315628109) (lf 3457321) (lf 14563877015)) (node (lf 8486322021408760414342) (lf 1540278906820018198) (lf 95667175669776) (lf 8486322021408760414342)) (node (lf 7852204085) (lf 127558852821158) (lf 128654538260526) (lf 7852204085))) (node (node (lf 113811198697607) (lf 614467) (lf 1693419988130136120) (lf 113811198697607)) (node (lf 1286173) (lf 114363102478534) (lf 3162451) (lf 1286173)) (node (lf 8633859947400709554314) (lf 16711885015) (lf 105563585773596) (lf 8633859947400709554314)) (node (lf 101167352135830) (lf 9150634525732254580904) (lf 113262180548666) (lf 101167352135830)))) (node (node (node (lf 1597587) (lf 1531963) (lf 132507057873101) (lf 131954281152576)) (node (lf 14161436819) (lf 127008023044231) (lf 2072701) (lf 14161436819)) (node (lf 1581213) (lf 1728595) (lf 3457387) (lf 1581213)) (node (lf 96768768655502) (lf 14832853197) (lf 16241639454) (lf 96768768655502))) (node (node (lf 10403045515) (lf 68723570810909) (lf 132507057660081) (lf 16242032718)) (node (lf 118208171532435) (lf 58829979639883) (lf 3383707) (lf 118208171532435)) (node (lf 1876149) (lf 14564368595) (lf 3473785) (lf 1876149)) (node (lf 132504104607913) (lf 893029) (lf 16107462768) (lf 132504104607913))) (node (node (lf 43433863553039) (lf 483383) (lf 139104933028083) (lf 16242262122)) (node (lf 50031738724379) (lf 15906480331) (lf 3227973) (lf 50031738724379)) (node (lf 11342766217) (lf 118761685926086) (lf 117657408552976) (lf 11342766217)) (node (lf 16443154611) (lf 66528037642343) (lf 102266795671606) (lf 16443154611))) (node (node (lf 1187857) (lf 1728707) (lf 136904835801273) (lf 1187857)) (node (lf 14832345243) (lf 1712209) (lf 3424599) (lf 14832345243)) (node (lf 7315234829) (lf 16711884953) (lf 10603487262) (lf 7315234829)) (node (lf 66524279119897) (lf 1630362445917470762) (lf 15369453626) (lf 66524279119897)))) (node (node (node (lf 11208302727) (lf 12685107371) (lf 132507057627309) (lf 13826023502)) (node (lf 29139004497941) (lf 5973286983) (lf 1711436585662906428) (lf 29139004497941)) (node (lf 1368227) (lf 120410953392339) (lf 3375473) (lf 1368227)) (node (lf 62125695672337) (lf 14832738461) (lf 12215148598) (lf 62125695672337))) (node (node (lf 13624369291) (lf 106115557138589) (lf 132506990543024) (lf 16242098262)) (node (lf 118209782210711) (lf 113813212455051) (lf 3359007) (lf 118209782210711)) (node (lf 127005338443943) (lf 14564368533) (lf 3391869) (lf 127005338443943)) (node (lf 100617462112403) (lf 1941733) (lf 100067235512366) (lf 100617462112403))) (node (node (lf 96216999387271) (lf 450591) (lf 139104933028053) (lf 96216999387271)) (node (lf 120407194820755) (lf 8707854109071898132620) (lf 3162443) (lf 120407194820755)) (node (lf 15637881001) (lf 1777753) (lf 86871619387416) (lf 15637881001)) (node (lf 16443220149) (lf 136905372803303) (lf 119858981978166) (lf 16443220149))) (node (node (lf 10035389073414974177288) (lf 1679561) (lf 136904768684216) (lf 10035389073414974177288)) (node (lf 10671579287) (lf 62127843418129) (lf 3473755) (lf 10671579287)) (node (lf 15906218155) (lf 1558296054712582170) (lf 102265185058846) (lf 15906218155)) (node (lf 106115288719541) (lf 15906726059) (lf 16241868858) (lf 106115288719541))))) (node (node (node (node (lf 1204359) (lf 136901614297257) (lf 1941613) (lf 113262583201856)) (node (lf 10134659219) (lf 56630151028807) (lf 1990891) (lf 10134659219)) (node (lf 12953313437) (lf 132505178595529) (lf 3408231) (lf 12953313437)) (node (lf 1433647) (lf 121510733373595) (lf 117658348077086) (lf 1433647))) (node (node (lf 13355901063) (lf 12550758555) (lf 1974385) (lf 15704342595)) (node (lf 47830836387863) (lf 15638012103) (lf 139104664527069) (lf 47830836387863)) (node (lf 1384611) (lf 133605092909203) (lf 3539313) (lf 1384611)) (node (lf 132503030849709) (lf 14765719760) (lf 1597603) (lf 132503030849709))) (node (node (lf 42333143965709) (lf 9298023808194401632412) (lf 16309313715) (lf 15704342629)) (node (lf 31337759301641) (lf 8634058124478226456770) (lf 3309861) (lf 31337759301641)) (node (lf 127005338427527) (lf 1540279456911474710) (lf 3383707) (lf 127005338427527)) (node (lf 8929043885775664726162) (lf 1612345298024710182) (lf 117659421818926) (lf 8929043885775664726162))) (node (node (lf 113811198697611) (lf 12953559217) (lf 2039929) (lf 113811198697611)) (node (lf 8043618172539944263826) (lf 1504245711217672206) (lf 3457359) (lf 8043618172539944263826)) (node (lf 102816082649227) (lf 66526426767385) (lf 86871887822876) (lf 102816082649227)) (node (lf 100617327796375) (lf 136905372803241) (lf 105565599039546) (lf 100617327796375)))) (node (node (node (lf 1335435) (lf 9150449853405433594008) (lf 68727060930605) (lf 15369502784)) (node (lf 14161207443) (lf 118211393167559) (lf 1925307) (lf 14161207443)) (node (lf 12953313425) (lf 16174948553) (lf 3539303) (lf 12953313425)) (node (lf 792729753094504590) (lf 68725718605853) (lf 126454441230366) (lf 792729753094504590))) (node (node (lf 900812294652502150) (lf 68723839311931) (lf 1657386792259289136) (lf 16644595832)) (node (lf 100615582834823) (lf 15638012041) (lf 3449251) (lf 100615582834823)) (node (lf 1482921) (lf 5973385299) (lf 3408249) (lf 1482921)) (node (lf 132504104607919) (lf 8929260084949279064226) (lf 1876131) (lf 132504104607919))) (node (node (lf 43431850270731) (lf 532535) (lf 68727597867093) (lf 16644874360)) (node (lf 1269787) (lf 7315496973) (lf 3522881) (lf 1269787)) (node (lf 89464347826477860678582280) (lf 119311441748119) (lf 102264245534736) (lf 89464347826477860678582280)) (node (lf 7852171285) (lf 127558852591782) (lf 131953073193006) (lf 7852171285))) (node (node (lf 113811198828687) (lf 680003) (lf 1693419987324829752) (lf 113811198828687)) (node (lf 10478164998020038606868) (lf 114363102478478) (lf 3277139) (lf 10478164998020038606868)) (node (lf 8633913990596238000266) (lf 136903762043081) (lf 13087506460) (lf 8633913990596238000266)) (node (lf 101167352037526) (lf 9150666052578913616040) (lf 117660227125306) (lf 101167352037526)))) (node (node (node (lf 873787397950750854) (lf 3959775259) (lf 132507057873069) (lf 16241918016)) (node (lf 7748434236364146507923) (lf 7896134315035445444742) (lf 68727329235005) (lf 7748434236364146507923)) (node (lf 1581209) (lf 50033618231379) (lf 3539307) (lf 1581209)) (node (lf 96218677297294) (lf 16980353237) (lf 136350046027806) (lf 96218677297294))) (node (node (lf 11476787339) (lf 106115557187765) (lf 132506789224625) (lf 119861129461846)) (node (lf 118209782145171) (lf 58829979607051) (lf 3522833) (lf 118209782145171)) (node (lf 1026919682631073954) (lf 14832804051) (lf 3539321) (lf 1026919682631073954)) (node (lf 8855234388183685070992) (lf 958565) (lf 1982499) (lf 8855234388183685070992))) (node (node (lf 87420906365067) (lf 483375) (lf 136905641320661) (lf 16242311280)) (node (lf 50029859659787) (lf 15906513101) (lf 3260741) (lf 50029859659787)) (node (lf 15637749927) (lf 118761685926038) (lf 126453501706256) (lf 15637749927)) (node (lf 12685090997) (lf 66527500755017) (lf 105565330604086) (lf 12685090997))) (node (node (lf 26939175854093) (lf 1859779) (lf 136905574121688) (lf 26939175854093)) (node (lf 8117414155484147122316) (lf 44535523155985) (lf 3473751) (lf 8117414155484147122316)) (node (lf 11879686315) (lf 1794139) (lf 10940039198) (lf 11879686315)) (node (lf 35737953443865) (lf 1630362445917274154) (lf 126456320278586) (lf 35737953443865)))) (node (node (node (lf 10134610055) (lf 12685107355) (lf 9298240007368016167116) (lf 14362894422)) (node (lf 954848893111279762) (lf 5973352521) (lf 1711436585126035516) (lf 954848893111279762)) (node (lf 1400995) (lf 133605092925651) (lf 3408241) (lf 1400995)) (node (lf 35737416572945) (lf 9298154428528259072156) (lf 12482723875) (lf 35737416572945))) (node (node (lf 13624500363) (lf 139101174472885) (lf 132506722107568) (lf 126458467762266)) (node (lf 118209782145159) (lf 120410282221707) (lf 3473695) (lf 118209782145159)) (node (lf 100616656707719) (lf 16443482325) (lf 3416479) (lf 100616656707719)) (node (lf 133602945179827) (lf 2007269) (lf 102266258800686) (lf 133602945179827))) (node (node (lf 96217938927759) (lf 385055) (lf 139104933028021) (lf 96217938927759)) (node (lf 102815008776331) (lf 1695823) (lf 3244363) (lf 102815008776331)) (node (lf 1400875) (lf 48934106603545) (lf 102264782405656) (lf 1400875)) (node (lf 9002857885867424759956) (lf 132506789404873) (lf 128655075131446) (lf 9002857885867424759956))) (node (node (lf 14026940559) (lf 1745097) (lf 2072819) (lf 14026940559)) (node (lf 10671579279) (lf 62127843385361) (lf 3539291) (lf 10671579279)) (node (lf 12685025453) (lf 1558295504352788506) (lf 105563719991326) (lf 12685025453)) (node (lf 136901614297269) (lf 130307900137643) (lf 136351925076026) (lf 136901614297269))))) (node (node (node (node (lf 1335431) (lf 136902151184565) (lf 68727060930667) (lf 117660629778496)) (node (lf 10403094675) (lf 56630687899719) (lf 1990875) (lf 10403094675)) (node (lf 1302685) (lf 16174948559) (lf 3424615) (lf 1302685)) (node (lf 97318524510375) (lf 990912328639266970) (lf 119857371365406) (lf 97318524510375))) (node (node (lf 13356032135) (lf 846779546229620890) (lf 1657386792527921232) (lf 16107724912)) (node (lf 47830433718279) (lf 14564335817) (lf 1139544861982818492) (lf 47830433718279)) (node (lf 1417379) (lf 8043744303020015894674) (lf 3309941) (lf 1417379)) (node (lf 106114751783081) (lf 1859683) (lf 13825761358) (lf 106114751783081))) (node (node (lf 918820095555379338) (lf 9298010295745849426076) (lf 16309182643) (lf 16108003440)) (node (lf 10330573028832560988180) (lf 8634058123378647646346) (lf 3326245) (lf 10330573028832560988180)) (node (lf 127005875298439) (lf 12617969311018801217558) (lf 86871082516496) (lf 127005875298439)) (node (lf 8929061900174174208146) (lf 128108608413863) (lf 119858445107246) (lf 8929061900174174208146))) (node (node (lf 96217938911367) (lf 12953526449) (lf 1693419988130267224) (lf 96217938911367)) (node (lf 8043618172539944263818) (lf 114912858300615) (lf 3490127) (lf 8043618172539944263818)) (node (lf 129205167055019) (lf 14564384981) (lf 10940022812) (lf 129205167055019)) (node (lf 828762948696850582) (lf 9150666052579048063144) (lf 12482797626) (lf 828762948696850582)))) (node (node (node (lf 1597579) (lf 9150449853405433495704) (lf 110016824868412175078228012) (lf 126456722931776)) (node (lf 12013756563) (lf 127008023109831) (lf 1794235) (lf 12013756563)) (node (lf 1302673) (lf 132505178546321) (lf 3359083) (lf 1302673)) (node (lf 96768768688294) (lf 68725718556701) (lf 128653464518686) (lf 96768768688294))) (node (node (lf 10403029131) (lf 68723570860061) (lf 132507057856721) (lf 117661569302606)) (node (lf 118209782161559) (lf 1663051) (lf 3482023) (lf 118209782161559)) (node (lf 1482925) (lf 5704933397) (lf 3424633) (lf 1482925)) (node (lf 132504104607917) (lf 8929278099347788546210) (lf 15436374118) (lf 132504104607917))) (node (node (lf 43431850270727) (lf 532527) (lf 68727597867061) (lf 128658296356966)) (node (lf 50029859676187) (lf 14027432139) (lf 3547567) (lf 50029859676187)) (node (lf 11879653543) (lf 119311441649815) (lf 105562780467216) (lf 11879653543)) (node (lf 12416622771) (lf 127008761233574) (lf 16241770542) (lf 12416622771))) (node (node (lf 7600770206283894702214) (lf 1630403) (lf 136905641238745) (lf 7600770206283894702214)) (node (lf 10478164998020038606860) (lf 114363102445710) (lf 3359063) (lf 10478164998020038606860)) (node (lf 1417261) (lf 16711885013) (lf 16241623068) (lf 1417261)) (node (lf 100617260679318) (lf 1925227) (lf 119859250413626) (lf 100617260679318)))) (node (node (node (lf 1105927) (lf 103916399648939) (lf 139104396091597) (lf 136352327729216)) (node (lf 1220629) (lf 8486430125394151096454) (lf 1711436585663037532) (lf 1220629)) (node (lf 1581201) (lf 50033618214931) (lf 3244397) (lf 1581201)) (node (lf 1450033) (lf 14832803997) (lf 138549069316126) (lf 1450033))) (node (node (lf 13624270987) (lf 106115557187757) (lf 132506990739664) (lf 128657222615126)) (node (lf 100615985488007) (lf 99740291179273090748661770) (lf 3522841) (lf 100615985488007)) (node (lf 1368103) (lf 16443416787) (lf 3187075) (lf 1368103)) (node (lf 8855301943827363070096) (lf 1876195) (lf 1982627) (lf 8855301943827363070096))) (node (node (lf 96216999387275) (lf 483359) (lf 136905641320629) (lf 16644980856)) (node (lf 87421711769739) (lf 15906611405) (lf 3293509) (lf 87421711769739)) (node (lf 12416589993) (lf 118761685827734) (lf 128652524994576) (lf 12416589993)) (node (lf 12416622741) (lf 66527500754985) (lf 13087719478) (lf 12416622741))) (node (node (lf 44533509398541) (lf 11953940565911115726914) (lf 136905574121656) (lf 44533509398541)) (node (lf 1302559) (lf 44535523123217) (lf 3359067) (lf 1302559)) (node (lf 12684992683) (lf 1558296054712647754) (lf 95668115193886) (lf 12684992683)) (node (lf 66524816023577) (lf 1630361895557480490) (lf 128655343566906) (lf 66524816023577)))) (node (node (node (lf 11208351879) (lf 102816351084699) (lf 8855504637150434525356) (lf 14631329882)) (node (lf 954862087519273109) (lf 7047094345) (lf 16980549853) (lf 954862087519273109)) (node (lf 1466531) (lf 118211795902611) (lf 3441009) (lf 1466531)) (node (lf 62125695639569) (lf 1810649) (lf 12483584058) (lf 62125695639569))) (node (node (lf 7453250302387237781643) (lf 106115557073053) (lf 16443662547) (lf 128657491050586)) (node (lf 6715326495144419672198) (lf 129207314800843) (lf 3522847) (lf 6715326495144419672198)) (node (lf 127005875314855) (lf 9003002018649834406036) (lf 3441021) (lf 127005875314855)) (node (lf 102816619585683) (lf 1892455) (lf 105564793733166) (lf 102816619585683))) (node (node (lf 113811198713999) (lf 1581121) (lf 136905641074869) (lf 113811198713999)) (node (lf 120407194820747) (lf 1504246261309063238) (lf 3359055) (lf 120407194820747)) (node (lf 102816082665643) (lf 48934106505241) (lf 105563317338136) (lf 102816082665643)) (node (lf 101717107957927) (lf 136904835915977) (lf 131953610063926) (lf 101717107957927))) (node (node (lf 14027202705) (lf 1745101) (lf 2072811) (lf 14027202705)) (node (lf 10671546511) (lf 14027448525) (lf 3318163) (lf 10671546511)) (node (lf 15906250925) (lf 14832853203) (lf 10603749406) (lf 15906250925)) (node (lf 106115288719529) (lf 15772442795) (lf 138550948364346) (lf 106115288719529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196e17882a105d9 0x12ea32ec5450a05 0x12c4266465f8a8a 0x1986298852e899b) (w 0x198e29785310a3d 0x9342dd4665885a 0xf4c2334667849e 0x19ae32e852a8cd3)) (q (w 0x146a284c4af0a11 0x12c425f466d8a8a 0x134c29485168963 0x652207c277081e) (w 0x199433444bf82ce 0x145e12a85be89a7 0x1996125824d0ba5 0x19be127824b0b79))) (q (q (w 0xfaa338c0bb0201 0x10e2339c2a5078e 0xb233ac43d05aa 0x19b4281401b8036) (w 0xf4c1e18427005b 0x198c2144503880e 0x19de20383d308da 0xa8414b83010501)) (q (w 0x19ee0a183ca8cf3 0x16a630e85a90029 0x17662dd806d0bb1 0x175c2cd80610029) (w 0x12cc29c45bb8b76 0x139629184e48c3b 0x12ea273c50109cd 0x94c2bd44bb8c3a)))) (q (q (q (w 0x18762a284f68a03 0x16ae30f85ab0029 0x5230fc61d0a71 0x522d1c6030b46) (w 0x13622cfc5e90b3e 0x19f626382770956 0xe661cc83950501 0x39233fc143031d)) (q (w 0xa02072c0e70016 0x183430280e785fe 0x16b62d680148d03 0x13ba279c53109e5) (w 0x95c2be46838a8a 0x166c00a46858496 0x13cc271459b8bae 0x1a260a181ee8d0f))) (q (q (w 0x4d2345c53d0a75 0x37c304468d82aa 0xc4c04883790b46 0x1a460d181348d1f) (w 0x131a349c4d104ed 0xd22255c1230956 0x114c23c44c789de 0x1a460d3869089df)) (q (w 0x11ec1de84570d19 0x7ba346c11b08f2 0x16aa34ac11b023e 0x16ae07080dd01b2) (w 0x37434bc0610201 0x9bc13983588d33 0x96612c85be8d37 0x1a7630285d500da))))) (q (q (q (q (w 0x1a74127824d0bb1 0x1a7603681008bb3 0x137a34fc1ad04d1 0x14f427c46a18a8a) (w 0x12f2351c4f109f3 0x142427a44bd89ca 0xa62352c3490786 0x7440f446a784de)) (q (w 0x15dc12b85bc8d53 0x97412a857a8b7b 0x1a1c17145bd8b7a 0x1ab60a183cc8d57) (w 0xf4357c1430329 0x19417782ed0532 0x8b411585708d63 0x8b624485928457))) (q (q (w 0x15da2b8c4890c29 0x16fa359c57d049e 0x1ace359825104ba 0x1ad61378275079d) (w 0x69421d817b031d 0x121430a46b7860e 0x1aee1e983c28d73 0x10b235ec58d0b22)) (q (w 0xf4c35e802d805a 0x5235ec58d0b22 0x522ccc5990b82 0xd2234ac69b0d2a) (w 0x1aae30386050d56 0x169e30d85a70029 0x64230dc6bd0b29 0x1afe03286bd82ca)))) (q (q (q (w 0xfaa0a4c11b0291 0x1b0621d84390552 0x1b0e0e98441038d 0x1b1609c81a70325) (w 0x1b1e1dc83bd08ed 0xa9e15382ab0879 0x108a257c4af0a41 0x143a211c3bb05aa)) (q (w 0x198c23645218a8a 0xbba364c4270cc7 0x4b410642918522 0x19b4287420d841e) (w 0x143e2028438841f 0x83e215820f07e9 0x14bc24d84ad0a7d 0x12b61dd842087eb))) (q (q (w 0x125c297c68b0a59 0x12a629b84a88d97 0x130609180010982 0x1472366c2a10d4d) (w 0x9417746cf8d16 0xbc436682ec8da3 0x1b4e0ba816c8d9b 0x40236ac3050501)) (q (w 0xedc1d646d78142 0x19b426f43ad8242 0x198e331842c89bf 0x144a336c1ad0b21) (w 0x5f40c845138a46 0x53c0c846d982ee 0x1b7601c81948db7 0x10da20fc433083d)))))) (q (q (q (q (q (w 0x14dc27543dd87ba 0x14dc26d443389a2 0x13ae18383a489b7 0x27a29bc4070939) (w 0x27e04a81d70676 0xd5414683670501 0xa341ab41d786b2 0xb9c1ab433b86d2)) (q (w 0xa041998335074a 0x181219dc33b03ae 0x101c21546df85de 0x141e29885068dc3) (w 0x1b8e0a4815103d5 0x181430183030d01 0x1b9601982ec8d03 0xd62373c3930501))) (q (q (w 0xbb2374c023004e 0x5641f546eb80da 0x1852376c4370876 0xda414046ef88fa) (w 0xc1c21d436986ce 0x1bce1b882808de3 0x11d423d81d908c1 0x1b9e1c886e68deb)) (q (w 0x11aa37bc6ef0c31 0x15c42f246f986c2 0x11e40ad83e88ae3 0x56423d46fb88ea) (w 0x6540b081b702ae 0x5a40ca46fd8326 0x39e18180e68dff 0xbaa181c06d05e1)))) (q (q (q (w 0x1b8c0f74701860e 0x12cc29c849c8dc7 0x425484d08967 0x49400a400184ee) (w 0x12a61868280824b 0x48a268c1c103dd 0xedc1d5467d8cfa 0x1c0e15182948757)) (q (w 0x11e2382c2bf05d5 0x1a42383c47502b6 0x6ec0f5470983f6 0x1a4634887090e17) (w 0xf3615482a10799 0x13da210c2d70841 0x2259c3770966 0x1bca000c317062a))) (q (q (w 0xc24254431786de 0x12a6067837a86df 0x5fc21044f78566 0xca2210c43d086e) (w 0xd62379c48b090a 0x1b6c0ca4709851e 0x1b9601d86e48db7 0x9da263c545098d)) (q (w 0x10bc23a44d989b2 0xd4c01283548a8b 0xbb401082ea8e1b 0x14f429d849c8e1f) (w 0x1c3414b83528a77 0xbac38782988a7b 0x1c3e1b583a48533 0x16f433781110b7d))))) (q (q (q (q (w 0x7ac01181488e23 0xb541d2471383d2 0xcdc37d42d785ae 0x15162a283a48e2b) (w 0xf8438bc13f0795 0x109c36784968e33 0x1c761ed84748e37 0xfa238fc20303d9)) (q (w 0x135c13b472182aa 0x5c60b8840e89af 0x9da207c36b0a79 0xd9c29e44338866) (w 0x1c9614482de8e47 0x1aca393c28f06a5 0x80c23c46b3822e 0xeb613a83ac8e53))) (q (q (w 0xeaa00dc1530035 0x47c0e341538242 0xc9e1398326838f 0xeba1d5c3bd08c1) (w 0x9bc14a43af8242 0x71608f81c4852b 0x5b2194c2730651 0x4740b5416d823a)) (q (w 0x52e08d814a82d7 0xa5a230c3b90ce5 0xef4231429784de 0xb1e13882c688c7) (w 0xf9a162c2710589 0xee41f443e78772 0xfb61dc83ec87d3 0xfaa20ec3bb0839)))) (q (q (q (w 0x47c36143eb8772 0x1b0e08e86d28ce7 0x1bca369c26f0e05 0x9ac15b46f384e6) (w 0xade1da845084d7 0x107a18cc26d0631 0x18437f441f8776 0x19e6137867888a3)) (q (w 0x1ac2348c0110d21 0x1a6c0eb46b1801e 0x6136800083af 0x1bf219dc69b0675) (w 0x130c09146fd80c2 0x48e26281228987 0x532262c4cb0299 0x135413b414d8992))) (q (q (w 0x536298814c84ef 0x12d2262c5230989 0x133c25b44b5899e 0x12e626784b8896f) (w 0x9da261c5290985 0x13fc26b42778a32 0x46e08d80148993 0x52094c1290029)) (q (w 0x47400a41218242 0x47e08f8014823b 0x52093c1270029 0x16bc00a44cb8aea) (w 0x13562db8014899f 0x5226bc5b30029 0x16e400a44ff8ace 0x562a480148a33))))))) (q (q (q (q (q (q (w 0x4d2003c0070269 0x4409a400d801a 0x4d62d281348023 0x54a291c6210b59) (w 0xedc1d7452984ea 0x11860aa8460875f 0x4d2090c2750241 0xb5420f41358c42)) (q (w 0x132e2c084ca883f 0x1352267c623099d 0x189c26b44d58c56 0x13fe2b684fe89af) (w 0x5228cc62d0a31 0xc35840158aa2 0x1526066868e8a63 0x13822a8c2b30e49))) (q (q (w 0xfac21e456789f2 0x1bb4256817f0256 0x15d624487108adb 0x16960068007023d) (w 0xf561ea83d70cf9 0xf5e002808d0dc5 0xbbc1758037058d 0x16be08786b28b5b)) (q (w 0x10dc21e817f0959 0x12ce1c684b28b67 0x12742dbc61f06f5 0x16e6117838d01a6) (w 0x187e08882570aed 0x16fa310c4550e39 0x13da30fc61f0496 0x2341934623871a)))) (q (q (q (w 0x18b636784988c4f 0x3400880070b31 0x1a3e00280e88b33 0x1ac60e180b103d5) (w 0xd62359c3db0841 0x1b3c21346ff8526 0x1c962b383768e07 0xb922bac5750b9d)) (q (w 0x1a9c177472b89ca 0xb7a396c0370006 0x10ea397c42709be 0x7c08d4731882a) (w 0xfd61fa846a8e67 0x102e206840b0cf9 0x1036067838d06f1 0xc622ccc5c90b31))) (q (q (w 0xc4c1a944338866 0x23419445c98506 0xc6233ec35706a6 0x2f437f431989da) (w 0x10b4165817089db 0xf2a0b8c3d3084e 0xd5a165c3cf054a 0x23c0f542938526)) (q (w 0x1cd624485ce8dff 0x1cde13e82a10cf9 0xb8239cc1c103d1 0x80c13444bd897a) (w 0x7b40e781c68e77 0xf8c140473d83de 0xa4e05e82928e7f 0x1d0622e81fd08ed))))) (q (q (q (q (w 0x11e23a1c1bf03dd 0x4b41d5474583fa 0xbcc21e474787d2 0x1d1622b87448e93) (w 0x1c4a3a5c23704d1 0x5641f4474d8382 0xf2614783c88e9f 0x1d4617582a30531)) (q (w 0x136e34984db04d5 0x1a4e13e828d0cf9 0xada3a9c03505d9 0xbb215bc4c90a4e) (w 0x2d41aa45278586 0xb4c21b4755864a 0x1b5618086d48eaf 0x16ca3acc1e10891))) (q (q (w 0xabc178475b8eae 0x16b415285b28ebb 0xc1413d8487090a 0x1d8614183488ebf) (w 0x1c9a3b1c3330651 0x1c9e1478357011a 0xdde1bb86a30695 0xeaa3b2c2ff062d)) (q (w 0x1da623b87678672 0x16f2269c3d309a5 0x113420547358e6a 0x7e4236476b889e) (w 0x34c1bc43d987b2 0x1dbe119849a8edb 0x1dc6011808d0235 0xa023b9c6a105c5)))) (q (q (q (w 0xe5e1d2839b072e 0x6421cdc3f9086d 0x52c0ca4775834a 0x1b0c0ca47778db6) (w 0xfec21d46c38326 0x1b41774779831e 0x189e19986268ef7 0xd0a3bec2cf058d)) (q (w 0x166a351c37d0d46 0xf0a3bfc0dd01b2 0xf4c335c46d0cd6 0x63a3c1c1f70f03) (w 0x12242f0413b8276 0x1e1e09b81948f0b 0x15923c4c4870b25 0x1d1c37d478b845e))) (q (q (w 0x130c26e46fb8dea 0xd4c3b883568987 0x22c00e811e89bb 0x4ac0d286c08e8f) (w 0x1e363b183568ee3 0xbba3c7c08b023d 0x1e46181877d8efa 0xd543c9c2a3052d)) (q (w 0x66c091479586b2 0x1e5e0a086c28337 0x6523ccc14303d9 0xc0a3cdc11d0236) (w 0xbb23cec26f04e2 0x19e633c86ed05a6 0x7bc0f681fb038d 0x112c31684288ddb)))))) (q (q (q (q (q (w 0x18b623d847907a2 0x100a3cfc6c70c99 0x13121d6c485075a 0xa941ab44038056) (w 0x843c944c58556 0xf3a3c9c35906aa 0x16a23d0c01f0042 0x1e3a3d1c0b70162)) (q (w 0x1e960f681e9016e 0xbba297c52f0931 0x1e9e18285b3054a 0x1b32182c3050d4d) (w 0x1a9a3d4c0030586 0xa8c35347ab854a 0x1ebe22484908f5b 0x13023d8c2250329))) (q (q (w 0x3b23d9c0410086 0x10b2068c0d10132 0x9642ea47b585f2 0x3cc1ce42598cce) (w 0x4542f240f3874a 0x1c26a46678aba 0x1a3dbc64b001a 0x16923dcc1a70346)) (q (w 0x63a3ddc1a70346 0x4d40068007023a 0x1ef600680070236 0x17cc00680070b3d) (w 0x1ef609a87bc8f7f 0xb82280c5010af1 0x17ea2b3c37b0ace 0x1f062fb8579890a)))) (q (q (q (w 0x6440c780330e65 0x1f0e12d87848e67 0x95c2e947c5845a 0x443df425b84b6) (w 0x89c24481c48f8f 0x1f2612d8500838b 0xca23dec0110f79 0x132a1c0c381066a)) (q (w 0x1f2e2c58007001a 0xacc37084df05c1 0x8b42bd47cd85f2 0x162c00887ca845b) (w 0xacc2db85368f97 0x14be29784688b6f 0x1f3e08a86850459 0x1c00680110b45))) (q (q (w 0x1a142b847d18c1a 0x1f3e3e78251022a 0x1f4e0c781df044d 0x14be20383d30a5d) (w 0x12b23eac0670b45 0x1f5e21c843d05aa 0x1f523ecc1c30c29 0x19c08e47d580c2)) (q (w 0x6940c7819302c2 0x1f3e08587ce8fb7 0x1f7600f806d0291 0x1f7e06c80dd0b45) (w 0x16fc3ef82550bc9 0x17920a3c143028e 0x17540a282530fbe 0x17920a2c14704b2))))) (q (q (q (q (w 0x70c1d741478a2e 0x16fc3ea83cf03de 0x180c12982550baa 0x16fe16582948a2f) (w 0x63a3efc6b90c21 0x1b0a3f0c15702a2 0x17ea3f1c19502c6 0x6843e647e58386)) (q (w 0x1fa620c87708fcf 0x174a3f5c0670201 0x5440c647ed8f0a 0x5040ca47ef82ae) (w 0x4c420a86c08fe3 0x18ae244862a8fe7 0x42276c4ed0f25 0x64a3fac0d90be6))) (q (q (w 0x4440a247f780ce 0x23c0f787f98dc6 0x8423fdc0bb0d2a 0x54408887fd86d6) (w 0x1ffe09780bb03de 0x75c1d182b90dd5 0x44405d83550c1a 0x50c14b87ff02da)) (q (w 0xd641aa82a30ff6 0x1a5404781ef0122 0x5b23fdc0bb0f9e 0x1fec12587ff0af2) (w 0x2441aa808f0f9e 0x19e23fdc0bb0d2a 0x17e433cc1d706ce 0x1fd40fe85fd0f06)))) (q (q (q (w 0x92c2f9855d0bea 0xd6c0a881370f9e 0x7bc0a182970506 0xd641aa82a3011e) (w 0xa5a3c1c0bb0122 0xd641aa82a30cf2 0x19e43c086128cf3 0x18343e881fd0c2e)) (q (w 0x4dc0f887830c1e 0xa0c1aa835b02a2 0x7bc0a1809106b2 0x19e605d8267011e) (w 0x99c33c812f0ff9 0x7bc0a887cf0322 0x1a540488355011e 0x1fe233cc0bb0ff6))) (q (q (w 0x23c0f786790cde 0x1c233cc0bb0d2a 0x1f723c0c7930286 0x3f433c47098e12) (w 0x19bc0a286e28cf3 0xacc2dc46e38176 0x1bcc23e86110c32 0xe8c1cf82db080a)) (q (w 0xca41b483330ad6 0x183405d869b0666 0x11f407947838c12 0x1fd60fe87d08fbb) (w 0x9f415087dd0651 0xa861ab829704f6 0x2c30285e50f06 0x37c01780d70076)))))))) (q (q (q (q (q (q (q (w 0x1b8c0a187950cf2 0xa823c1c0bb03be 0x1b8c0a187950016 0x19e406f80bb03be) (w 0xacc11884b28543 0x1bcc23e85f70bfe 0xe7c1b482db080a 0xa8419983290746)) (q (w 0x17cc2b485ef0bd6 0x1e5418987830496 0x35c01d800b0d36 0x2ec33c80df005e) (w 0xbe0ef86e30286 0x4c4108871501cd 0xc1c1aa81b7025e 0x196c399807f0746))) (q (q (w 0x1b8c0a1802f0dca 0xe4005869b0f9e 0x2ec33c80330076 0xbe08881df02a2) (w 0x4440a3c66f028d 0xe401781950543 0x1bd2017c6790066 0x13141d28475093e)) (q (w 0x1ff41ab82970e6e 0x13141f542db8422 0x19be1b7843c8967 0x1b43c983250bf5) (w 0x19c405d80610d2a 0x1f940f74679805e 0x1a5433c80bb0286 0x2ec017867100c2)))) (q (q (q (w 0xf2c1ff816c8cf3 0x4ac0ab815b0276 0x50c0f781cf0422 0xe2c1c681708277) (w 0xb8c1bc82b3050a 0x1a8430e84af05c2 0xf4c236852b0a66 0x12cc337861305f2)) (q (w 0x7bc06981510312 0xc4c19180930c12 0x185c09d87930c1e 0x7c41ad836706d6) (w 0x184025869b0f9e 0x181430586010c1a 0x19c402e854f00da 0x2ec08381110ad6))) (q (q (w 0x1d5430a413b8496 0x19e412581110276 0xbc33880610d2a 0x7ba017c2a10176) (w 0x51c1088141039e 0x2ec088813b8f9e 0x1fdc0a34171805e 0xa860ff815702a2)) (q (w 0x1f420b8c02f02e2 0x19c3f187bf0496 0x80c0fe81470282 0xc00282a102e2) (w 0x1b74080402f805e 0x94c2ea417180c2 0x4441b3c6650bca 0x11f42fd4379805e))))) (q (q (q (q (w 0x13240cd438b8bfe 0x17403080148337 0x4342d1467980ce 0x562cd8015049a) (w 0x82c0e781d5044d 0x166e3f7819104ce 0x2ec07d801502ca 0x19e41bc87cf0172)) (q (w 0x1ba4013878c8dbb 0x38424481950dc7 0x5411286f58202 0x19e436e810101ba) (w 0x87c0ca401586f2 0x5434a814103de 0x19e436e810101ba 0x75416d401586f2))) (q (q (w 0xc7c192832304c6 0x50c0c58781044e 0x140df81ef02a2 0x27c1aa42db8016) (w 0x1742448558813f 0x5406c80b30202 0x2e43f5401586f2 0x1f3c110809e8173)) (q (w 0x59405c811d0166 0x44410646dd86f2 0x82a39bc7cf0e2b 0x1cdc088836b0e0e) (w 0xde424187cf0756 0x184412685dc8e0f 0xbe4203872e8bbb 0x182430c86130566)))) (q (q (q (w 0x178c3f385de8e5f 0x1774397824d0bb6 0x131414182970e3a 0xdac23a835707a2) (w 0x76402582070bb2 0x176639584fa898b 0x120c38384c50e29 0x123c0b380150f9e)) (q (w 0x7bc03680b306f2 0x24c05981010316 0x47436e8325063e 0x59e1bc81650172) (w 0x9342eb80bb0d29 0x59c00981110b46 0x2e61bc81650172 0x1a542d1824d0efd))) (q (q (w 0x89405c416781b2 0x16ea05cc10706f2 0x61403387d5049a 0x184338859a8317) (w 0x1bd40b3431f81ba 0x73c0ea822701f6 0xc7c0c587ef0416 0x59e3e783790172)) (q (w 0x2ec34a80670fe1 0xde405c831f02ce 0x5040c641678f9e 0x62e05d869500ce) (w 0x3f411381cf0389 0x99c131818b0322 0xde405c831f02ce 0x1e043a141678f9e)))))) (q (q (q (q (q (w 0xdac106418b800a 0x5403983550316 0x40403680b9063e 0x59c059837901b2) (w 0x9220c5c7cf0222 0x82c16d8131020e 0x89c24181d50fc2 0x1b4088818b0126)) (q (w 0x59c06c80b30202 0x1f3c00a80730172 0x11cc1e4401586f2 0x43c03840738e4e) (w 0x524080807180e6 0xebc002800b01b2 0x84434d8489091a 0xf1c23a407382a2))) (q (q (w 0xca419b833306ae 0x2e43fe83548173 0x874080801f0292 0x5441088489091e) (w 0x59e37186948173 0x1cc05c822701ba 0x9640ef80bb0f9e 0xde4244848f002a)) (q (w 0x37406c816680e7 0x122403981d5044e 0x77c05d8379091e 0x1a52039c01504b2) (w 0x15605d805500b2 0x1e4c3fe815b0795 0x56c108405986aa 0xa5c18883cb0e3a)))) (q (q (q (w 0xccc19a8357074a 0xca413e827f066e 0x166001806300b2 0x1a4010878d09d9) (w 0x123c1d780590d2a 0x73c268869b091a 0x1cc3a1805503de 0x9641bc87cf0176)) (q (w 0x88c3384055802a 0x2ec0f7837900aa 0x156039801504b2 0x16601a80210d29) (w 0x87c34a86e903dd 0xd6402c867101ba 0x40c3c040598176 0x27c08081510e12))) (q (q (w 0x2c06c81bf0e86 0x16605d8059000a 0x5ac09780710421 0x4040a8848d075e) (w 0x6fc3a1832507ae 0x1a6c002800b01b2 0x96402a80590176 0x1663e78379002a)) (q (w 0x1a5400f822103dd 0x15405d8101006a 0x1641bc801504b2 0x561bc8055044a) (w 0x1561ab80210201 0x5202cc72505c9 0x12340b540158222 0x17641bd4069844e))))) (q (q (q (q (w 0xacc17c820e80e3 0x1784126861480e7 0x9ec13e839c813f 0x40e17c86128173) (w 0x59e00e80230325 0x11dc23c82ab0e41 0x9f4390847a82d7 0x62e0b583ab0672)) (q (w 0x5b20e2c18703d1 0x4ac3f08193006a 0x10a2105c15702a2 0x8e4134420d87a6) (w 0x8761678280841f 0x129a110c36f0749 0x164a12cc3990a8a 0x8f434f42db88fa))) (q (q (w 0x14040fd85bd0d0a 0xacc1bd431f8af6 0xc3e1878280864b 0x8a4251849d0b2d) (w 0x1ac3c74339880a 0x64c0f481ed00ca 0x1404101814306f3 0x160c10985810d0a)) (q (w 0xe6612a85770566 0xa643a880b90749 0x112405a845501ce 0x19426581c3012a) (w 0x1a9a04ac58b0b02 0x1b6432d868d06d6 0x25c189809505e2 0x12e430e80ed0eda)))) (q (q (q (w 0x39406985430a72 0x504075821306ea 0x14dc3788590812b 0x160c1bc80950672) (w 0xe3411782af0566 0x54c24983750922 0x84c2de858107de 0x256342820304d2)) (q (w 0x126c22583a308f1 0x18742c885390876 0x16e41bd8405080e 0x8bc3428203012a) (w 0x164a04ac38d01a6 0x1414b409788aa 0x1e2a072c3290cfa 0xafc17640f581ea))) (q (q (w 0x90c09782448673 0x161c245858e8487 0x45c3424245880e 0x16b42c182f90a8e) (w 0xbcc1f4827b054a 0x16442c78407084e 0xe5c2b2439d87a2 0x162c2c082b30b72)) (q (w 0xe5e203842705e6 0x12242bd83990b71 0x12142c784870b0e 0x151c02f86d88733) (w 0x15f40cc81a10aee 0x160c1cc8565047e 0x12242bd817d072e 0x163c20384870b0e))))))) (q (q (q (q (q (q (w 0xf7c2a084af090a 0x12642a084af073a 0x8a42c884070c5a 0x12242bd812b07a2) (w 0x17e242858f090e 0x115402f836f0875 0x604225858b0b02 0x11bc250859702fa)) (q (w 0x80c3a5405f88e2 0x66610181e882fb 0xe5e2fe83610ab9 0x17521ccc02709b9) (w 0x84c3e4824b0222 0x80c23d425384a6 0x2dc0a08028873b 0x24c0e3402980ce))) (q (q (w 0x19ca1e3c1d30886 0x1ac430a43c98426 0x92c0f583c907af 0x7940ca43c98d0a) (w 0x2c42d1816107bf 0x110e1258685016e 0xe9411082a90e41 0xf0c14486de8947)) (q (w 0xe8424d85390cba 0x186411784a30712 0x180c306845308aa 0x112c34281070ad6) (w 0x92c307813707a2 0xcf424f83aa898b 0x10d40c844d188f2 0xe92276c2a907d2)))) (q (q (q (w 0x1eac26284ed09a2 0x58422181e90286 0x2c42d180ff0fa2 0x11e423d83c9016e) (w 0xf2612586850c0e 0x92c1e487450c29 0xf9437e87a48793 0x180c23d83c90272)) (q (w 0xf261258685021e 0x2dc2d187db0df9 0x1f4430184438162 0x168a262c20503fa) (w 0xa94156802902e2 0x40404787db07d2 0x1f4430184c503de 0x7ba014c20503fa))) (q (q (w 0x1f5407f81718fb2 0x1a140878029055b 0x1f8a014c3c90496 0xa41ed86fd055a) (w 0x1f44342810f0426 0xf24102824b03fa 0x9f413f83108053 0x1852188c3a5055b)) (q (w 0x110c0f744c58496 0xa423a84c50882 0x1f44342810f0c06 0x92c1e4820503fa) (w 0x1a0415786ea8053 0x101c2db85b90c0a 0x182430880d3071a 0x92c22a8487090a))))) (q (q (q (q (w 0x184c30a822f0d0a 0x1dca221c24b0c32 0x64414485390096 0x10140bd86050932) (w 0x10f421c82f3060e 0x18641178443034a 0x112c125860f0c0e 0x110c22986148887)) (q (w 0x1812268c24b08e2 0x92c37745018606 0xaa418383e88a8b 0xcfa2bbc06d05de) (w 0x58408d8091010e 0x128c02584ed0202 0x21e17983a105c6 0x3bc0e68045056d))) (q (q (w 0x182c30080cd01da 0x10ec081459b8712 0x404025818905c6 0x126c24e84050b36) (w 0x1a2c04383a50712 0x142c28284b909ce 0x181414483c30a1a 0x151430c822f0aee)) (q (w 0x134423a83d10f56 0x185c30386030c1a 0x43c2a781070ad6 0x92c30781370d0a) (w 0x36c06f811a810f 0x78c0a080868207 0x7f43e880290286 0xd7c30b83c9040a)))) (q (q (q (w 0xd6c303836106ba 0xa6125855f04a6 0x9f40db84eb052d 0xe040e38329025e) (w 0xe40878733088e 0x1f5434a867101be 0x24c09c81430282 0xd5c1aa81eb03da)) (q (w 0x180c01480bb005e 0x92c109835b0d0a 0x74c0f4402984a6 0xd7634a85a8805f) (w 0xd5438680b50995 0x50405e86ec89a3 0x134419083230996 0xc8e12b85928643))) (q (q (w 0xaf61c982bd070d 0x103a1c9c2570f11 0xb9c01e80370d5e 0xa041c883a5070e) (w 0xe741a982bd054a 0x50c1bf84a2857b 0xaf418d83c703d2 0x80c2c585810642)) (q (w 0x30215ec39d0e52 0xc6e04682e78282 0xc861a982a50a79 0xe4601481110725) (w 0x9a21c9c1110051 0x63a251c1a30482 0xa6c1714035806a 0x1c6c0cf80750816)))))) (q (q (q (q (q (w 0x9aa03ac2f90f6a 0x10b4203819f0986 0x101c316426b8e36 0x9ac14e807709b6) (w 0x14e4350835b00ea 0x1d624d8541095e 0x60421d809706dd 0x6b434f81db048e)) (q (w 0x26c19780750b22 0xdec02280410086 0x187407780ed0eda 0x126c2a185390972) (w 0x84c249838d045e 0x15fc2b9858b0b02 0x95c2b280d30b12 0x71a020c3d10896))) (q (q (w 0x10e0f681e90116 0x10c09c84a30f95 0x1042cb845308ba 0x156c1ad8729073a) (w 0x45c2a381130b0e 0xa410982530722 0x129a020c39304ae 0xb6a03ac3a5083e)) (q (w 0xc74224407784ae 0x7740a1809d0a52 0x1d540de848503d2 0xd842c2835b0b26) (w 0xbb204bc55b0b2a 0xc74157806501ce 0x16dc22485b90b06 0x12142c78529080e)))) (q (q (q (w 0x16142c585810b26 0xe34117859506c2 0x9ae12b80d30b2e 0xb5c25684850b25) (w 0x46c13585910d82 0x7a405e80b50286 0x25c13281d103d6 0xd6c03b858b0b02)) (q (w 0x16142c381130aca 0x156c020859506c2 0x94c01483910726 0x25e097812d04ae) (w 0x3bc3b680450865 0x14e425c861d01a2 0x25c225849b0a86 0xd8c1b285890afe))) (q (q (w 0x1dc2cb822f071a 0x1042ad859506c2 0x45c2a3858701a6 0xa41c881130aca) (w 0x1db2022c2570726 0x187413b80d10632 0x150c29c82b10972 0x163c20385370b72)) (q (w 0x16242bf8593090a 0x25e117838d04ae 0x16541b1836506c2 0x1b02068c2570b2e) (w 0x5dc0c0818f0286 0x6b434f82470256 0x1dc02280d10b22 0x15942ad858b0082))))) (q (q (q (q (w 0xa410982530226 0xe4412b83930b0e 0x1adc0b0806e8083 0xa4c0a18193031e) (w 0x46c0328582808b 0x63c1598755003e 0x163c24885b90322 0x1dc43f9840502f6)) (q (w 0x165c0688591008a 0x45c2c5858106b6 0x99c2c381130aca 0x16140fd81ff0f96) (w 0x104101859506c2 0xa41c883930ab6 0xa6109825704a6 0x187416f85c906f9))) (q (q (w 0x1dc01440418d42 0x4442de40298726 0x84c0148147008b 0xa203bc10b0053) (w 0x92c12b857d022a 0x8ec3e5402980ee 0xd40c94077847e 0x34c15986a2806b)) (q (w 0x121c22485870626 0xa642c182890b26 0x10ec2b2846f05a6 0xd6c0d681130cea) (w 0x162c18b830906e2 0x16040a9836b0b0a 0x346342858d0b1e 0x59408080b30f35)))) (q (q (q (w 0xd72069c1950f62 0x2ec33880dd01b2 0x1eac27682ee82a7 0x9de13d87a684d7) (w 0x59409280b30201 0x54c3bb814b044a 0x1e74036849101a6 0xc7436c817f094e)) (q (w 0x4440eb8337036e 0xc1c17f83a101ce 0x1b403f879d0682 0x9ec163865a8167) (w 0xd4c152847a81a7 0x1ef40af87d2824b 0x52e13481ff03f6 0x46a0ebc0610d79))) (q (q (w 0x89606e80d90c56 0x1e742d342938202 0x9d41d742998236 0xa761a686268537) (w 0xe0212dc7c304b5 0xee439042ff8122 0xcbe05d87a28633 0x1fa21a6c0110b49)) (q (w 0xdb4092435d8262 0xade1da82b6824b 0x102a0b5c6c702d5 0xecc3b543638766) (w 0xe061d883d486e3 0x1a4a1a6c1350699 0x4c43b8436d86da 0xe4e03687908723))))))))) (q (q (q (q (q (q (q (q (w 0xb1a135c6db04d5 0x1f1a1c2c03b070a 0x50439e43af8be6 0xe3c1b143b18f92) (w 0xf5602586d68767 0x1662205c0030d1d 0x10ec1dc81810f7a 0x8f4134441f887a)) (q (w 0x5ec0b6443383f6 0x6441fe803d0987 0x130a1fec06d0dd6 0x161a261c18f006a) (w 0x7ec13444d1890e 0x162c03b87bd09b7 0x9a4354824689cf 0x7fc0fd87bc8a0b))) (q (q (w 0x150e18b87288a17 0x9f438280b90441 0x1bc1fd81908aef 0x11841f582ab0aee) (w 0x104c26580130a86 0x9a4123812d03b6 0x142c28281430282 0x10f421d84150b16)) (q (w 0x95c10985bd04a6 0x15f624580b88aef 0xfac13e82ab0442 0x50c2bb800f0a86) (w 0x91c0ed812d0a0a 0x1054209850b04d2 0x10f412b858b04a6 0x104e10985bd0876)))) (q (q (q (w 0xfaa2bbc27b0959 0x12b413d82d701a2 0x84c0c0824703a2 0x14b41c4853a81a3) (w 0x9f4155846d0442 0x7c410183eb0b2a 0x162c01480d104d2 0x1594117840507a2)) (q (w 0x4e412b85970226 0x84c2de84c30286 0x4c265453b84a6 0x130c0a0853b001e) (w 0x95c08b81130826 0x16f421d843d04a6 0x160617982130222 0xc7c26181390f79))) (q (q (w 0x10ec2c084190822 0x84c08885bd0b16 0x1606179825304ae 0x166e00780130b45) (w 0x6a2d2c5810a89 0x12b4040827b0212 0x6440bd816d0062 0x77200dc4c300ba)) (q (w 0xfac04e846f0486 0x42c08381e303ca 0x40413d827f05ae 0x5ec01c84ad0fa2) (w 0x50c00580610322 0x7aa018c4c30272 0x9ec0dd83eb03fa 0xf22040c4ad0fa2))))) (q (q (q (q (w 0xc5c19584dd010e 0xfac140829708ca 0x166c09c81430c1a 0x51c0a085a30162) (w 0x94c342824b0426 0x42c10883d6813b 0x4bc20d809d07c6 0xc42d180b10102)) (q (w 0x50400d854f05ee 0x130c30281430272 0x94c21e843b07fa 0x84c0a3868505e6) (w 0x6e2c0824b0b4a 0x84c0a382f30ef1 0x15f2018c5810036 0x9f41538221020e))) (q (q (w 0x4e40a083eb0b36 0x10ec20880310286 0x183434282f304a6 0x160400d8213028e) (w 0x2c438540318496 0x5040b485a28103 0x2763ea81930322 0x7ac09c87310699)) (q (w 0x2c00980810f4a 0x10543fa40818162 0xc41f2843b0102 0x51c00d809d0e92) (w 0xbcc2c086850c1a 0x6e129824b0426 0xc6058824b02e1 0x402040c24b0d71)))) (q (q (q (w 0x11c4084c4490122 0x70c3e782110872 0x5ec30a80b10d62 0x4e40b68529025e) (w 0x92c0c981910286 0x1a140058213028e 0x19ba0b8c08104a6 0x764108845508e2)) (q (w 0x70c22487cf0416 0xd0c18986150d62 0xa2417184e309e6 0x94c014860f0a52) (w 0x204009860d0036 0x5c403686050096 0x92c10981470d0a 0x70c14d82ca8417))) (q (q (w 0x50c28b81ef052a 0xd040b8806d0416 0x1410981470496 0x20412986850162) (w 0x40403687948103 0x1e94049808f0286 0x204303801503d6 0x14009800b0162)) (q (w 0x51c34282530496 0x40434240818426 0xf4424087d682e3 0x14242a883c30c12) (w 0x2841a484f509ca 0x6c014828902e2 0x183c09b809d0c22 0x19c430381610286)))))) (q (q (q (q (q (w 0x64c0a085a30072 0x2043ea82530322 0x92c3428213028e 0x1bac1828302813b) (w 0x5c404e860482e3 0x168c01c803d0ce2 0x64c0c881430282 0x1a140a380810faa)) (q (w 0x206129824b0426 0x1ef413481d103d5 0x1cec360409d8a16 0x644098817b0db2) (w 0x82e0c981430d8a 0x1e5216bc1110101 0x540f586950126 0x71c00281488127))) (q (q (w 0xee41dd84388293 0x58c222829a860b 0x112c18984488657 0x13cc23583430b26) (w 0x138c29481df0cc2 0x1b0417184150986 0x6c01483bf0512 0x12c0ff81f10b2a)) (q (w 0x95c2c5850b0416 0x20410982d70b7a 0x1f421d401b84a6 0x63c01a817b00de) (w 0x6c2c683d78286 0x162c285820b0b06 0x84c16b85bd04ae 0xf3a00dc2530102)))) (q (q (q (w 0x70c21d829b05d2 0x63c0f7816302f6 0x14ec21e43fd8286 0x1b041ae8415060e) (w 0x194265801307fa 0x82c0ff85850036 0x16f412b858b0a16 0x94c040821305ae)) (q (w 0xd6419984dc8037 0x10f426182e90daa 0xff436084b3082a 0x162c03284cb0d36) (w 0xcce08b808085d3 0xda4186829706ad 0x3c259843d06d3 0x1b0420d833300de))) (q (q (w 0x142c105801b05d2 0xb5c2de81ff0b16 0x84c12b82530102 0x7fc00d82e907ae) (w 0x95c2c5850b0416 0x20410982d70b7a 0x11143d0401b84a6 0x7bc0bd839105d3)) (q (w 0x140a083b1031e 0x162c285820b0036 0x20416b85bd04ae 0x1ba00dc21304a6) (w 0x5ec21d807d0d6e 0x740f1818f006a 0x94c285820b0036 0x84c2de858b0102))))) (q (q (q (q (w 0xe4200dc2d704ae 0xcce0c081770cfe 0xf5e0a181390d81 0x132c037801306f1) (w 0x7b222ac0350326 0x1f422a846b803a 0x162c21d83d70326 0x63c1fd84c288ab)) (q (w 0xb5c2de801b08aa 0xfee109825704a6 0xb5616a84850959 0x10f4209857707d5) (w 0x1ef418f81170286 0x4e427384550b16 0x16f4134833307f6 0x95c16b82530426))) (q (q (w 0x164a237c0810036 0x1ef418f846f05aa 0xccc22a83fb0272 0x204129801b04d2) (w 0xb5c2de82570b16 0xb5c191401b8426 0x45c20980d085ab 0xf6c16d818109ce)) (q (w 0x95c21e843b07ca 0x9a410982d70b7a 0x204129801b0406 0xb6c02f824681a3) (w 0xe8c23d84790e8a 0x34416a82030226 0xb5c00d820304d2 0x94c12b82130102)))) (q (q (q (w 0x11ac04584ca8037 0x64c01a81ed03d2 0x163c04a858680bf 0x15942cb8485090e) (w 0x4e40b5807708a6 0x80c134805f0286 0x95c10985bd0d0a 0x90a03bc2530036)) (q (w 0x1dc109847d020e 0x2560a1816a8103 0x20603b81110101 0x168c22b81610fa1) (w 0x64409c8141012a 0x34635887d50326 0x51c08384430ad5 0x1f4400a824b0426))) (q (q (w 0x11c4229820503fa 0x84c0a380d10286 0x6c03b80810e76 0x7ba121c2530496) (w 0x1f5416ac0b10386 0xe9c22442d78326 0x141c1a183c50626 0xbe417184e309e6)) (q (w 0x174302854f0512 0x92c014804b00da 0x168a18fc213028e 0x58c0b085290212) (w 0x78c121831f0322 0x81430387d103be 0x184c068801503fa 0x183c0a081370036))))))) (q (q (q (q (q (q (w 0x51c03b82d70286 0x94c040873b0426 0x58409340778496 0x166c0de81c30fa2) (w 0xe4c06986a68103 0x42603b84c481a3 0x1f2a0efc2550c3d 0x4e40ed818b0482)) (q (w 0x44402f80950286 0x80c39d879f03be 0x6c12b80770212 0x7b202fc25308ca) (w 0xa8409d4077812a 0x240a080b70f4a 0x92c06f80db0b46 0x84c0a3868504a6))) (q (q (w 0x1ccc01c86948213 0x7ac0f6808f0282 0x47a102c0150d36 0x6440a080390b36) (w 0x90e04787d50326 0xb3c01d8401058d 0x1b43bd83030322 0xf0c14182890c0a)) (q (w 0xf4c236852b0cba 0x4dc0a281f10c1e 0xa408481ef03d6 0x81430382430c2e) (w 0x51c02f801b0c26 0x92c12986850426 0x81601c8732828b 0x2dc058859b0b46)))) (q (q (q (w 0x51c3428253028a 0x14020a2c24b0426 0xf4c35282830512 0x4dc0a1803d0c1e) (w 0x1f542d181930322 0x2dc05d80b10c0e 0x1a1412980290142 0x184c30b8213028e)) (q (w 0x90e02f801b0496 0x95634281450202 0x1a1412982d70c29 0xa8610981470496) (w 0x72c06287b300f5 0x119c23683d9014e 0x12d4330856b0abe 0x13a427181070216))) (q (q (w 0x181c14482e30d56 0xa4307809307a6 0x182c30085a104a6 0x51c34e860505f2) (w 0x1ee342824b0426 0x153c03d81430541 0x17403380610106 0x90c12a804b0faa)) (q (w 0x184c0a38617028a 0x94c12582130d0a 0xfb202ec05f0036 0x142a03dc3cb0596) (w 0x7fc03d83b70656 0x17c00d81ed03de 0x3160c7825300ba 0xd241e882830d59))))) (q (q (q (q (w 0x144433084f308da 0x11f42cb840707e6 0x58c1d3829b0b1e 0x16543e5858500f6) (w 0x7c40ff81fb0b22 0x4740f480b1016a 0x314050801d0f1e 0x64c0c7803502ba)) (q (w 0x94c01482570d6a 0x31602e805f0036 0x142c0f6874703d1 0x9d41db852902c6) (w 0x51601a818f0326 0x7404580ff0995 0xd40c981ed03d2 0x1f2c03385228397))) (q (q (w 0x90e0fd81ff0a16 0x1a8417082b309a1 0xf4c17c846d0a56 0x16542c6858f0b06) (w 0x19c03585470b22 0x6c014825700b6 0x14aa02dc04b00be 0x11b417c82890ee6)) (q (w 0x19e41e985a70b52 0x135c267879d002a 0x16c08e85190996 0xa412b824302c6) (w 0x17402f801b04a6 0x3d202dc1f10096 0x165c231852f067a 0x5e423e844b0b1e)))) (q (q (q (w 0x1634224816302ee 0x2142c885950f96 0x7bc0588089011a 0x7fc0fd805b0386) (w 0x6c12b81cb03e2 0xd40c7819300be 0x94c02e80c5028a 0x316088805c80b7)) (q (w 0x16c02e81110645 0x196c33886a680b7 0x3d601e803905e2 0x9a40a2c23d0f95) (w 0x128c0a241798946 0xe342688592828b 0x30c25c87b301e2 0x1a9428680a3014e))) (q (q (w 0x15cc2bf80290d76 0x7cc0fc83d30b12 0x28e12b85970b2a 0x109c21482fb0335) (w 0x14ac334844d06e2 0x1db2053c3d30a36 0x16e415882b50002 0x12142c3858f071a)) (q (w 0x15fc1b885930f12 0x165c2ca85890ae6 0xecc24d40c384ae 0x19a4296868b0932) (w 0xa1c053861d0186 0x5142cb80a30516 0x7e40f982690452 0x4e409b802903e2)))))) (q (q (q (q (q (w 0x16442c485730afe 0x163402f85950036 0x156c129805b0286 0x159408b8547022a) (w 0x31412b805d0226 0xe3424585868147 0x8bc29783f50b1e 0xa1c14585970186)) (q (w 0x11b4295861d0cd6 0x95c2ca83d30052 0x29c0cf8402814f 0x28c236853305b6) (w 0x44c2ad85470aca 0x1740148115022e 0x17c2ca83d3026e 0x94c02d81430b1a))) (q (q (w 0x95c00d80c50b22 0x127417e87028147 0x161c203838d012e 0x164c24284870b1e) (w 0x156c05183d3089a 0x159408b8547022a 0x165c13482290226 0x50c2c6813902f2)) (q (w 0x164402f859504a6 0x95c062805b0036 0x91204bc1f100ba 0x1a2c24d8499071a) (w 0xa412b86690a5a 0x29e1c685368147 0x159411480970145 0x5e42cb811304d2)))) (q (q (q (w 0x165409c805d03e2 0x16c0a1858d00be 0x314129801b0b22 0x29c2c3409784ae) (w 0x164c24284870b1e 0x159416d8597045e 0x11b4296868b0226 0x16542c683d3012e)) (q (w 0x16c0a180c50b22 0x6c129802904ae 0x16f200dc05d00be 0x6e00d8213018a) (w 0x79a02dc47d0085 0x50408d405d8376 0x78c0ca405f8f4a 0x1b9401e869d012f))) (q (q (w 0x2dc09d40a38dd6 0x29e34282530426 0x30e05880b70f35 0x1b0a062c1110a9d) (w 0x168c0748141057e 0xc54232808681e3 0x4bc35182a30422 0x50c0db86070d4e)) (q (w 0x7bc3048151002a 0x1404780db03d6 0x42c08380cd01e2 0x30c14182af0d3a) (w 0x1b43ce877b0dd6 0xbe417e81110c0a 0x92c0148213018a 0x10940ef801b04a6))))) (q (q (q (q (w 0x185a043c10f05e6 0xa8c35283d308f6 0x14c4307826b026e 0x1abc0ca80a10c0e) (w 0xa0c01e869d0ce2 0x1dec37580a30dca 0x43c2a782f90c0a 0xbcc129824b0052)) (q (w 0x4440ef80610006 0x1e5c2654087810e 0x28e17682c1057e 0x31603580650995) (w 0x3c612b80870f11 0x45406080c50521 0x50c0f481ed0376 0x69c0d187cb03f6))) (q (q (w 0x51603586d08277 0x6ec042849f03b9 0x30413281130172 0x1a9c1518115074a) (w 0x69c0d187cb03f6 0x94c12b801b03be 0x1e3c0f441518d0a 0xbac0c4806504e2)) (q (w 0x7ec0a2815105de 0x4ec0d381a30f96 0x94c00d81df0d0a 0x6f42c9415184ae) (w 0x3c40a881eb02f3 0x1f2c0fd82f30682 0x160c12981a70346 0x1a140d5854705f2)))) (q (q (q (w 0x95c04381df0036 0xbb415d833a81e3 0x1a440c481410996 0x1f2c0fd858b03da) (w 0x1eba0cdc1a70346 0xe941ca833d03ca 0xd3c2948281032a 0xf41a8828d051e)) (q (w 0x28c00782c30576 0x31426582ef05da 0x16140cd80b5028a 0x151c17c858301e2) (w 0x21c342858b0356 0x94c12b821305e6 0x186a043c1df0036 0xfa41ce803d0f0e))) (q (q (w 0xa34147834f0996 0x65c1298257016a 0x1a140d38087084a 0x28e14181df0036) (w 0xe0c078c2a30749 0x95c09d81510d4e 0x77c0a2801b04a6 0xbbc17680a30d0a)) (q (w 0x7a2051c1df028a 0x28c0c480c50376 0x69c0d187cb03f6 0x94c12b801b03be) (w 0x5ac30d40a38d0a 0x7b40f5813703a6 0x1e640438425032e 0x69c0d187cb03f6)))))))) (q (q (q (q (q (q (w 0x77c34282570036 0xbbc141813b84a6 0x17406241518146 0x7ec05181510312) (w 0x77c0d381a30f96 0x1a1412982570036 0xa24356858c80bb 0x28409d40a38506)) (q (w 0x28e05180c58692 0x50c09dc17903d1 0x16520bcc58d02a3 0x66e1e883d308ee) (w 0x68c3e581fb02a1 0x95c00d81df034e 0x164a0a8c68504a6 0xf4c0cd859508ae))) (q (q (w 0x1f2c0fd81510b1a 0x6c0ef81a70346 0x66e342825704a6 0x77c12980290145) (w 0x1a0c12b805d0b06 0x65c0cd842d0a36 0x4ea051c0870036 0x1f2c0fd83c3026e)) (q (w 0x6c0ef81a70346 0x4ee342825304ae 0xacc039821506f9 0x161c2c783710626) (w 0x121c24285970892 0xf0423e83d9074e 0x7a405781370ab6 0x15cc2bf81bd03d6)))) (q (q (q (w 0x1f2c0fd81ab0a8e 0x112c30e82530346 0x28c2c2813b050a 0x1a140d3842507ce) (w 0x165433483bf03be 0x1974014851f0cc2 0x6c0cb842d0a36 0x1742c1819b010e)) (q (w 0x28e12b859304ae 0xa9433e82ff0579 0x1d141f4845f024a 0x1c3c1b5839d0e52) (w 0xa24062413b83f6 0xefc051813b0b0a 0x109412980290426 0x1a140d381a30f96))) (q (q (w 0x95c02e858303be 0x66c216851b0d06 0x5e4043801b032e 0x69c0d187cb03f6) (w 0x94c12b801b03be 0x11fc03a405d8d0a 0x1d611e83a30742 0xacc03982150081)) (q (w 0x30418e80e70b06 0x65c14e808d022a 0x6ac2a3858b010e 0x6f40f4814100ba) (w 0x69c0d187cb03f6 0x77c12986850036 0x7ac12b858704e6 0x121c242858f080e))))) (q (q (q (q (w 0x4dc1e083a70892 0x165c2c981bd03d2 0x1984233844b00ea 0x10b428d851f0cba) (w 0xa40a8858d07a6 0x1f2c0fd8087032e 0x6c0ef81a70346 0x165402e868504a6)) (q (w 0xe8c1ce404184ae 0x6240a1818709da 0x7ec020805d03d2 0x77c0d381a30f96) (w 0x1a1412982570036 0x74c1d1872880e7 0x68c3e5804100e6 0x95c00d81df034e))) (q (q (w 0x10602e868504a6 0x17632883d30cad 0x134a039c0110f35 0x21c00d81970052) (w 0x3400884ce80eb 0x28e0d381a30f72 0x3160a080b703cd 0x6c0cb80290cc5)) (q (w 0x7ec051413b810e 0x42051c6430c1e 0x4428c415183f6 0x80c3268007001a) (w 0x5e60ab81a303f6 0x84c2d181410fc5 0x92c0ef87d504a6 0x14dc3ef419b8082)))) (q (q (q (w 0x15ac304822f071a 0x147434580d701be 0x94c04b81008357 0x1bda0e5c04103be) (w 0x1f540cd81cb0356 0x7f43e881df02ea 0x10400d815704a6 0xec08041ab8496)) (q (w 0x18643708611075a 0x5fc04381970a8a 0x5d43ea86af0336 0x94c0fe87d103be) (w 0x92c020801b02ae 0x77c3ea80970356 0x7f43e881750082 0x6c125815704a6))) (q (q (w 0x66e3708618812f 0x25a0d5c5bf079d 0xc612980410062 0x185428d847d0335) (w 0x65c12585510d42 0x92c3ef80870036 0x72e35c80d08337 0x36c304819b0c0a)) (q (w 0x6240a180a30202 0x1400580b10062 0x5e430b8607012e 0x6c129824b002a) (w 0x1bfa018c04103be 0x30c34e80978162 0x28e3ce806d00be 0x108c27687410699)))))) (q (q (q (q (q (w 0x1bac05d81eb02fe 0x1b6c16187a9075a 0x5e6036800301ea 0x2ec33880b30dc9) (w 0x1b400180f50db6 0x11ea059c0a302f2 0xa8c23d419b8746 0xaec0cd85ad0e5a)) (q (w 0x5e405986cd04d6 0x1b4051800301ea 0x77c00d82530c0a 0x92c3068041084a) (w 0x186422980768167 0x18541a486e10142 0x138c35084f30a36 0x92c01482890aa2))) (q (q (w 0x77c00d819704a6 0x2520bcc087084a 0x7b40a08795078e 0x94c10980bb03d6) (w 0x66e020842503be 0x66c30381790fbd 0x18241df80b305ba 0x1d8435640b38496)) (q (w 0x204288815909e6 0x6ac1d3829b07ee 0x6c01482dd0566 0x181c0ef82530286) (w 0x5e60ae824b0c22 0x181437583a30791 0x1144357803d02f2 0x28405b80bb00c2)))) (q (q (q (w 0x1ad43cc81e90f4a 0x1824059860f0286 0x1040ef82530496 0x58438c81b68167) (w 0x122c357807f0536 0x19c436686eb090e 0x28c00180df0582 0x10a051c60500da)) (q (w 0x43c24381b7025a 0x2cc109818702ea 0x6c0ef84250082 0xfc41e2417984a6) (w 0x1394284842b05be 0x2841a484f5095e 0x37c0ca8101026e 0x6c0cb802900c2))) (q (q (w 0xa24020808703be 0x40c05881008337 0x166c3d2811b0312 0x14004805e83bb) (w 0x66c30741dd83ba 0x109405181790d5e 0x18406f86710c0e 0x94c00d80b303ba)) (q (w 0x92c308804103be 0x92c30b80b30916 0xcbc34d40318062 0x14a2051c0090b52) (w 0x102059c449090a 0xc601881798222 0x184418982b306f9 0x5fc30383ad06b2))))) (q (q (q (q (w 0x43c30281b70512 0x182402f803b0606 0x4040668109012e 0x187432e86bb0506) (w 0xf4c2cd842d0a36 0x62409c8141030e 0x1e640f6860f026e 0x6c0cb82530496)) (q (w 0x104043842503be 0x25e018846502f2 0xf4c0f781430c1d 0x55c108813b039e) (w 0x5e404b81f10f9e 0x77c00d82530496 0x6da04bc03108ca 0x55c108812f021e))) (q (q (w 0xc423284250036 0x10412980970156 0x20414d807a8213 0x71c22283ca8103) (w 0x84c040812d02b2 0x4240f484250036 0x1f540188465032a 0x2c405b85a308a2)) (q (w 0x77c1298041012e 0x131c28d40818496 0xf4c302842d0512 0x654040860f01ea) (w 0x21c00d81970052 0x77c3ea80310142 0x181c05880b70b46 0x10412980970176)))) (q (q (w 0x112430a40818496 0xd141e08313074e 0x10b428d86830cba 0x183c03a83d30896) (w 0x20409b814303ca 0x65c12580290c0e 0xc404381df0036 0x94c04b80bb0142)) (w 0x18c1790082 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2028466291749516060052333485178886),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,14429921439),(13,1441851),(20,729147),(22,1616854395612954672),(23,1103483076057931942),(24,925755),(26,96768768655499),(33,8929061902373466046630),(34,12953534638),(42,7969961801183921356935),(44,27808651527896491276943374),(45,9334890271995076182182),(46,1117025763930808425),(47,58639691477383589835980938),(52,56826413405907541311045770),(56,27808651514382943346966542),(57,4624869764775942602002249773301894),(59,75264635363083714307678358),(61,9150666051479267508390),(73,569517405434962017293123534982),(74,75264635363083714307678375),(78,564558995337230871942604849302),(79,16241918134),(81,7195054434899507363926),(83,9150449853404493701179),(89,1099011915177935026),(92,1135028616763613340),(97,58639654547857848767987850),(98,6789226075725204021383),(104,38884584370724171464149310769110007942),(105,8634058125027780444298),(114,4908912642396202648349303235002568),(115,1026937277300465858),(120,120960239345863),(121,76170370389031857075880091),(129,8080547694432385982598),(141,873790146729820294),(142,873792345753075846),(143,873796743799586950),(144,124804368777350),(145,14905419600110310195234),(146,1121514518809747640),(147,873793445264703622),(148,873797843311214726),(154,107214464712872),(162,936862533691826311),(163,12886425774),(164,599232499111751435999570624679),(165,564558995521747856673916444826),(166,127243279689435022388150280),(168,68915892994512862766760083),(169,64986662710816038026526806),(179,96768768532615),(181,9187577558973266985127),(182,1053944578930204810),(184,596756620066319953411897024646),(190,9187347846252058771629),(197,5111783787408652626005323712725159),(204,1121502422369714342),(213,8523413693231168536710),(226,6789226075725338370219),(227,1089973376486105234),(229,313096003371096745736459303816553475129408),(235,842269899086880907),(239,1425467),(258,7158129430351393734795),(261,72844901899249360240484494),(262,13577348635934797389872),(263,1139516821147680944),(270,8412670175645147922626),(272,8892357585203820658882),(274,842264950210781318),(277,1134992872366907451),(278,10603675678),(297,1491003),(300,5132066197616804090710937719816380),(301,1490975),(309,576949579437753854169768378502),(315,9298244509316563935374),(329,6899834472126385078406),(330,963883583378350214),(331,1035941177416278150),(332,52896666536813259746492494),(333,16242262243),(334,119861331779735),(339,132505715417264),(342,1080981022584717456),(347,36272091504896278249619508),(354,1053962173398221003),(362,1094475325906346131),(371,529893651627502740749302292626),(372,1094501715057696903),(385,932356186829086879),(386,16175112368),(391,72846193301957052991029393),(392,8855428066060157960336),(395,1121521666105114818),(396,1080992019110232231),(397,529902114403423982078102012055),(400,70428415467721786926940354),(402,12765628834750780792858),(403,981902380739747986),(404,1089990970819895442),(409,74962292998031483535220909),(412,1058466322915647630),(422,1026919683100868776),(430,9335169526511208620205),(433,2535581007851665260734022372622370),(435,12886425782),(436,40047658891795075944029263727919546502),(438,9187568539678377894089),(439,1085492868750647490),(443,27808651550416138681237526),(444,62569069330520607659778214),(448,2454431560583041301546289728946210),(450,1053963822531436699),(453,12483264570),(456,9150670557827942441133),(459,9150422813659485626426),(460,7969961820426247159943),(461,1085496718383513803),(462,1121523865061171383),(469,1135041812513849524),(471,837768498281513018),(472,73146875063697291298881671),(486,127007620407462),(490,87421509361679),(491,614091105974070521880817033383),(492,13872496541112807530521),(494,1085497268072218825),(495,6752314571529672384654),(500,1080992019110232232),(501,1117020816129196200),(506,37783396497491139636985912),(510,40047679122201525321532061597348028559),(517,981886983818403975),(518,12765709898993713274909),(519,75264118741673954950840514),(526,1135039063399416012),(527,72845455328595368381579310),(528,76171219020335037466517712),(537,1139516820879220912),(552,1058442130840871051),(560,136355079839911),(565,828762947891355783),(593,1139516820946280621),(596,12765561280205473177629),(597,15089887040847405711394),(598,1135037413930401964),(599,3481969),(600,3547423),(601,9150634525731381903510),(603,3547417),(604,3547421),(605,3121439),(606,1292577078822649870),(607,1058448728514674830),(608,2028404384168011861222355525255174),(609,8744810635517526139046),(612,14942313105852063088706),(614,3547457),(618,133050705985670),(619,1080944184179867760),(620,15052993570294320398402),(621,869298094457921712),(623,3023183),(626,3481935),(629,132505916866767),(631,1139547611231617208),(633,3449175),(635,104576031414278396255133725),(636,3416411),(639,702641815480746012),(641,309521583996834513706021339174),(642,5111645121197224941775700500988060),(643,3449191),(644,3481959),(645,68915892994512863035252908),(647,132506721845357),(649,3481963),(656,3383659),(659,1058460275534053515),(660,15705358563),(664,64685206127272410331078795),(667,14020088508102268911676),(670,69521204589670402503540930),(673,75264635309051514633855159),(676,856718285106733703785523937344),(680,100949254004974105169363023),(691,27808651518889292021841934),(694,5111781311226121239412233716990152),(696,12885426234),(698,1425454),(700,15772106810),(716,810743601982406702),(717,107215269707840),(719,837749804301860922),(721,864771402066083904),(725,842260551895662682),(726,8634058125577939419334),(727,1425553),(729,9298244509318241714380),(734,12483674270),(782,3383643),(784,9187573055923462799573),(785,104576695564619044209549341),(813,113813011112078),(814,3383655),(815,3383583),(816,3449209),(818,12483739713),(819,102258876825624),(820,13872496542763753201752),(822,7121240445803803050014),(824,968374535870169230),(825,134702658117778),(827,309521583996834513706558095408),(829,1044962122311065775),(833,3383639),(834,12886196283),(835,2810191),(836,1040432131183337622),(837,3416445),(842,7932924192900087103622),(843,788217356300238987),(844,842269348257251467),(846,932341340804694166),(847,1085473625686343855),(848,3383631),(849,27506309415048039130251290),(850,31435871735624143372337174),(851,1035945575462789254),(854,1044962120432017583),(855,1040432130981970062),(856,1094475876803010707),(857,623997044324487282064988283088),(858,15503745190),(861,13208413754460270542886),(863,932347939015483531),(864,74962293209726508034556072),(865,8633913992245169733770),(866,869295345141883022),(867,16711983288),(868,36574175493949131160420408),(869,1697925786780926044),(870,8486466158039661658246),(871,3121521),(873,977398780709625990),(876,103915594293390),(877,96218677321870),(880,13577366650333239574576),(882,114363102093451),(883,1026942225773822146),(885,936862535503962271),(889,129206845071506),(892,13872496542762007986201),(893,5111783787408652626005325860470984),(896,132505044336838),(903,136903963369680),(904,12483674158),(905,8486331036855090659496),(907,1044962122311065769),(911,1121502422369616022),(913,69521167687175055829696706),(916,1121530462130938039),(918,69521130771167260804972683),(921,7158129430352400441490),(922,11678236718),(924,1094477526137757862),(925,1121502422705299632),(927,75264524651118265860980930),(928,1139547610493149365),(929,842273746773524627),(930,1121529912375042229),(933,869297544769175725),(934,73450729886136926427529384),(935,1080992019110232241),(937,936862535503929483),(938,1094493471136735379),(939,1085495067505434827),(940,73753441132041179422449815),(941,9298244509318241714379),(942,113812742193227),(943,1135040712935071945),(945,1089990971155439762),(946,9187505488733436240066),(947,1135041812513890484),(948,76171514204269013099806900),(951,14020088509750529400861),(954,1085463729074946190),(957,936862535235526815),(958,70730204160228680669446282),(962,12550848566),(967,873796744135131270),(972,1040432681274695830),(973,7158124910807975280774),(974,113812541137055),(975,15369437304),(976,127008760782983),(978,7158165463547197513866),(980,8671005660219421343883),(981,1049465171377447046),(982,1035947225669755014),(984,842269348727054478),(985,16616688715103144019930474951534026758),(986,13577312602188029493265),(987,1089970077414260882),(988,8412584591307564245127),(989,564559297937638673671957897362),(990,8412526042313250930856),(992,12483117114),(994,12550848670),(996,12483739806),(998,309519165923762284772831928334),(999,153),(1000,864790096045736000),(1002,7084337941660231131200),(1003,9298244509318241452204),(1014,12214288438),(1016,824254950485901447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1689675,get4 s1689675 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1689675 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ac39487650dd5 0x74c0de829b00f6 0xf401c81e90ce2 0x1144006819503f6) (w 0x50c35a800300c2 0x17c0fd87b88083 0x1d60d6864709ae 0x10403a81510f49)) (q (w 0x6b40d181a70c8e 0x4a2020c1430d6a 0x7f40f780a70162 0x1f4412987a5039e) (w 0xc430981a9034a 0x1d6125801b03be 0xf2c0d584350dd5 0x184c18386ea8103))) (q (q (w 0x1840ca803d0496 0x6c018804100ea 0x77c12981430d6a 0xf3414a86ac810f) (w 0xf7204bc143086a 0x13d428983f3080a 0xa414182950692 0x19c430380310c26)) (q (w 0xfda053c24b04a6 0x182429080f58566 0xf4423684870a56 0x184401480a70d5a) (w 0x2041d3815d08a2 0x7f430b81f1007a 0x21c04b86050142 0x6943e881cf03de)))) (q (q (q (w 0x65401c86710352 0x1ad403a800300c2 0x92c02086130286 0x94c00d81df0062) (w 0x20414d81bd03d2 0x65401e80390ce2 0x1d4001806108a2 0x184c0d281a90fa2)) (q (w 0x92c0a186b50082 0xc40ef801b04a6 0x10dc16c85b28083 0x20417985508103) (w 0x121c30484850c22 0xf4427a84e508fa 0x284352803f0692 0x7a40f58137030e))) (q (q (w 0xa435881bd0b46 0x6c0d481a50fa2 0x77c0b886050512 0x10430780310c26) (w 0x92c12986710c0e 0x15b2040c24b0c2a 0x9f413f855105e6 0x11f424383270c12)) (q (w 0x13d430a84e50892 0x40405080b10692 0x183401486110a52 0x183c0b886050512) (w 0x73c33886070082 0x94c04081fd03b2 0x184c0d481a50fa2 0x92c00d81df0062))))) (q (q (q (q (w 0x30c0f18450810f 0x77c04080870202 0x20612582530b36 0x139416f82f30735) (w 0xd2435284f507a2 0xb0c09b86050512 0xc4309802908a2 0x94c338860703be)) (q (w 0x183c15781010142 0x1d5a043c24b0082 0xf4424382c5059e 0xb7414486a50c2a) (w 0x181c01886130052 0x4dc04380a10ce2 0x166c061803d032a 0x183c040810103be))) (q (q (w 0x206129824b0082 0xc412583070c25 0x21c3af8530810f 0x184c129861508fa) (w 0x181412581df0062 0x19c408080c30102 0x92c2cd81df04a6 0x25e00a81ea8103)) (q (w 0x30c0dd80db0396 0x181404386e50f36 0x6943e8804104a6 0x77c01886130352) (w 0x204125859b0036 0x1ac40ec80b2810f 0x1e6c30a80910376 0x6943e8804104a6)))) (q (q (q (w 0x77c01886130352 0x204125859b0036 0x112418986a28123 0x121430885290566) (w 0x25c0ec86070512 0x94c01481bd03d6 0x6943e880410c1e 0x77c01886130352)) (q (w 0x182430a824b0036 0x334125809101be 0x1122048c0870102 0x126c2a480a78896) (w 0x11f430c822f071a 0x13e434583c5074e 0x4dc0f286150a12 0x18242b584f509e2))) (q (q (w 0x35c1448349032a 0x30c303803901be 0x21c04880a10176 0x183c12980290102) (w 0x92c2cd81df0082 0x2c40dd81ee8053 0x94c01487d50312 0x184c0d481a50fa2)) (q (w 0x92c00d81df0062 0x240a080748053 0x77c12980290006 0x19b434240298222) (w 0x6c0ef80310052 0xa6116801b84ae 0x63c0aa848d0fad 0x8e411a80110436)))))) (q (q (q (q (q (w 0x6b4182814b046e 0x78c0b1818e8063 0x1060d683050a16 0x58c02084110a09) (w 0x6b421d818f0986 0xfe416984ac8083 0xa2411e85eb0e02 0x1a7c3528181083e)) (q (w 0x50c0f185f50f56 0xf4402081370272 0x2840c2843d0876 0x6c2f681ad02ce) (w 0xebc0ed869e80eb 0xcfc10586c50a16 0xe841d1836f00de 0x6b4182801b060e))) (q (q (w 0x76c20f4081822e 0xd6c1cb869f08f2 0x10403a813903c6 0xc42f681130102) (w 0x61400d80b50152 0x2c00981ad02ce 0xc6042808d0112 0x12f2020c7c50f91)) (q (w 0x10203ac0f90566 0x57c2cf40318062 0x142c0f1818f006a 0x6b40b383050036) (w 0x150c19b83208103 0xc241d1836f0182 0x3c0328143022a 0x107c2cf818f0872)))) (q (q (q (w 0x82c19981770302 0x6c097812b046e 0x6b40b38305030a 0x21601880810d3e) (w 0xa5c1a9831d0bf5 0xc3418383a306de 0x1bcc1a940878036 0x9ec13e82a7095a)) (q (w 0x1ca2048c46107d6 0x10f421d809106d6 0xc1408a80c1010e 0x8f40ed8143001e) (w 0x167c01a8139075e 0x1a7c04281ad02ce 0x21e00d80310102 0x4e40c7821703d1))) (q (q (w 0x21404382350f7a 0x6b418280810d3e 0x1f3c05f40818062 0x6b40b380310102) (w 0x61411a841e8063 0x123c2d64081835a 0x1184285827b082a 0x20439d869f07d6)) (q (w 0x4e40d683050876 0x5f404e40858286 0x52c019806e810f 0xc142178081010a) (w 0x2060a08139035a 0x52c019830700dd 0xf5c040843d0282 0xc140188139010e))))) (q (q (q (q (w 0x6b4020818f0322 0x8dc11a87bc8103 0x21408b8080810b 0x6b4182818f0272) (w 0x4e40f340818082 0x142c34f8217010a 0x6b4182808102be 0x272040c0410062)) (q (w 0x4e401881ad060a 0x2c33940858082 0xc1c1d1806f08f2 0xccc20f807d03d6) (w 0x1a7c042812f0416 0x20401881ad030a 0x21602081410272 0x16b4175838309d5))) (q (q (w 0x10f42b68461054e 0x1a92043c305060e 0x15741448397014a 0x12cc2f640918036) (w 0x17d41e88091013b 0x1a1c1a340918036 0xa241cb80a505c6 0xda41c385ed0626)) (q (w 0xe840078033006e 0x10f4179807d00de 0x15742fa83050122 0xce00d85eb0096) (w 0xbcc144809d0879 0xe34159856700e2 0x17ac01985ef019e 0x17d409b8569010e)))) (q (q (q (w 0x17dc2ff804b0f9e 0x105420d81130036 0x80c105835d0722 0x5040a180850a16) (w 0xa40d683050272 0xce04080410062 0x142c1fe817b0721 0x167c0f681ad060a)) (q (w 0x64c0c7801b00d6 0x7b201bc1ad006a 0x1c601880410066 0x1bc00282e90761) (w 0x7bc21d86c100fa 0x1c428581ff02f6 0x1040188305006e 0xd40c9818f0102))) (q (q (w 0xcc38f81ad0066 0x5f2002c0310082 0x2240344031835e 0x123414d40338016) (w 0x164c12e85ce806f 0x1600285bd0912 0x1a62cb825d0ba1 0x1be1b082890d49)) (q (w 0x1c63a6814f0e71 0x192c03ec0110f6d 0x107402381828103 0x8dc0d1814a808f) (w 0x3c0058732810b 0x10a40a6851e810f 0x1b22015c19f0056 0x48c264836505fa))))))) (q (q (q (q (q (q (w 0x113c22684070056 0x1742ac86530ac6 0x195431485b50cae 0x123402382c9076a) (w 0x140c781370286 0x44c0b787cf03e2 0x192c0428087022e 0x2040d1823702be)) (q (w 0x7ec10181ff0912 0xae24486590e6a 0x11a4203838d0d95 0x194c32c856f0c82) (w 0x123c32a865700ba 0x44c0c78143091a 0x7c400281a302be 0xac39a84890406))) (q (q (w 0x7ec24480808057 0x1ea015c02b03fe 0x6e41a6405d8286 0x21e008811a810b) (w 0x1d2a048c135001a 0xbe4319409d8346 0x33c07c40a98ab2 0x26404d87b28167)) (q (w 0x1b8204cc0ef01da 0x7b204dc5370d9e 0x2140f540bf804a 0xf3a06bc023027a) (w 0xd3c0604109806e 0x7e00f846a8253 0x4ee1b583730181 0x4f60e081b90755)))) (q (q (q (w 0x6fc113808903d5 0x53605a81ea8297 0xe720a8c14303d1 0x5e61f281638ed2) (w 0x11ea0bdc44b0e51 0x1e620bfc4770ece 0x1c08e41818176 0x6cc134411d8022)) (q (w 0x61621884768307 0x614253839f08f1 0x117403e418584d2 0x60c0c283bd08a6) (w 0x1eda03ec269035e 0x11943cf801108fa 0x60e03e823d0482 0x1f41f284a108ed))) (q (q (w 0x114c23b407d8306 0x616131807c8307 0x24007801309a9 0x11c41f1847304b2) (w 0x10e20cdc47d0772 0x1f40c2819b04ce 0x116c2528220830b 0xeec20b831708ea)) (q (w 0x8240c28419026a 0x9620cdc07d040e 0x66c23883e304c6 0x106420b8135062e) (w 0x82410381850776 0x241cc407d80fa 0x2942f640098006 0x120c2c55d0af6))))) (q (q (q (q (w 0x944014419b8222 0x6be12e8028835b 0x6ce1de83b908e9 0x13020ddc28905c5) (w 0xb0417640198032 0x7661ed84768397 0x143a0eec37308f1 0x6c2f641df87a2)) (q (w 0x826066810083cf 0x11e2105c1a10f69 0x1cfa108c457040e 0x84e21d843d0836) (w 0x84e109830b061d 0x7a401a81670f1d 0x1d3a10ac1430f32 0x88627781830556))) (q (q (w 0x11741f482ab08f1 0x56c38b422d8e82 0x7440ea81e882b7 0x181c12585ec83a3) (w 0x8be035819483ab 0x47211cc33d0279 0x7a208ec135001a 0x4fc021411b8236)) (q (w 0x9061ed847a847b 0x46a121c0850e25 0x4f423c411b823e 0x94622b8476848b) (w 0x6d208ec1750239 0xd32129c12d025e 0x2f409042558f3e 0x4b411e4259816a)))) (q (q (q (w 0x9c611a8080847b 0x80c36380310485 0x9d60dc80808487 0x5e60ff812d02f1) (w 0x21a13dc21904d1 0x21e0068135000e 0x7a4389814f04d1 0x941a786d284ff)) (q (w 0x564123873a8503 0x62c02142858256 0x52402142878d8e 0x5641e541498e26) (w 0x6c2fd428b827e 0x78c35a8126851b 0x18c08041278162 0xa461688384851f))) (q (q (w 0x28a04bc0bb012d 0xd040a940a3801e 0xce045803282a7 0xaa03ec07d02f1) (w 0x2ec049402b835e 0x49e05b81268127 0x58a098c1310425 0x1b1c0c541638406)) (q (w 0x4e00980a282f3 0x6ba051c1b10261 0xe5c2f641318222 0x17bc1c685688317) (w 0x84e11b82708363 0x9c6096815902c5 0x173a0ddc2f90375 0x7c0604295834e)))))) (q (q (q (q (q (w 0x7b410b808b031a 0x91c2e7813903d2 0x4b408a81130222 0x4c414a82690256) (w 0x6fc08f412b83fe 0x19c023822704f2 0x57c0c8806101fa 0x3f60288632808f)) (q (w 0x52c0f482e703d5 0x9a404e8275038a 0x4ac09885cf0056 0x17f208fc1150222) (w 0x47c14641918036 0x716109828c823f 0x1c4411a82370b31 0x50c35a82148427))) (q (q (w 0x4ac0e2811e842f 0x4ae03287a8823f 0x1b3417784590439 0xa0c294844901a6) (w 0x1214005808d0bd6 0x30403786a5090e 0x7ac09b81890282 0xe5c0de83d303d2)) (q (w 0xebc2fa855d030a 0x17cc2f685f90bd2 0x99c08881910036 0x122438881a3034e) (w 0x1be08a8131023e 0x1740a1844503d1 0x1c4413381a700de 0x1be098811f0912)))) (q (q (q (w 0x19dc2038079084d 0x12dc25785f70192 0x11b429a8533090a 0x6142a6839707a6) (w 0x17fc2fc85f50aba 0x1e600d85fd0bda 0x7c41008111022e 0x47c037848904d2)) (q (w 0x17bc02580b2811b 0x2ce32f84870db2 0xbf417d844d09b1 0x146c29584270cd2) (w 0x17c40b784ab0166 0x17dc203859d0bce 0x1122059c3d3090a 0x6f40e881eb0636))) (q (q (w 0x7e4059824703b6 0x61403c854d03e6 0x44408b85690052 0x17d42ae818b0226) (w 0x6c2fe85ff0bf2 0x122438884850a52 0x234131811f0262 0x23617e84c880f3)) (q (w 0x6203cc11500f1 0x1be41a480d5039a 0x3e406380c907b2 0x12c425b866109e6) (w 0x101c1f985150a22 0x15740c585f70bde 0x17e42f885e70b3a 0xa42fe85ed0bfe))))) (q (q (q (q (w 0x49c06080830036 0x11140f780a102ce 0x7fc0b7805d074e 0x5740b681f10402) (w 0x63c01a804b042a 0x50c24381930d6a 0x1c44242806f00f2 0x66c08f81310912)) (q (w 0x1be09885ce8033 0x1840a940798912 0x6fc0f6805f0282 0x4c05d8097002a) (w 0x4e404040138682 0x7ac0f681b900bf 0x11c0404083813a 0x7ec0ff826704c6))) (q (q (w 0x2ec082810d0106 0x1f32023c0790032 0x140c328408180a2 0xb435d40838506) (w 0xa0c041864f07a6 0xb617682f105e6 0x12c407c80fd0ab1 0x18f2041c20d0a4a)) (q (w 0x20c31885550102 0x19640168653080e 0x334071803b0caa 0x4dc0c48187044e) (w 0x7ac0a681e90142 0x195c0cb802904ea 0x640d38265091e 0x45c03c809d008e)))) (q (q (q (w 0x17c0f4402d8226 0x33c03a405f8432 0x9a411a805e80eb 0xac03c809d005a) (w 0xae2468489008e 0x68c0d3801b075d 0x11e015828c805b 0x7b405e80350f1d)) (q (w 0x17e2f4813903d2 0x121c17c80750bdd 0x1e3c02580650bd6 0x7b40c680a1017a) (w 0x6c203ac5e903d2 0x12a203cc49d090e 0xbac2f781b1055e 0xbcc17c85eb090e))) (q (q (w 0x12bc1e184270506 0x14e42a0861d0cba 0x153403a813700f2 0x15a408881170052) (w 0x17c1d78177047e 0x11c01682690452 0x17fc2fb840707a6 0x6401580450036)) (q (w 0xdec3ae85ea805b 0x15a40d880cf0c46 0xf0c14181130bde 0x83428d861d0cba) (w 0x101c1e981970312 0x1874206405f826e 0x1e422485390626 0x8a411d81db0ad2)))))))) (q (q (q (q (q (q (q (w 0x17bc014805f04d2 0x6f424381e9012e 0x101c0238529005a 0x11400d85ff0bee) (w 0x17d2016c0190056 0xac016805f8036 0x1d600d85f8805b 0xd52016c02b005a)) (q (w 0x17bc20683130eb2 0x1984234844b090e 0xd6c28d851f0c3a 0xf4c0f88677041a) (w 0xe3c24b4081880e 0xbec0464083889a 0x33c158837a811b 0xd9424384d90bde))) (q (q (w 0x1984234846d092a 0x109c28d851f0c3a 0x8cc09184ab011a 0x16742f385f1080e) (w 0x4442bd8081033e 0x15342b4808300f2 0xf4c0f881170226 0x5bc100855d080e)) (q (w 0x640ff81fb075e 0xac01680470a52 0x67c046812280f3 0x113422781170a9a) (w 0x1984214842708d2 0x1e42a0853f095e 0x179c2ce83af02de 0x7ec0f8802b0be2)))) (q (q (q (w 0x101c1e9802d03fe 0x6c2fb402d8036 0x17fa016c02b005a 0x17c015802d0036) (w 0xb601580750056 0x17f408882570b29 0x11a015c02b005a 0x9a2015c02b090a)) (q (w 0x852016c23f0346 0x17435a81ff0516 0x123414d806f0286 0x7fc11e40478056) (w 0x11e023828c80bf 0x11602384890089 0x85422281a700f5 0x1be0a186b503d2))) (q (q (w 0xd4222825903dd 0x1bc0ff826700ba 0x6402380450286 0x120c00cc19b0056) (w 0x1160a081028057 0x6423e802b0519 0xae09c80348033 0x122023c0610ce1)) (q (w 0xf43a940498602 0xae0d4802a807b 0x1760d48139031d 0x1792037c0ff0185) (w 0xbc203cc01b035a 0x18ea03dc0270efa 0x37c14740818912 0x9cc13783528107))))) (q (q (q (q (w 0xee41dd8436811b 0x31e03185268167 0x26a064c24b0ba5 0x8c429b409b8342) (w 0x17dc2fc85ff01a7 0xc7420740d58ad2 0x79a071c36b0c42 0x8c404d40fd8102)) (q (w 0x93404b80c88137 0x3261aa84470912 0x1224064801b0bc9 0xd9a064c11101f6) (w 0x15434a41038912 0x40a02ac0bb0eaa 0x15606480550222 0x44424480bb06cd))) (q (q (w 0x40c34b81468207 0x32402a81110912 0x15424487c880ab 0x2600481ee8193) (w 0x28c39480af0231 0xa5c006843f06ae 0x1acc3a283e50a7a 0x2cc210800301c6)) (q (w 0x28e1d0848508fa 0x2be244801900f1 0x167c22380bd0011 0x2bc35980a30a7a) (w 0x1d541d0848508fa 0x62004c4890be6 0x101c2f2849702f6 0x14e400485f901aa)))) (q (q (q (w 0x17fc2b484f70c3a 0x15ec2f785eb0bee 0x12141c480c90036 0x11f405c80550912) (w 0x2408980788013 0x261cf848900aa 0x1224004801b0bd1 0x15619a87228013)) (q (w 0x88203cc2f90135 0xa740f540a382ae 0x14f402a80e4815f 0x743f840098012) (w 0x1340278000803b 0xacc2a882e505ea 0x1b9c00440018512 0x13605784488013))) (q (q (w 0xd2a013c027017d 0x1a7c019404f8626 0x35c0608011046a 0x1b1c04281eb0332) (w 0x46101803100fa 0xbe0fe802f08f1 0x5d400e80370355 0x50c3cc82150086)) (q (w 0xde241875a8063 0x17ea02ac39d0031 0x1843ba40af891a 0x2fe00582048167) (w 0xfa064c01b0ae1 0xf3a01fc2ed0092 0x1ec3d840498286 0x504149407b891a)))))) (q (q (q (q (q (w 0x34003807281ab 0x3603181ca800f 0x1ea039c1ad0191 0x81c128406b80d6) (w 0x7643b3824080f7 0x9840fa809881af 0x22071c38d0462 0x1952004c70f06d6)) (q (w 0x1e8435740e58912 0xdac0ee80c08207 0x436138827a820b 0x7040bf81590069) (w 0x4660f281e10372 0xfa413e82ab0489 0x47e0dc81c102fe 0x1740c781a50699))) (q (q (w 0xc4409e405d8372 0xc41b584790472 0x6e40e0834d023e 0x784363805d001e) (w 0x464018c1e502ca 0x135202bc05700ca 0x90a032c1bf0382 0x78413d407d80fa)) (q (w 0x9c4084811e8233 0x70400881190906 0x2f405680b703ca 0x1cc0f08065004a) (w 0x172008c065016e 0x41423c405d82ca 0x2b612780c880cb 0x79402e807d0b9e)))) (q (q (q (w 0x6e406b86c70022 0x15d202ec1c103c2 0x120c02e407d815a 0x2f61d182ee80bb) (w 0x18e03181650329 0x173c06bc1110159 0x7040f2801100c6 0x120c0d5811e820b)) (q (w 0x17400181e503c2 0x432084c0110176 0x70414d810903c2 0x120c0bf41098906) (w 0x5642418030821b 0x43c0f28165031a 0x137c2a840318022 0x18542ac80a90416))) (q (q (w 0x194c31986410caa 0x4341e8810f0ca2 0x78402e81050212 0xc0d581c10372) (w 0x4405d81050536 0x1712054c1c103ca 0xb8402580530062 0x82c17c851b0d42)) (q (w 0x18bc31a85530566 0x2a431b86390c0e 0x43c084810d07a2 0x7840dc81c1020a) (w 0x123c24680bb00ba 0x440b283de8063 0x14c241805680a7 0xcdc19440118022))))) (q (q (q (q (w 0x6bc008857480a7 0x14c23c40118062 0x28c02140318ec6 0x11143444043829e) (w 0x115c026874480a7 0x322026c1fd037a 0x15e014824d0222 0x64c35f81670531)) (q (w 0x1ac3cd405d80da 0x28e070806b81b2 0xb0436180230b3d 0x18ca054c01b057e) (w 0x6c2f580e18912 0x15c00d87ec820b 0x15d406b802880af 0x89c36c81b681af))) (q (q (w 0x3c605c80f08213 0x1e7405d80c30a62 0x4361ba877b00da 0x13ac0a180970f59) (w 0x102c2fc86c3011e 0x1ac036801b01d2 0xdec30e853901a6 0x1a7406686e50522)) (q (w 0x1b43ce8375021a 0x1dec06480eb0926 0x1ae1f786eb055e 0x504117821f03dd) (w 0x17ba08cc69d0b56 0x1b9408c86c3008a 0x1b43ce801b0d3a 0x14c400680f0808b)))) (q (q (q (w 0x1ac02280bb0186 0x124c036879d07de 0x30a035c77b01d6 0x1e74022863f001a) (w 0x5042d540f180da 0x30c2f7869d097e 0x6c07880c70672 0x12fa078c06d0f3a)) (q (w 0x9f407940d581aa 0x25c34487ad0d4e 0x354074840b011e 0x31c15c80c30d3a) (w 0x3ac249806d0f3a 0x3a61ba86eb0ef6 0x12e404c819d01c5 0x1e6c27e8017099a))) (q (q (w 0x33406c856106f6 0x43434c869d0216 0x17dc32285b10c4a 0x1b43ce801b01d2) (w 0x32411880eb0926 0x1ac07886eb055e 0x31c06180d4802f 0x1ac00b85570a9a)) (q (w 0x5e036879d0036 0x30c09581690d5d 0x1ae036879d0176 0x6c03580d50af1) (w 0x25c068409980da 0x1a743cd80db011e 0x31e036879d0186 0x87c0db81570189))))))) (q (q (q (q (q (q (w 0x8bc0c986c302be 0x1e74061869d0282 0x23c34440c580da 0x1a74062879b018e) (w 0x23e036879d0186 0x15342fb809b0bf1 0x1b6c0f281088137 0x17406e816500c6)) (q (w 0x2c04d805d8d32 0xbcc1838099011e 0x1b402b801b002e 0x5e06480d70052) (w 0x176005806d00b9 0x1a0c0ea8283009d 0x11c18183870142 0x37c16080830a36))) (q (q (w 0x17e40d881a10dc2 0xc1c02e854d0bee 0x15c06b801b05e6 0x11e1c480c90052) (w 0x17bc3d684eb00b9 0xf400680bb0d5e 0xc023877b008a 0xa403680570036)) (q (w 0x112006c38901ae 0x34061808f060e 0xa4036879d00ae 0x122c0d8400d81ae) (w 0xe34006806b01aa 0x1b402b801b002e 0x3607580d70052 0x1cb200bc1110051)))) (q (q (q (w 0x1abc183817104ee 0x41c2b4816500ba 0x2dc05d80c300d6 0xa4036879d0036) (w 0x15c00b800d0926 0x5043d8404581ae 0x15a434c80d909fe 0x34022869d020e)) (q (w 0x5c014806d0036 0x28a006c0d700ae 0xe2c036869d0f3a 0x4bc0e340458036) (w 0x1a9c0db847d012e 0x196c36d86af060e 0xe437285ff0606 0x2c34c803b017e))) (q (q (w 0x6c34e80450006 0xe2a005c06d0f3a 0xdc01f40398036 0x694357826b060e) (w 0x3740eb816500ba 0x30c0358039020e 0x3400580b70176 0x1b43ce8057002e)) (q (w 0xa408780d70052 0x4a405e400b820a 0xdb4135400d8196 0x62400680550df6) (w 0x3600c80230286 0x3200bc5af04a5 0x6400b809508be 0x8d4244848f04d2))))) (q (q (q (q (w 0x120c0f180050266 0x50c2ba401780e6 0x120c244801902f2 0x1412e8089002e) (w 0x38400580f700e6 0x50c109401783c6 0x640b1817902aa 0x5c2448227046a)) (q (w 0x1cc002825d0906 0x78c0f2800b01ee 0xf201bc21b002f 0xcc0da811b00fe) (w 0x61c0ba85c30b82 0x5c01b8269029e 0x1412e802303c6 0x5e00580f700e6))) (q (q (w 0x3dc03981990031 0x4400c40338016 0xde00580f700e6 0x5e01b80170065) (w 0xbc09d87650289 0xcc1bc808b0f76 0x6c2f585f30bd2 0x6410180170b7a)) (q (w 0xce00580f700e6 0x6c2f980a90019 0x61c22f845708ba 0x2540ed873b0312) (w 0x1cc00c80050406 0x1eb402a400d8b7a 0xbbc00680b504d6 0x61c0a1802305da)))) (q (q (q (w 0x2540ed873b0312 0x1cc00c80050406 0x17a422f80e70b7a 0x80c04a801b0be6) (w 0x1cc00285bd0032 0x125c25d80f8801b 0x17bc0d88407019e 0x1214243804b0bee)) (q (w 0x17fc14385690db2 0x68c251802d04d2 0x254225800d075e 0x80c01981430272) (w 0x142fc80a10032 0x5c2de801b0bd6 0x10400580f700e6 0x2a006c00b01ee))) (q (q (w 0x74c0bc401784b6 0x1dc3cc81ed03d6 0x120c24480190406 0x27409c80848047) (w 0x8a016c1ed03d6 0x1cc00b800d000a 0x9742ba800b01ee 0x128c14340238016)) (q (w 0x74c09c8441075e 0x1dc3cc81ed03d6 0x8c2de80190406 0x1cc002800d002e) (w 0x1600d800b01ee 0x4ea005c4a102d5 0xaac18c400d8222 0x6f4108807b0332)))))) (q (q (q (q (q (w 0x1c4138811e802f 0x8e101873b04fe 0xc406081250df5 0x61c247814b001a) (w 0x136c00b845d08be 0x5040a18091046a 0x440f48139012a 0x45404e802d0222)) (q (w 0x7b2006c2030d8e 0x2fa008c1e90022 0x584059400f801e 0xc602c8004805b) (w 0x12019c08d0641 0x89403940378f9a 0x1e09a80068073 0x8b201dc1b30df5))) (q (q (w 0x80c021403d83fa 0x16a01fc12d0032 0x60c02f40438406 0x11600c820307c2) (w 0x1e7c12a808703d1 0x11e00c820308ca 0x10a01fc045007d 0xa12021c0190866)) (q (w 0xaa401d83e9002e 0x11ec00282dd055a 0x2e200bc0190406 0x1c3c004803306fe) (w 0x67c3b783628013 0xe943da84270712 0x11ec00b844b07a2 0xd6c1af832d0e52)))) (q (q (q (w 0x13cc28d834b0692 0x138427186a10d16 0x80c05282890376 0x199c08985690bfe) (w 0x179c2ce801904be 0x153402882f90bea 0xa400281170036 0x5c00440338222)) (q (w 0xcc2f6836b08f6 0x11943cf801b0bd2 0x44c08b80190406 0x2603a800505ba) (w 0x741e783ff0d85 0x1941408003003e 0x22c3dd8673005e 0x50c0a88799042e))) (q (q (w 0xb7400d85bd0bd2 0x80c232879f000a 0x44400480038032 0x4440d7854a8013) (w 0x240088143022e 0x2200bc0190406 0x8d4023401d891a 0x7e00c817d0e76)) (q (w 0x14424780370b8d 0xa403485cd0b96 0x7400f8197035e 0x1409f8143002e) (w 0x80c00480110222 0x3401140178032 0x3600b80090032 0x3411a848902f1))))) (q (q (q (q (w 0x80c0048011002e 0x2c02140098032 0x24101873b041e 0x128c0a4400b8032) (w 0x88401f803d008e 0x2c24180190406 0x120c004400b8012 0x2c08880028013)) (q (w 0x17f2001c19b0012 0x102004c55d03ee 0x17fa001c0730006 0x2e11585690462) (w 0x1ca006c44b03b1 0x12240054011802a 0x9343c28366802b 0x342fc40178192))) (q (q (w 0x34c24d81f10012 0x1484266853904c2 0x15a40d880f50a2a 0x1abc0ae81650bee) (w 0xd40308015032e 0xdd405b80ab0242 0xb541d380050036 0x124c00181430536)) (q (w 0x36064829b00a6 0x6c00683a9015d 0x12240a3400d802e 0x36056800d0b9e) (w 0x472008c0110301 0x56c0c98689039e 0x9c0818021004a 0x19ec1dc80110356)))) (q (q (q (w 0x3403e81430092 0x1416e8003002e 0x460838002801b 0x2dc26a400d801a) (w 0x12240068650802b 0xc41ea8376802f 0x12740ef83c28033 0x1a2c28381370312)) (q (w 0x1384271874301ca 0x156417284d500f2 0x404087804b00ce 0x8c400180050d32) (w 0x10241af82b6803b 0x127424d834903ee 0x133434584f304c2 0x7e27484e109c6))) (q (q (w 0x7c2a882f70001 0x89c36c82490392 0x6540cb855903ca 0x1840b281d7021e) (w 0x28405880b709aa 0xc5432485b5003a 0xc159801904da 0xe3424480110926)) (q (w 0x5c14480c90462 0x12342448653000a 0xc00980808003 0x158c000856e8027) (w 0xc08584890022 0x50401c40018026 0x374111801503de 0xc244800101b2))))))))) (q (q (q (q (w 0xfd2000c489013e 0x17f400484490896 0x1340de83130316 0xa2400380190bf6) (w 0x1bc07e802b005a 0x2ec05580fb01fe 0x1994001800506ea 0x4e00d85e90be6)) (q (w 0x42c004804d0921 0x65c27e84cd04c2 0x1a5c066800f064a 0x184015802d000e) (w 0x1994002800306ea 0xfbc005801b0be6 0xa7c1c082b6800f 0xcc40e682cd02e6))) (q (q (w 0x15441e1849d0936 0x142429c80ed01de 0x13ec30e84b909ca 0x14144832509fa) (w 0x50404980fd0412 0xb7400186c3026e 0x6c2f3859d0bea 0x29a004c3ef000a)) (q (w 0x1a2c2fd849b0386 0xb9401884e10626 0x24c2cf80fd0512 0x1c004804b00ce) (w 0x17d416e80030026 0x6c0d885690cca 0x124c000800b06ea 0x1415980c90022)))) (q (q (w 0x1e00683ef0a52 0x17e403c810f0a99 0x15a40018005000e 0x41ba801b0362) (w 0x43e080c90022 0xa000c07d0036 0x1964000c0010222 0x17ec24784830c82)) (q (w 0x1624480038036 0xa003c4870005 0x42ff400388fa 0x1c001801b0bde) (w 0xa 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h57 h80 h112 h125
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u95 := (R u31 Z1553 31)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1689675 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1426,(R u125 Z2746 125),Z4065⟩,⟨Z402,(R u98 (R Z1745 u66 66) 98),(R u127 (R u125 Z3153 125) 127),Z402⟩,⟨(R (R Z776 u95 95) u111 111),Z2040,Z3763,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1120 82),Z2309,Z3968,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u125 Z1491 125),Z2804,Z4090⟩,⟨Z512,(R u98 Z1826 98),(R u125 Z3210 125),Z512⟩,⟨(R u82 (R u65 Z866 65) 82),Z2102,Z3829,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1202,(R u112 (R u80 Z2476 80) 112),Z3987,Z1202⟩⟩,⟨⟨Z249,Z1541,(R u125 Z2945 125),(R Z4130 u57 57)⟩,⟨Z560,Z1893,Z3488,Z560⟩,⟨Z960,Z2170,Z3877,Z960⟩,⟨Z1274,(R (R Z2616 u55 55) u59 59),Z4021,Z1274⟩⟩,⟨⟨Z340,(R (R Z1632 u16 16) u64 64),Z3016,Z340⟩,⟨Z660,(R (R Z1982 u47 47) u55 55),Z3682,Z660⟩,⟨Z1052,Z2233,Z3935,Z1052⟩,⟨Z1370,Z2682,(R Z4047 u57 57),Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1438,Z2761,Z4069⟩,⟨(R u65 Z443 65),Z1763,(R u127 (R u125 Z3163 125) 127),(R u65 Z443 65)⟩,⟨(R u80 Z808 80),(R u112 Z2051 112),Z3789,(R u80 Z808 80)⟩,⟨Z1161,Z2329,Z3973,Z1161⟩⟩,⟨⟨Z139,Z1500,(R (R Z2881 u55 55) u64 64),(R Z4097 u57 57)⟩,⟨Z541,(R u98 Z1837 98),Z3317,Z541⟩,⟨(R u82 Z903 82),Z2115,Z3854,(R u82 Z903 82)⟩,⟨Z1215,Z2525,Z3996,Z1215⟩⟩,⟨⟨(R Z299 u66 66),Z1552,(R Z2962 u123 123),(R Z4147 u57 57)⟩,⟨(R Z590 u16 16),Z1905,Z3510,(R Z590 u16 16)⟩,⟨Z966,(R (R Z2195 u47 47) u59 59),Z3899,Z966⟩,⟨Z1288,(R (R Z2641 u119 119) u123 123),Z4027,Z1288⟩⟩,⟨⟨Z344,(R (R Z1654 u95 95) u128 128),(R (R Z3093 u59 59) u64 64),Z344⟩,⟨Z669,Z1991,Z3688,Z669⟩,⟨Z1065,(R u112 Z2254 112),Z3945,Z1065⟩,⟨(R (R Z1389 u95 95) u123 123),Z2696,Z4052,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1446,Z2781,Z4074⟩,⟨(R u65 Z450 65),Z1791,(R u125 Z3175 125),(R u65 Z450 65)⟩,⟨(R u112 (R u80 Z813 80) 112),Z2060,Z3805,(R u112 (R u80 Z813 80) 112)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u112 Z2356 112),Z3977,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z226 65),Z1516,Z2898,Z4108⟩,⟨Z550,Z1860,Z3339,Z550⟩,⟨(R u82 Z912 82),(R u34 Z2137 34),Z3861,(R u82 Z912 82)⟩,⟨Z1224,(R u34 (R u18 Z2557 18) 34),Z4007,Z1224⟩⟩,⟨⟨Z309,(R u63 (R u31 Z1563 31) 63),(R Z2989 u57 57),(R Z4155 u57 57)⟩,⟨Z625,(R u98 Z1936 98),Z3632,Z625⟩,⟨(R u82 Z998 82),Z2211,Z3905,(R u82 Z998 82)⟩,⟨(R u82 Z1319 82),Z2647,Z4033,(R u82 Z1319 82)⟩⟩,⟨⟨Z349,(R u98 (R u65 Z1692 65) 98),Z3112,Z349⟩,⟨(R Z697 u16 16),(R (R Z2010 u111 111) u119 119),Z3718,(R Z697 u16 16)⟩,⟨(R u18 Z1089 18),(R u112 Z2266 112),Z3960,(R u18 Z1089 18)⟩,⟨Z1394,Z2706,Z4057,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u125 Z1480 125),Z2794,Z4078⟩,⟨Z460,Z1796,(R (R Z3199 u61 61) u64 64),Z460⟩,⟨(R u80 Z824 80),(R Z2088 u57 57),Z3823,(R u80 Z824 80)⟩,⟨Z1191,(R u112 Z2369 112),Z3982,Z1191⟩⟩,⟨⟨(R u65 Z237 65),Z1530,(R (R Z2907 u119 119) u128 128),Z4120⟩,⟨Z556,Z1881,Z3458,Z556⟩,⟨Z948,(R u98 Z2157 98),Z3873,Z948⟩,⟨Z1262,(R u98 (R u82 Z2583 82) 98),Z4014,Z1262⟩⟩,⟨⟨Z331,(R u63 (R u31 Z1571 31) 63),Z3001,(R Z4166 u57 57)⟩,⟨Z656,(R u98 Z1950 98),Z3641,Z656⟩,⟨(R u82 Z1009 82),(R (R Z2222 u111 111) u123 123),(R Z3915 u57 57),(R u82 Z1009 82)⟩,⟨(R u82 Z1329 82),Z2665,Z4038,(R u82 Z1329 82)⟩⟩,⟨⟨Z372,(R u98 Z1731 98),(R (R Z3120 u123 123) u128 128),Z372⟩,⟨(R (R Z746 u16 16) u47 47),Z2021,Z3735,(R (R Z746 u16 16) u47 47)⟩,⟨(R u82 Z1108 82),(R (R Z2299 u47 47) u61 61),Z3964,(R u82 Z1108 82)⟩,⟨Z1414,(R u125 Z2734 125),Z4061,Z1414⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1427,(R Z2749 u119 119),Z4066⟩,⟨Z406,Z1746,(R u127 (R u125 Z3154 125) 127),Z406⟩,⟨(R u80 Z805 80),(R u112 Z2042 112),Z3784,(R u80 Z805 80)⟩,⟨Z1126,(R u125 Z2310 125),Z3969,Z1126⟩⟩,⟨⟨(R u65 Z128 65),(R u125 Z1492 125),Z2805,Z4092⟩,⟨Z516,(R u98 Z1827 98),(R u125 Z3212 125),Z516⟩,⟨(R u18 (R Z900 u2 2) 18),Z2103,Z3830,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1210,(R u112 (R u80 Z2479 80) 112),Z3988,Z1210⟩⟩,⟨⟨Z261,Z1549,Z2948,Z4142⟩,⟨Z568,Z1894,Z3491,Z568⟩,⟨Z961,(R (R Z2191 u47 47) u59 59),Z3879,Z961⟩,⟨Z1277,(R (R Z2619 u55 55) u59 59),Z4022,Z1277⟩⟩,⟨⟨Z341,(R u80 Z1644 80),Z3017,Z341⟩,⟨Z666,(R (R Z1983 u47 47) u55 55),Z3683,Z666⟩,⟨Z1053,Z2239,(R Z3937 u57 57),Z1053⟩,⟨Z1375,Z2690,Z4049,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1441,Z2767,Z4071⟩,⟨(R u65 Z446 65),Z1766,(R u127 (R u125 Z3164 125) 127),(R u65 Z446 65)⟩,⟨(R u112 (R u80 Z810 80) 112),Z2053,Z3791,(R u112 (R u80 Z810 80) 112)⟩,⟨Z1167,Z2336,Z3974,Z1167⟩⟩,⟨⟨Z158,Z1503,(R (R Z2883 u55 55) u64 64),(R Z4098 u57 57)⟩,⟨Z544,(R u98 Z1839 98),Z3328,Z544⟩,⟨(R u82 Z906 82),Z2117,Z3858,(R u82 Z906 82)⟩,⟨Z1216,Z2537,Z3998,Z1216⟩⟩,⟨⟨Z300,(R u63 (R u31 Z1557 31) 63),Z2965,(R Z4148 u57 57)⟩,⟨(R u80 Z598 80),(R u34 Z1922 34),Z3512,(R u80 Z598 80)⟩,⟨Z967,(R (R Z2196 u47 47) u59 59),Z3900,Z967⟩,⟨(R u18 Z1303 18),(R (R Z2642 u119 119) u123 123),Z4029,(R u18 Z1303 18)⟩⟩,⟨⟨Z345,(R u34 (R u1 Z1666 1) 34),(R (R Z3094 u59 59) u64 64),Z345⟩,⟨Z671,(R (R Z2005 u111 111) u119 119),Z3697,Z671⟩,⟨Z1072,(R u112 Z2255 112),Z3946,Z1072⟩,⟨(R (R Z1390 u95 95) u123 123),Z2697,Z4053,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1447,Z2782,Z4075⟩,⟨(R u65 Z452 65),Z1792,Z3177,(R u65 Z452 65)⟩,⟨(R u112 (R u80 Z819 80) 112),Z2064,Z3806,(R u112 (R u80 Z819 80) 112)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u112 Z2357 112),(R Z3978 u57 57),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),Z1519,Z2901,(R Z4111 u57 57)⟩,⟨Z551,Z1866,Z3341,Z551⟩,⟨(R u82 Z914 82),(R u98 Z2145 98),Z3862,(R u82 Z914 82)⟩,⟨Z1226,(R u34 (R u18 Z2560 18) 34),Z4010,Z1226⟩⟩,⟨⟨Z310,(R u63 (R u31 Z1566 31) 63),Z2992,(R Z4159 u57 57)⟩,⟨Z628,(R u98 Z1937 98),Z3635,Z628⟩,⟨(R u82 Z999 82),(R (R Z2217 u111 111) u123 123),Z3907,(R u82 Z999 82)⟩,⟨(R u82 Z1323 82),Z2652,Z4034,(R u82 Z1323 82)⟩⟩,⟨⟨Z353,(R u98 (R u65 Z1694 65) 98),Z3117,Z353⟩,⟨(R u80 Z701 80),Z2011,Z3719,(R u80 Z701 80)⟩,⟨(R u18 Z1095 18),(R u112 Z2268 112),Z3961,(R u18 Z1095 18)⟩,⟨Z1410,(R (R Z2722 u55 55) u61 61),Z4058,Z1410⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u125 Z1482 125),Z2795,Z4080⟩,⟨Z471,(R u34 Z1801 34),(R (R Z3200 u61 61) u64 64),Z471⟩,⟨(R u82 (R u65 Z859 65) 82),Z2091,Z3826,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1198,(R u112 Z2370 112),Z3984,Z1198⟩⟩,⟨⟨(R u65 Z238 65),Z1538,(R (R Z2909 u119 119) u128 128),(R Z4121 u57 57)⟩,⟨Z557,Z1882,Z3460,Z557⟩,⟨Z950,(R u98 Z2158 98),Z3874,Z950⟩,⟨Z1264,(R u98 (R u82 Z2586 82) 98),Z4017,Z1264⟩⟩,⟨⟨Z332,(R u63 (R u31 Z1572 31) 63),Z3003,Z332⟩,⟨Z657,Z1955,Z3661,Z657⟩,⟨(R u82 Z1011 82),Z2223,Z3919,(R u82 Z1011 82)⟩,⟨(R u82 Z1332 82),Z2678,Z4040,(R u82 Z1332 82)⟩⟩,⟨⟨(R Z375 u16 16),(R u98 Z1735 98),(R (R Z3122 u123 123) u128 128),(R Z375 u16 16)⟩,⟨(R u80 Z751 80),Z2027,Z3738,(R u80 Z751 80)⟩,⟨(R u82 Z1109 82),(R (R Z2300 u47 47) u61 61),Z3965,(R u82 Z1109 82)⟩,⟨Z1421,(R u125 Z2735 125),(R Z4062 u57 57),Z1421⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1429,Z2753,Z4067⟩,⟨(R u65 Z434 65),Z1752,(R u127 (R u125 Z3161 125) 127),(R u65 Z434 65)⟩,⟨(R u80 Z806 80),Z2043,Z3786,(R u80 Z806 80)⟩,⟨Z1129,Z2311,Z3970,Z1129⟩⟩,⟨⟨(R u65 Z129 65),(R u125 Z1493 125),Z2859,Z4093⟩,⟨Z519,(R u98 Z1828 98),Z3220,Z519⟩,⟨(R u82 Z901 82),Z2106,Z3832,(R u82 Z901 82)⟩,⟨Z1212,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3992,Z1212⟩⟩,⟨⟨Z262,Z1550,(R u125 Z2956 125),Z4143⟩,⟨Z573,Z1899,Z3495,Z573⟩,⟨Z962,(R (R Z2193 u47 47) u59 59),Z3881,Z962⟩,⟨Z1285,(R (R Z2620 u55 55) u59 59),Z4023,Z1285⟩⟩,⟨⟨Z342,(R u80 Z1646 80),Z3071,Z342⟩,⟨Z667,(R (R Z1984 u47 47) u55 55),Z3684,Z667⟩,⟨Z1063,Z2243,Z3940,Z1063⟩,⟨Z1381,Z2691,Z4050,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1443,Z2768,Z4072⟩,⟨(R u65 Z447 65),Z1777,(R u127 (R u125 Z3165 125) 127),(R u65 Z447 65)⟩,⟨(R u80 Z811 80),(R u112 Z2054 112),Z3792,(R u80 Z811 80)⟩,⟨(R Z1176 u95 95),Z2339,Z3975,(R Z1176 u95 95)⟩⟩,⟨⟨(R Z191 u66 66),Z1504,(R (R Z2884 u55 55) u64 64),Z4100⟩,⟨Z546,(R u98 Z1841 98),Z3333,Z546⟩,⟨(R u82 Z907 82),(R u34 Z2119 34),Z3859,(R u82 Z907 82)⟩,⟨Z1217,Z2538,Z4004,Z1217⟩⟩,⟨⟨Z304,(R u63 (R u31 Z1560 31) 63),Z2977,Z4150⟩,⟨Z618,(R u34 Z1924 34),Z3619,Z618⟩,⟨Z995,Z2200,Z3902,Z995⟩,⟨(R u18 Z1308 18),(R (R Z2645 u119 119) u123 123),Z4030,(R u18 Z1308 18)⟩⟩,⟨⟨Z346,(R u34 (R u1 Z1668 1) 34),(R (R Z3096 u59 59) u64 64),Z346⟩,⟨(R Z694 u16 16),(R (R Z2008 u111 111) u119 119),Z3703,(R Z694 u16 16)⟩,⟨Z1074,Z2257,Z3948,Z1074⟩,⟨(R (R Z1392 u95 95) u123 123),Z2699,Z4054,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u31 Z1461 31),Z2783,(R Z4076 u57 57)⟩,⟨Z455,Z1794,Z3196,Z455⟩,⟨(R u112 (R u80 Z822 80) 112),Z2065,Z3809,(R u112 (R u80 Z822 80) 112)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u112 Z2367 112),Z3979,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),Z1527,Z2904,Z4114⟩,⟨Z554,Z1872,Z3399,Z554⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2148 98),Z3864,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1231,(R u34 (R u18 Z2561 18) 34),(R Z4011 u57 57),Z1231⟩⟩,⟨⟨Z328,(R u63 (R u31 Z1568 31) 63),Z2994,(R Z4162 u57 57)⟩,⟨Z633,(R u98 Z1943 98),Z3637,Z633⟩,⟨(R u82 Z1000 82),(R (R Z2219 u111 111) u123 123),Z3912,(R u82 Z1000 82)⟩,⟨(R u82 Z1325 82),Z2655,Z4035,(R u82 Z1325 82)⟩⟩,⟨⟨Z356,(R u98 (R u65 Z1695 65) 98),(R (R Z3118 u123 123) u128 128),Z356⟩,⟨Z722,Z2015,Z3721,Z722⟩,⟨(R u82 Z1103 82),Z2276,Z3962,(R u82 Z1103 82)⟩,⟨Z1411,(R (R Z2724 u55 55) u61 61),Z4059,Z1411⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u125 Z1483 125),Z2800,Z4082⟩,⟨(R Z507 u66 66),(R u34 Z1810 34),(R (R Z3201 u61 61) u64 64),(R Z507 u66 66)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2093,Z3827,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1199,Z2380,Z3985,Z1199⟩⟩,⟨⟨(R u65 Z239 65),Z1539,(R (R Z2910 u119 119) u128 128),Z4127⟩,⟨Z558,Z1887,Z3464,Z558⟩,⟨Z951,(R u98 Z2160 98),Z3875,Z951⟩,⟨Z1265,(R u98 (R u82 Z2587 82) 98),Z4018,Z1265⟩⟩,⟨⟨Z334,(R u63 (R u31 Z1573 31) 63),Z3004,Z334⟩,⟨Z658,Z1958,Z3665,Z658⟩,⟨Z1023,Z2227,Z3924,Z1023⟩,⟨Z1337,Z2679,Z4045,Z1337⟩⟩,⟨⟨(R u80 Z388 80),(R u98 Z1736 98),(R u127 (R u125 Z3151 125) 127),(R u80 Z388 80)⟩,⟨(R u80 Z752 80),Z2030,Z3741,(R u80 Z752 80)⟩,⟨(R u82 Z1113 82),(R (R Z2302 u47 47) u61 61),Z3966,(R u82 Z1113 82)⟩,⟨Z1424,Z2736,Z4063,Z1424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1433,Z2755,Z4068⟩,⟨(R u65 Z437 65),Z1754,(R u127 (R u125 Z3162 125) 127),(R u65 Z437 65)⟩,⟨(R u112 (R u80 Z807 80) 112),(R u112 Z2045 112),Z3787,(R u112 (R u80 Z807 80) 112)⟩,⟨Z1156,(R Z2324 u111 111),Z3971,Z1156⟩⟩,⟨⟨(R u65 Z130 65),(R Z1494 u95 95),(R (R Z2880 u55 55) u64 64),Z4096⟩,⟨Z521,(R u98 Z1836 98),(R Z3229 u128 128),Z521⟩,⟨(R u82 Z902 82),Z2112,Z3848,(R u82 Z902 82)⟩,⟨Z1213,Z2488,Z3994,Z1213⟩⟩,⟨⟨(R Z295 u66 66),Z1551,(R u125 Z2957 125),Z4146⟩,⟨(R Z588 u16 16),Z1903,Z3496,(R Z588 u16 16)⟩,⟨Z963,(R Z2194 u59 59),Z3897,Z963⟩,⟨Z1286,Z2630,Z4024,Z1286⟩⟩,⟨⟨Z343,(R u80 Z1649 80),(R (R Z3092 u59 59) u64 64),Z343⟩,⟨Z668,Z1985,Z3686,Z668⟩,⟨Z1064,(R u112 Z2250 112),Z3942,Z1064⟩,⟨(R Z1388 u95 95),Z2695,Z4051,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1445,Z2778,Z4073⟩,⟨(R u65 Z449 65),Z1789,(R u127 (R u125 Z3166 125) 127),(R u65 Z449 65)⟩,⟨(R u112 (R u80 Z812 80) 112),Z2056,Z3801,(R u112 (R u80 Z812 80) 112)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2348,Z3976,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),Z1510,Z2897,Z4103⟩,⟨Z548,Z1852,Z3335,Z548⟩,⟨(R u82 Z910 82),(R u34 Z2126 34),Z3860,(R u82 Z910 82)⟩,⟨Z1223,Z2539,Z4006,Z1223⟩⟩,⟨⟨Z307,(R u63 (R u31 Z1562 31) 63),Z2978,Z4153⟩,⟨Z622,(R u98 Z1932 98),Z3620,Z622⟩,⟨(R u82 Z997 82),Z2205,Z3903,(R u82 Z997 82)⟩,⟨(R u82 Z1316 82),(R (R Z2646 u119 119) u123 123),(R Z4031 u57 57),(R u82 Z1316 82)⟩⟩,⟨⟨Z348,(R u98 (R u65 Z1689 65) 98),Z3111,Z348⟩,⟨(R Z695 u16 16),(R (R Z2009 u111 111) u119 119),Z3716,(R Z695 u16 16)⟩,⟨Z1076,(R u112 Z2261 112),(R Z3958 u57 57),Z1076⟩,⟨(R (R Z1393 u95 95) u123 123),Z2700,Z4055,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z88,Z1478,Z2793,Z4077⟩,⟨Z459,Z1795,(R (R Z3198 u61 61) u64 64),Z459⟩,⟨(R u112 (R u80 Z823 80) 112),Z2077,Z3813,(R u112 (R u80 Z823 80) 112)⟩,⟨Z1182,(R u112 Z2368 112),Z3980,Z1182⟩⟩,⟨⟨(R u65 Z233 65),Z1528,(R (R Z2906 u119 119) u128 128),Z4119⟩,⟨Z555,Z1875,Z3439,Z555⟩,⟨Z917,(R u98 Z2151 98),Z3866,Z917⟩,⟨Z1234,(R u98 (R u82 Z2577 82) 98),(R Z4012 u57 57),Z1234⟩⟩,⟨⟨Z329,(R u63 (R u31 Z1569 31) 63),Z2995,(R Z4165 u57 57)⟩,⟨Z646,(R u98 Z1948 98),Z3639,Z646⟩,⟨(R u82 Z1007 82),(R (R Z2221 u111 111) u123 123),Z3913,(R u82 Z1007 82)⟩,⟨(R u82 Z1328 82),Z2656,Z4037,(R u82 Z1328 82)⟩⟩,⟨⟨Z369,(R u34 (R Z1729 u2 2) 34),(R (R Z3119 u123 123) u128 128),Z369⟩,⟨Z724,Z2018,Z3733,Z724⟩,⟨(R u82 Z1107 82),(R (R Z2297 u47 47) u61 61),Z3963,(R u82 Z1107 82)⟩,⟨Z1413,(R (R Z2726 u55 55) u61 61),Z4060,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1490,Z2802,Z4084⟩,⟨(R Z511 u66 66),(R u34 Z1811 34),(R u125 Z3209 125),(R Z511 u66 66)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2094,Z3828,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1201,(R u112 (R u80 Z2474 80) 112),Z3986,Z1201⟩⟩,⟨⟨Z244,Z1540,(R u125 Z2944 125),Z4128⟩,⟨Z559,Z1892,Z3467,Z559⟩,⟨Z952,Z2166,Z3876,Z952⟩,⟨Z1273,Z2594,Z4019,Z1273⟩⟩,⟨⟨Z336,Z1606,Z3007,Z336⟩,⟨Z659,(R (R Z1979 u47 47) u55 55),Z3680,Z659⟩,⟨Z1051,Z2232,Z3925,Z1051⟩,⟨Z1369,Z2681,Z4046,Z1369⟩⟩,⟨⟨(R u80 Z399 80),(R u98 Z1739 98),(R u127 (R u125 Z3152 125) 127),(R u80 Z399 80)⟩,⟨(R u80 Z755 80),(R u112 Z2039 112),Z3756,(R u80 Z755 80)⟩,⟨(R u82 Z1115 82),(R u125 Z2308 125),Z3967,(R u82 Z1115 82)⟩,⟨Z1425,(R u125 Z2744 125),Z4064,Z1425⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
