import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2535520 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 132503030849709) (lf 1540279456911474758) (lf 3547567)) (node (lf 7674566190327676371080) (lf 66524816023593) (lf 121510733389981) (lf 128653061865496)) (node (lf 102814874558611) (lf 1679561) (lf 129207784521898) (lf 126458199326806)) (node (lf 819750800968704134) (lf 1695823) (lf 134706483601589) (lf 819750800968704134))) (node (node (lf 7305658333200028598407) (lf 63225878470707) (lf 66526426882121) (lf 3539291)) (node (lf 12013756563) (lf 1414163272303001642) (lf 1585320401054597152) (lf 1425454)) (node (lf 103914386137229) (lf 963883583378350214) (lf 925799) (lf 138553498501216)) (node (lf 58827831894059) (lf 123709085573325) (lf 2072701) (lf 58827831894059))) (node (node (lf 10403045515) (lf 1089973376620322962) (lf 123709622395033) (lf 3424627)) (node (lf 100615582834823) (lf 68723839311901) (lf 128108608643239) (lf 128654538260526)) (node (lf 35736342700049) (lf 1663051) (lf 62129722695729) (lf 35736342700049)) (node (lf 3288703019) (lf 8855446076609906933904) (lf 2040001) (lf 3288703019))) (node (node (lf 96216999387275) (lf 1396146674501828630) (lf 120960977617050) (lf 83572547584016)) (node (lf 119307280507017) (lf 9298023808194401697964) (lf 1117024664621465768) (lf 113262583201856)) (node (lf 1417385) (lf 1053962173263995018) (lf 134706483716307) (lf 1417385)) (node (lf 3288719403) (lf 1089988771796639890) (lf 3277107) (lf 3288719403)))) (node (node (node (lf 9799024774) (lf 106114751783057) (lf 119311441748167) (lf 3162443)) (node (lf 7674638256168252833928) (lf 136901614297269) (lf 139103322218701) (lf 138548666662936)) (node (lf 120409073885339) (lf 1630279) (lf 139104396091627) (lf 123159932829786)) (node (lf 11879653543) (lf 114912858300615) (lf 1135043461982617780) (lf 11879653543))) (node (node (lf 92919001325703) (lf 100617462112403) (lf 66526963769369) (lf 3440993)) (node (lf 86321931657363) (lf 103916399648939) (lf 1013430876934635680) (lf 1687630)) (node (lf 6936696433977169445004) (lf 7047094345) (lf 876623) (lf 136354877866086)) (node (lf 129204361732267) (lf 132505178595529) (lf 1711436585126035516) (lf 129204361732267))) (node (node (lf 13624369291) (lf 12685058227) (lf 1794139) (lf 3375481)) (node (lf 118209782145159) (lf 106115557187741) (lf 127558852821158) (lf 128655075131446)) (node (lf 88521223381137) (lf 129206509478091) (lf 16175177905) (lf 88521223381137)) (node (lf 11879686315) (lf 12470512453668838203410) (lf 1135043461647171776) (lf 11879686315))) (node (node (lf 113811198713999) (lf 828762948696850582) (lf 1810525) (lf 123154966773776)) (node (lf 119309428007061) (lf 9298023808193998979228) (lf 1925227) (lf 131954281152576)) (node (lf 1368103) (lf 7315529805) (lf 134156727894194) (lf 1368103)) (node (lf 96768768688294) (lf 14564368595) (lf 3522871) (lf 96768768688294)))) (node (node (node (lf 11208302727) (lf 132503030833297) (lf 118761685926086) (lf 3408215)) (node (lf 3422773267) (lf 136901614297257) (lf 9298167940976811344076) (lf 113260167282716)) (node (lf 981870491076804746) (lf 113812943986823) (lf 139104127639725) (lf 133055537627226)) (node (lf 12416589993) (lf 936862535504150670) (lf 1693419988130136120) (lf 12416589993))) (node (node (lf 900812294115631238) (lf 133602810945683) (lf 123709622509769) (lf 3260771)) (node (lf 117108525703317) (lf 103366643826842) (lf 15705358563) (lf 1884262)) (node (lf 8117414155484147122316) (lf 13490512009) (lf 647215) (lf 136355146301546)) (node (lf 102816082649227) (lf 132505178595473) (lf 139104664395965) (lf 102816082649227))) (node (node (lf 95117487743115) (lf 12416622741) (lf 1558296054712582170) (lf 3539321)) (node (lf 963870386017198214) (lf 139100906021037) (lf 13282160193960348811304) (lf 119859250413626)) (node (lf 123705863938193) (lf 129206375243915) (lf 132506789224625) (lf 123705863938193)) (node (lf 12685025453) (lf 133605361361107) (lf 3514795) (lf 12685025453))) (node (node (lf 927820697673220230) (lf 101167352037526) (lf 68725987057693) (lf 136349106503696)) (node (lf 7969822190145161576596) (lf 1441187618644951072) (lf 130307900334283) (lf 123159127523406)) (node (lf 127005338443943) (lf 13758980237) (lf 2007157) (lf 127005338443943)) (node (lf 1450033) (lf 14832836821) (lf 3506491) (lf 1450033)))) (node (node (node (lf 13355835527) (lf 8855301943827497320592) (lf 1777753) (lf 3359067)) (node (lf 14161191059) (lf 136901614182553) (lf 53332555800609) (lf 128653330300956)) (node (lf 51129505521691) (lf 127008023109831) (lf 1135039063399415980) (lf 128657893703776)) (node (lf 15637881001) (lf 1712209) (lf 136905641238713) (lf 15637881001))) (node (node (lf 9597722763) (lf 133603213598867) (lf 119311441666201) (lf 3309933)) (node (lf 47832447000599) (lf 35738222026781) (lf 7047274595) (lf 2031736)) (node (lf 53328528777241) (lf 15638143177) (lf 7584194609) (lf 138554572243056)) (node (lf 837765199746654346) (lf 132505178546321) (lf 2072801) (lf 837765199746654346))) (node (node (lf 95118293082253) (lf 16443154581) (lf 121510733373595) (lf 3416479)) (node (lf 101715094462613) (lf 139101174472877) (lf 136904835915977) (lf 131953878499386)) (node (lf 1008911880453062808) (lf 129207314768011) (lf 1666395641519816786) (lf 1008911880453062808)) (node (lf 15906349229) (lf 120410953375891) (lf 3227941) (lf 15906349229))) (node (node (lf 114910844559501) (lf 66524816023607) (lf 123709890977949) (lf 105563317338136)) (node (lf 1269787) (lf 12953526433) (lf 129758144512202) (lf 133054732320846)) (node (lf 100617059360903) (lf 15906611405) (lf 136905641320661) (lf 100617059360903)) (node (lf 62126769446959) (lf 16443416725) (lf 3408193) (lf 62126769446959))))) (node (node (node (node (lf 1138823) (lf 106114751783081) (lf 1540279456911474710) (lf 3178821)) (node (lf 7674638247921714299016) (lf 66524816023577) (lf 139103053766813) (lf 131951596797976)) (node (lf 120407060603027) (lf 1745097) (lf 1941613) (lf 128657222615126)) (node (lf 1035923583082487942) (lf 5436465227) (lf 1135043461982863572) (lf 1035923583082487942))) (node (node (lf 84122371432583) (lf 11289668611578937106450) (lf 66526426882073) (lf 3318163)) (node (lf 14161240211) (lf 1414163272303001626) (lf 15101305049) (lf 1490998)) (node (lf 121506572181645) (lf 1035941177416278150) (lf 925775) (lf 128658296356966)) (node (lf 10994736874783114616842) (lf 132505178595533) (lf 1711436585663037532) (lf 10994736874783114616842))) (node (node (lf 11476787339) (lf 3825639475) (lf 136903761928345) (lf 3506547)) (node (lf 118207768879239) (lf 68723570745373) (lf 128108608413863) (lf 131953073193006)) (node (lf 53328528744465) (lf 58829979639883) (lf 16175177961) (lf 53328528744465)) (node (lf 7315234859) (lf 8855446076609772716176) (lf 1974497) (lf 7315234859))) (node (node (lf 113809185431691) (lf 1396146124410372118) (lf 120960977551514) (lf 85771570872336)) (node (lf 119309428007063) (lf 9298023808194401697948) (lf 1080992019110232232) (lf 119859653066816)) (node (lf 1482921) (lf 1053962173398212746) (lf 134706483585203) (lf 1482921)) (node (lf 97318524510351) (lf 1089990970819895442) (lf 3359031) (lf 97318524510351)))) (node (node (node (lf 4764917767) (lf 132504104607919) (lf 119311441748119) (lf 3342667)) (node (lf 1204243) (lf 106115288719529) (lf 123709890863261) (lf 1277980)) (node (lf 120409073868947) (lf 12027736546106405347334) (lf 132507057873101) (lf 126458467762266)) (node (lf 12416524455) (lf 114912858300559) (lf 2039929) (lf 12416524455))) (node (node (lf 110511187370119) (lf 133602945179827) (lf 123709622509781) (lf 3490145)) (node (lf 99516071190675) (lf 103916399648923) (lf 1859683) (lf 1753174)) (node (lf 8117288054694580748428) (lf 14027399367) (lf 876591) (lf 138553901154406)) (node (lf 102815948431499) (lf 114912858284177) (lf 16980549869) (lf 102815948431499))) (node (node (lf 13624500363) (lf 12148170901) (lf 1558296054712647754) (lf 3408249)) (node (lf 819738705199775878) (lf 103916399665309) (lf 127558852591782) (lf 131953610063926)) (node (lf 106113677893785) (lf 113813212455051) (lf 132507057660081) (lf 106113677893785)) (node (lf 12684992683) (lf 120410953392339) (lf 3293443) (lf 12684992683))) (node (node (lf 113811198697611) (lf 101167352135846) (lf 68725987057755) (lf 126453501706256)) (node (lf 119309428007049) (lf 1441187618913452080) (lf 7315742763) (lf 133053792796736)) (node (lf 56628540203047) (lf 14027432139) (lf 134156727763122) (lf 56628540203047)) (node (lf 96768768688270) (lf 14832804051) (lf 3359035) (lf 96768768688270)))) (node (node (node (lf 13355786375) (lf 106114751733905) (lf 118761685926038) (lf 3424599)) (node (lf 10134659219) (lf 136901614297241) (lf 9298154428528259072156) (lf 119857237147676)) (node (lf 981886983818403986) (lf 127008023060679) (lf 130307900154029) (lf 136354072559706)) (node (lf 11879653513) (lf 114363102478478) (lf 1693419987324829752) (lf 11879653513))) (node (node (lf 900812294652502150) (lf 102816619585683) (lf 136904298930391) (lf 3309923)) (node (lf 954862087250813074) (lf 103366643761306) (lf 16242229475) (lf 1917034)) (node (lf 8117414157133615890572) (lf 14564335817) (lf 1974385) (lf 138554169589866)) (node (lf 129205167055019) (lf 123709085556881) (lf 1139544861982818492) (lf 129205167055019))) (node (node (lf 112709673787531) (lf 16443187381) (lf 1558295504352788506) (lf 3187075)) (node (lf 963870385950048390) (lf 139100906021021) (lf 136905372803303) (lf 123157785346106)) (node (lf 106113677861009) (lf 129207314800843) (lf 16174948529) (lf 106113677861009)) (node (lf 11879686285) (lf 120410819158163) (lf 3547567) (lf 11879686285))) (node (node (lf 927837190347636870) (lf 100617260679318) (lf 123709890978005) (lf 138548129792016)) (node (lf 7969822186296669536392) (lf 12953559225) (lf 130307900334251) (lf 126457662455886)) (node (lf 100616656707719) (lf 14832771277) (lf 68727597867123) (lf 100616656707719)) (node (lf 35737416622125) (lf 16443449557) (lf 3522875) (lf 35737416622125)))) (node (node (node (lf 11208417415) (lf 8855301943827497287824) (lf 66526426882133) (lf 3391835)) (node (lf 10403111059) (lf 9150418326558640242840) (lf 1585320401323098192) (lf 133051376877596)) (node (lf 103914386186389) (lf 118211393151111) (lf 1135037413930401964) (lf 131956428636256)) (node (lf 15637749897) (lf 62128917192783) (lf 16712016057) (lf 15637749897))) (node (node (lf 10403029131) (lf 837769598330101906) (lf 136903762043033) (lf 3285391)) (node (lf 47832446984199) (lf 68723839311931) (lf 7047274567) (lf 2064508)) (node (lf 35736342732817) (lf 14564270217) (lf 7584161873) (lf 136355683172466)) (node (lf 1053944579064430763) (lf 132506252353681) (lf 2072769) (lf 1053944579064430763))) (node (node (lf 112710479126669) (lf 9002857885867424759956) (lf 120410684874907) (lf 3441021)) (node (lf 119307280507029) (lf 139101174472861) (lf 136904835915945) (lf 133053390143546)) (node (lf 1008911880453062800) (lf 1053962173398221003) (lf 1666395641519816754) (lf 1008911880453062800)) (node (lf 15906218125) (lf 133605092909203) (lf 3326245) (lf 15906218125))) (node (node (lf 114910844559497) (lf 66524279136297) (lf 139103053766869) (lf 117657945423896)) (node (lf 50031738724379) (lf 869298094524989600) (lf 129758144512170) (lf 136353267253326)) (node (lf 127005875364007) (lf 14832738445) (lf 136905641320629) (lf 127005875364007)) (node (lf 62126769446929) (lf 9003002018649834406036) (lf 3440961) (lf 62126769446929))))) (node (node (node (node (lf 1204359) (lf 97318524493969) (lf 1540279456911376406) (lf 3293509)) (node (lf 7674638256168252850316) (lf 106115288719541) (lf 139103322218709) (lf 133051108442136)) (node (lf 102814874558603) (lf 1745101) (lf 68727060930667) (lf 131955757547606)) (node (lf 1035927981128999046) (lf 5436465223) (lf 1117027414004367540) (lf 1035927981128999046))) (node (node (lf 92918464454791) (lf 11289920813158069854226) (lf 66526963769429) (lf 3375457)) (node (lf 14161436819) (lf 1414163272302936090) (lf 15101305041) (lf 1523770)) (node (lf 121508719730837) (lf 1035945575462789254) (lf 925743) (lf 131956831289446)) (node (lf 102816082665643) (lf 114912858316945) (lf 1711436585663037500) (lf 102816082665643))) (node (node (lf 13624270987) (lf 4094107701) (lf 9150593986187843240136) (lf 3539315)) (node (lf 118209782161559) (lf 106115557187765) (lf 127008828350631) (lf 113261912113206)) (node (lf 53330676293657) (lf 12175328513094859710474) (lf 132507057856689) (lf 53330676293657)) (node (lf 7315267629) (lf 1728595) (lf 1974465) (lf 7315267629))) (node (node (lf 96216999387271) (lf 101717107957911) (lf 990912328639266970) (lf 1179664)) (node (lf 101715094446217) (lf 9298023808194401632412) (lf 1117020816129196200) (lf 126456722931776)) (node (lf 1482925) (lf 1679437) (lf 133605898215603) (lf 1482925)) (node (lf 96218744414351) (lf 1089990970954113170) (lf 3408183) (lf 96218744414351)))) (node (node (node (lf 9597689991) (lf 132503030849681) (lf 119311441649815) (lf 3162451)) (node (lf 1812127763) (lf 106115288719513) (lf 139103053717661) (lf 102265050841116)) (node (lf 120409073868939) (lf 118211393167559) (lf 132507057873069) (lf 128657491050586)) (node (lf 11342766217) (lf 113813078204559) (lf 1693419988130267224) (lf 11342766217))) (node (node (lf 92919001391241) (lf 102816485367955) (lf 136903762043093) (lf 3514795)) (node (lf 117108257235091) (lf 103916399583387) (lf 194620672491619) (lf 1785946)) (node (lf 8117414157133615939732) (lf 14564270279) (lf 843855) (lf 131957099724906)) (node (lf 129205167038635) (lf 132506252353743) (lf 16980549821) (lf 129205167038635))) (node (node (lf 7453250302387237781643) (lf 16443154611) (lf 12765561280206010400794) (lf 3424633)) (node (lf 963853893275631750) (lf 139100906021045) (lf 127008761233574) (lf 105565599039546)) (node (lf 123705863938201) (lf 129207314784459) (lf 16175145169) (lf 123705863938201)) (node (lf 11611234445) (lf 133605092925651) (lf 3326211) (lf 11611234445))) (node (node (lf 113811198697607) (lf 101167352135830) (lf 53332555816989) (lf 131951059927056)) (node (lf 6789122479188201341064) (lf 1441187618913452064) (lf 59930565173323) (lf 136352327729216)) (node (lf 100617059377319) (lf 14832738507) (lf 1099011914909499570) (lf 100617059377319)) (node (lf 96768768655502) (lf 16443416787) (lf 3391803) (lf 96768768655502)))) (node (node (node (lf 10134610055) (lf 132503030800529) (lf 118761685827734) (lf 3490135)) (node (lf 10403094675) (lf 106115288703129) (lf 9298167940976408625308) (lf 123155772080156)) (node (lf 981886983818403978) (lf 118210990497927) (lf 132507057627309) (lf 138553095848026)) (node (lf 15637815465) (lf 114363102445710) (lf 16712114361) (lf 15637815465))) (node (node (lf 1138699) (lf 133603213631667) (lf 123709622509721) (lf 3342697)) (node (lf 954862087519248530) (lf 102816283967642) (lf 16242262243) (lf 1966192)) (node (lf 1318945) (lf 15638077641) (lf 7584194665) (lf 133057014022256)) (node (lf 129204361715851) (lf 132505178579089) (lf 2072825) (lf 129204361715851))) (node (node (lf 95118293049483) (lf 12685058197) (lf 121510733439179) (lf 3375485)) (node (lf 1253401) (lf 106115557138589) (lf 132506789404873) (lf 126456320278586)) (node (lf 123705863905425) (lf 120410416439435) (lf 1085497268139327664) (lf 123705863905425)) (node (lf 15906250925) (lf 133604958691475) (lf 3383707) (lf 15906250925))) (node (node (lf 97316511015049) (lf 1515577) (lf 123709890977997) (lf 1245208)) (node (lf 7969822190145161576584) (lf 12953559217) (lf 130307900137643) (lf 128656685744206)) (node (lf 127005875314855) (lf 15906513101) (lf 68727597867061) (lf 127005875314855)) (node (lf 35737416622121) (lf 16443482325) (lf 3350935) (lf 35737416622121)))) (node (node (node (lf 13355901063) (lf 8855301943827363070096) (lf 66526963769431) (lf 3440987)) (node (lf 12013723795) (lf 9150449853405299277976) (lf 1585320401323098144) (lf 136349911810076)) (node (lf 121506572230797) (lf 127007486173319) (lf 1135039063399170220) (lf 133055940280416)) (node (lf 8560118009301034123400) (lf 53331750412305) (lf 136904835801273) (lf 8560118009301034123400))) (node (node (lf 11476770955) (lf 1089971177462849682) (lf 123709622493337) (lf 3359091)) (node (lf 100615582834835) (lf 68723570860061) (lf 6913024071) (lf 105564793733166)) (node (lf 53328528777233) (lf 15638012041) (lf 7584161841) (lf 138554706460786)) (node (lf 1053937981860438154) (lf 8855446076609906966728) (lf 2040049) (lf 1053937981860438154))) (node (node (lf 918828891648401546) (lf 1499191) (lf 120960977617098) (lf 3539325)) (node (lf 88520954929289) (lf 139100905971869) (lf 132506789159081) (lf 136351925076026)) (node (lf 1008911880453030032) (lf 981897982156300426) (lf 1666395641519685682) (lf 1008911880453030032)) (node (lf 8707709976289488486540) (lf 133605361344659) (lf 3244331) (lf 8707709976289488486540))) (node (node (lf 114910844690577) (lf 66524279136281) (lf 121510733455517) (lf 123155503644696)) (node (lf 50031738707987) (lf 630857) (lf 1062978719843958954) (lf 138552290541646)) (node (lf 127005338427527) (lf 15906480269) (lf 139104664576213) (lf 127005338427527)) (node (lf 106114751783085) (lf 1761367) (lf 3506497) (lf 106114751783085))))) (node (node (node (node (lf 1204363) (lf 132503030849705) (lf 1540278906820018198) (lf 3342663)) (node (lf 7674638256168252850312) (lf 101717107974297) (lf 123709890928797) (lf 136349643374616)) (node (lf 120407060603019) (lf 14228750536) (lf 13429734148749316948012) (lf 136353804124246)) (node (lf 7046897705) (lf 5302214727) (lf 1135041812513849524) (lf 7046897705))) (node (node (lf 110510650499207) (lf 102816619602099) (lf 66526963769417) (lf 3408225)) (node (lf 7748434236364146507923) (lf 1414162721943142426) (lf 15101206689) (lf 1572928)) (node (lf 121508719730829) (lf 1035945575865442438) (lf 876647) (lf 133056342933606)) (node (lf 96218878664843) (lf 123709085573321) (lf 1711436585662906428) (lf 96218878664843))) (node (node (lf 11476885643) (lf 12416622771) (lf 9150593986187708924056) (lf 3252619)) (node (lf 118209782145171) (lf 106115557187757) (lf 127558852821190) (lf 126456051843126)) (node (lf 53330676293649) (lf 120410416455883) (lf 16175177937) (lf 53330676293649)) (node (lf 7315365933) (lf 63228026216531) (lf 1843393) (lf 7315365933))) (node (node (lf 113809185431687) (lf 100617327796375) (lf 120410617757850) (lf 113259361976336)) (node (lf 119307280490633) (lf 9298010295745849426076) (lf 1117024664621220008) (lf 128655746220096)) (node (lf 12081004712) (lf 6241787981) (lf 134156727894226) (lf 12081004712)) (node (lf 792729753094504590) (lf 7852499029) (lf 3506487) (lf 792729753094504590)))) (node (node (node (lf 10134560903) (lf 106114751766673) (lf 118211661586583) (lf 3359063)) (node (lf 5570224147) (lf 101717107875993) (lf 139103053652125) (lf 105563585773596)) (node (lf 837755303000948874) (lf 127007486189767) (lf 139104127639757) (lf 131956025983066)) (node (lf 15637749927) (lf 114363102478534) (lf 1693419988130267192) (lf 15637749927))) (node (node (lf 110511187435657) (lf 133603213615283) (lf 119311441764505) (lf 3539297)) (node (lf 99516339658901) (lf 103366643826858) (lf 133606435250403) (lf 1835104)) (node (lf 8117414157133615939724) (lf 15638012103) (lf 843823) (lf 133056611369066)) (node (lf 129204227498123) (lf 123709085573265) (lf 139104664527069) (lf 129204227498123))) (node (node (lf 86321394720907) (lf 12685090997) (lf 1558296054712647706) (lf 3449251)) (node (lf 963870386017198226) (lf 103916399599773) (lf 1908841) (lf 113262180548666)) (node (lf 106113677893777) (lf 120410282221707) (lf 16175145137) (lf 106113677893777)) (node (lf 15906218155) (lf 118211795902611) (lf 3350935) (lf 15906218155))) (node (node (lf 783705509597364358) (lf 828762948696850582) (lf 68725718605853) (lf 133050571571216)) (node (lf 7969714099905612644488) (lf 1441187618913386528) (lf 7181459531) (lf 138551351017536)) (node (lf 96218610196615) (lf 15906480331) (lf 133605831098546) (lf 96218610196615)) (node (lf 96218677297294) (lf 14295916693) (lf 3440955) (lf 96218677297294)))) (node (node (node (lf 11208351879) (lf 8855301943827497320616) (lf 118211594469526) (lf 3539287)) (node (lf 12013707411) (lf 106115288604825) (lf 1843297) (lf 126454307012636)) (node (lf 981886983751221386) (lf 127007083520135) (lf 1135039063399416012) (lf 126458870415456)) (node (lf 12416524425) (lf 113813011087502) (lf 136905641238745) (lf 12416524425))) (node (node (lf 5033385995) (lf 133602945163411) (lf 136903762043081) (lf 3244397)) (node (lf 1237015) (lf 1548349) (lf 1892455) (lf 1982578)) (node (lf 35736342732825) (lf 14027399305) (lf 7584194641) (lf 136355548954736)) (node (lf 129205167022219) (lf 123709085524113) (lf 2072817) (lf 129205167022219))) (node (node (lf 112710479093899) (lf 16443220149) (lf 121510733439131) (lf 3391869)) (node (lf 84122774184073) (lf 106115557073053) (lf 132506789404841) (lf 128655343566906)) (node (lf 123708011454617) (lf 129206509461643) (lf 1990771) (lf 123708011454617)) (node (lf 12684992653) (lf 133605361377491) (lf 3178789) (lf 12684992653))) (node (node (lf 97316510998665) (lf 66524279136309) (lf 139103322218715) (lf 102264782405656)) (node (lf 7969822190145161560200) (lf 12953526449) (lf 129207851638955) (lf 131955220676686)) (node (lf 127004935774343) (lf 14027432077) (lf 139104933028083) (lf 127004935774343)) (node (lf 35737416622097) (lf 14832803989) (lf 3375425) (lf 35737416622097)))) (node (node (node (lf 13356032135) (lf 1466419) (lf 53332287348761) (lf 3490139)) (node (lf 14161207443) (lf 1531963) (lf 1585320401323032608) (lf 138548935098396)) (node (lf 121508719763613) (lf 127008023044231) (lf 925803) (lf 136354475212896)) (node (lf 1400875) (lf 62128917192721) (lf 1121530463204868280) (lf 1400875))) (node (node (lf 13624254603) (lf 1089973376486105234) (lf 136903762026649) (lf 3391859)) (node (lf 118207768879251) (lf 68723839311925) (lf 128108608643271) (lf 126455514972206)) (node (lf 53330676293661) (lf 8560262142083443769480) (lf 7583965233) (lf 138555109113976)) (node (lf 1053944578930204810) (lf 8855446076609906966672) (lf 2040033) (lf 1053944578930204810))) (node (node (lf 918828892453707914) (lf 1396146674501828646) (lf 990912328639266970) (lf 3383707)) (node (lf 101715094462601) (lf 139100905906333) (lf 1117024664621465800) (lf 138550948364346)) (node (lf 160532187676712) (lf 1053955576194228362) (lf 1666395090623021106) (lf 160532187676712)) (node (lf 1433647) (lf 981902380739747986) (lf 3162419) (lf 1433647))) (node (node (lf 6493974569610265067656) (lf 66524816023605) (lf 139103053766861) (lf 126454038577176)) (node (lf 50031738707979) (lf 178126521466952) (lf 129758144315562) (lf 123159664394326)) (node (lf 127005875298439) (lf 8707854109071898132620) (lf 139104664576181) (lf 127005875298439)) (node (lf 97318524526737) (lf 48934106587159) (lf 3522881) (lf 97318524526737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bca3a0c3d70821 0x104a3a1c5210a46 0xc1a3a2c26d0ac6 0xcac1c947478666) (w 0x30c0044749872e 0x1c9429286be8e97 0x148429786c28d7f 0x10a433f46bf8d7e)) (q (w 0x1d3632f85f68cff 0xe4a3a7c09b0561 0x1d4e0348751874a 0x19d22ffc5d30bfd) (w 0x1c5a3aac6b90852 0x193233fc7290cfe 0x1d662fd87578c9e 0x12bc263475b8b1e))) (q (q (w 0x1d7e1ed80088ebb 0xc1a3b0c04309fd 0x193c31447638872 0x1d96250864d8c9a) (w 0x148435847678b22 0x16dc3b5c6b50ed3 0x1dbe00a80088edb 0x17aa3b8c5210d69)) (q (w 0x1dce31285eb8cbe 0x1dd635a839f0cc9 0x9b23bbc35308b9 0xcd4273477984ea) (w 0x1df60c784e68ef7 0x1d1a3bfc0150729 0x1e0e1ca878186d6 0x1e161d283ab060d)))) (q (q (q (w 0x1e1e05e823704d9 0xc923c4c34b060d 0x7ba3c5c3970e92 0x1e3e0bc878d8366) (w 0x1e3a3c8c5210e15 0x8d4157478f80da 0x1a840d986a48f27 0x1e5e06184148f2b)) (q (w 0x1e6628f85270e49 0x9aa3c1c783072d 0x1e6e0ba84cb0332 0x223cec17d0995) (w 0xebc1ca479f8472 0x175c32985de8f43 0x97a112c15f044a 0x130c27245d784f2))) (q (q (w 0xaec17545df865e 0x1e9612985888f47 0x10523d3c0110065 0xc1a3d4c32b0666) (w 0x1eae19583230746 0x1eb60f5804509fd 0x1ebe0d482010a1a 0x17da3d8c2470475)) (q (w 0x5ec26447b38bd6 0x1ede14a81668f6b 0x1ee632b86590c4d 0x19523ddc14d0d5d) (w 0xa3c07647bd8baa 0x18ae316862a8f7f 0x1f0e24f87c18bfa 0x1f1632b86590bf1))))) (q (q (q (q (w 0x41c00447c785de 0x41400447c98206 0x197c30c47cb8202 0x17c23e7c6250f9b) (w 0x19642f645f18ba2 0x17c62f8861e8bdb 0xbba3e8c7cd0ca9 0xe9c18347d38f86)) (q (w 0x1f5e18c838e8fab 0xc1a3eac4750fa9 0x1eda242c489090a 0xd1c2314489852e) (w 0x10bc3b147b788fe 0x1f661ee80088ec7 0x1c08947db86b2 0xe841834113822a))) (q (q (w 0x178e32f85e2822b 0x179a3eec7590b21 0x193c30945d18ba2 0x183e32f860e8c27) (w 0x26c06947df8c92 0x1f8e0bd82728fc3 0x1ae223fc47f060d 0x183c31247e5883a)) (q (w 0x195e32c86568fcf 0xbfa3f4c1fd02cd 0x148c35447eb8c06 0x1b823f7c6b50fdb) (w 0x176a374c6e90a46 0x7ba2e7c15f0b9e 0x80c3f445db80d6 0xac402382ae8fd3)))) (q (q (q (w 0x1fce3e082ee8fe3 0x104a3fac1b10011 0x6cc0f447f787b2 0x1fee2f685e48ff3) (w 0x13ea2bbc5770ad1 0x196430d47fd895e 0x132a3ffc6110c37 0x2d2400c17109ae)) (q (w 0x49612a83f7024a 0xe541c7804500dd 0x200e28f86b280df 0x5ec26548058d6a) (w 0x20260bd81ee900f 0xe541c983250096 0x14b4354480b80d6 0x1aca407c6b1101b))) (q (q (w 0x204e35488118a52 0x205615d82b90d3d 0x4aa40bc24b0169 0x6c40f548198902) (w 0x13f240ec06b1037 0x207e1a481a90a26 0x14561d185150aa9 0x10bc410c3cf0825)) (q (w 0x149c290872c9047 0xccc1b583c2904b 0x1b0a413c395072e 0x1b02361c72d0a56) (w 0x1b0636185250a3e 0x1b0e02484ff0969 0x1a54390846f0e11 0x72c0ec84fe8d2b)))))) (q (q (q (q (q (w 0x20a61ba851c8e43 0x20ae18183050785 0xbc2416c31d0729 0x28411e482f83ee) (w 0x1902418c2af0566 0x193e2f786418c9e 0x20ce01e804300fd 0x17dc32fc65f0c79)) (q (w 0x20de3e282ec906b 0x19c41cc0630011 0x20f61e583069077 0x20fe31f86590bc9) (w 0x169c31ec7bd0c79 0x21060cc833e8f7b 0x1922421c6490b25 0x93c15848458bd6))) (q (q (w 0x195c3254847848e 0x21260e481668c97 0x6f2425c19102cd 0x213615882b50396) (w 0x1ae2427c4290b21 0x196431f48518ae6 0x196619d80308c7f 0xe52428c8510d75)) (q (w 0x15cc2ae4853803a 0x7b40e481be90ab 0x1ecc152485783de 0x216e0f786a090b3) (w 0x2242ec3a9060d 0x174c2f9485f8136 0x17ce13e884e8ba7 0x1402427c5eb0ca9)))) (q (q (q (w 0xe5a430c0470092 0x114280486386a6 0x142427d48658086 0x1fee3fd825e90cf) (w 0x11fa434c2790d4d 0x11fe22e847b88f6 0x21ae08583d908cd 0x22436c10b08c1)) (q (w 0x7440f5486f8636 0x6240f548718396 0x21d6126858490e7 0x8ea43bc2210545) (w 0xea41ca48798492 0x180c329860c90f7 0x182632986088c07 0x16a2306c4730fa9))) (q (q (w 0x10ac18345058a0a 0x194e20b8413061a 0x1f56218830d0829 0x119a43ec2530539) (w 0xc641cb487f87ae 0x220e18683069103 0x1a3a23ac475060d 0x7c20b4885857a)) (q (w 0xfc418348878036 0xdcc3d484131113 0x2236186838e9117 0xc1a447c1650439) (w 0x105a448c42b0862 0x58414e48938636 0x225e1f58306912b 0x164223ac47308e9))))) (q (q (q (q (w 0x58410c48998846 0x1ef42ae42198436 0x4561d381148437 0x1ef6136818b0305) (w 0x19542d4489b84e6 0x95c2c445d58baa 0x4a244fc5b1113b 0x9ca450c05505ae)) (q (w 0x8d415a48a3846a 0x229e1968320914b 0x1e5a3f9c7f30939 0xfd42b347978ec6) (w 0x22ae1a9838e9153 0x22b606380c90011 0x1182457c3f30b11 0x15ba458c46706da))) (q (q (w 0x131425948b3846a 0x22de114826c916b 0x22e619a832b0995 0xbb245dc2c105d9) (w 0x175430c47dd8fba 0xcc401945d58896 0x1f9c25048bd8026 0xc1a460c405117f)) (q (w 0xaba21ec441087a 0x164a220c24d04ae 0x3401947658eca 0x105a461c089010a) (w 0x21cc0f748c58632 0x124020839290e7 0x17342fa860a918f 0x1d42305c001068a)))) (q (q (q (w 0x8d42b448c9868e 0x59c28885889197 0x17462e88614919b 0x1322467c1b71149) (w 0x234e0ba88d189ae 0x9c246ac1cf0371 0x3b246bc173051e 0x5dc46848d98046)) (q (w 0x16a20bbc1670a3a 0xe6424f48d18f8a 0x140246dc3930c4a 0x185246ec51d039e) (w 0x6dc3cf46158c5a 0x23861ab800891bf 0x238e31785ff1175 0x104a2f4c6010bd1))) (q (q (w 0xe3a300c411003a 0xa8a472c3930032 0xc8c20848e7857a 0x239419248e98c02) (w 0x6c0c148eb871e 0x9c2476c26b04da 0x27c13648ef8322 0x23ce00e827291e3)) (q (w 0xc8247ac1750991 0x23de26384c9003e 0x133247cc31d0999 0xe523bec4c70efa) (w 0x1f9c24d48fb802e 0x181417f48fd880a 0x15bc12685888c0b 0x19342c648ff8ace))))))) (q (q (q (q (q (q (w 0xbfe30182fe9203 0x119a301c62d0c3d 0x1d3430c461f821a 0xfee05883fa8c33) (w 0xd72316c8e30939 0x1d3627d84f90096 0xe5a471c4730eed 0x72c0dc490389ee)) (q (w 0x27400449058552 0x242618c8410920f 0x205a3d3c18d0f4d 0xfd444f4817812e) (w 0x208e05f8822913f 0x246bc0c111ad 0x173400045cb8b96 0x191c2ec815e8003))) (q (q (w 0x173631d863082bf 0x18122e5c6230b95 0x17d400045d98c46 0x177e0c785de8003) (w 0x1b0a2fac0031015 0xc241c74605808e 0x18c62bd81668c47 0xf7a31dc17f0475)) (q (w 0x191e0528009063e 0x9ca361c0fb11cd 0x27c44d480b802e 0x28c42648e7800a) (w 0x1f7c201490b800e 0xd1c47547df8b22 0x22a61f588a891d7 0x24362b483ed0add)))) (q (q (q (w 0xe541c7804506c1 0x16a43e88450921f 0x244615e846f01f6 0x139a489c0a507bd) (w 0x1d642c949158332 0xf142b5475985e2 0x105a48cc21f122f 0x17fc176491b863e)) (q (w 0x1f463e8844e923b 0x169a3efc0b90fbd 0x1f4615e80fb0fa2 0x112c2ac84ed0b45) (w 0x1f1c2d344ed8cae 0x1f1e2b9846f0582 0x13e248fc1cf0a39 0x5c004492191ba))) (q (q (w 0x1f7e13e87de9247 0x176628385d90c71 0x12f42ac4639838e 0x249e1a98462924b) (w 0x24a6209860110bd 0x59a3e8c46f0fa1 0xd4c490492b85aa 0x239e05288e69243)) (q (w 0x4cc09780950165 0x24be00c8416925b 0xc1a268c18709a1 0x157a498c48d091e) (w 0xf341fd49338956 0x51417643fb8afa 0x104404f83e2926b 0x18dc2834937882a))))) (q (q (q (q (w 0x18de25784f88a0f 0x24e62be83cd0acd 0xf2249dc57f0ad1 0x23e2008405011e) (w 0xf262c684d10b21 0x22268c2dd02cd 0x18cc256493d8206 0x142c1a684f8927f)) (q (w 0x250e1b880809283 0x127248dc0c91235 0x251e2d389458f72 0x252617687c10939) (w 0x100a4a5c8a911fd 0xb40ce494d816e 0x133419784c8929f 0x254e18f841492a3))) (q (q (w 0xad415982490479 0x255e08282b292ab 0x2fc0044959836e 0x2a4053495b8186) (w 0x118c05183e092bb 0xd7400383de92bf 0x242e052890a92c3 0x24da4b1c4ab0ab1)) (q (w 0x9aa4b2c3030626 0xb440b34967846a 0x25ae13a82ec92d3 0x25b6240847d060d) (w 0x13e42808379123d 0x57c2ee81a2923f 0x177618a84148347 0x1ee624f87b90b51)))) (q (q (q (w 0x6024b7c471057a 0x25c626484c7003e 0x9cc1388247047d 0x25d628584f892e7) (w 0x10de21b842d060d 0x10fe221843f060d 0x110e1f883730e8d 0xc1a3a3c95f08b9)) (q (w 0xaec176495f8a1e 0x25e6081846092ef 0x224bdc2bb05dd 0x8cc139497d8216) (w 0x260612b858692ff 0x59a4c1c02d01e9 0x1fca4c2c2dd05be 0x89c0b349878576))) (q (q (w 0x169a4c5c1751313 0xadc48e4837906e 0xde41b7845c923b 0x263e16b892a931b) (w 0xac24c8c373060d 0x16403f4993846a 0x159c4898568932b 0x23b611a88ec9227)) (q (w 0x100422583410c45 0x1d1a311c60f0f9a 0x265e490891f060a 0x1dda4ccc319098d) (w 0xbf4185499b87d2 0x234000860b0c0e 0x112c227800b006e 0x1052000c4030802)))))) (q (q (q (q (q (w 0xe5a005c31b0efe 0x18241a2408d80c6 0xfb43bb430b8fd6 0xdc185434587ea) (w 0xc2e1a98996806f 0x168a303c2570561 0x14d62b9858d0a6a 0x24da000c3c70001)) (q (w 0xe4a304c303061a 0x182e1ab85010086 0xe3a3bfc3f11335 0x1d5c29a47eb861e) (w 0x126c31386290cae 0x164c29e82f08a6b 0x156c10f826c932f 0x25d61a489749337))) (q (q (w 0x169a056c0ad014d 0x193424e499d8ae6 0x168c325858c8c9b 0x15cc29a85370a76) (w 0x14de1e386228a6b 0x22121c2430449 0xc1a311c10b021a 0xdb4444464b87aa)) (q (w 0x26861ab8392933f 0x268e1ed80c70825 0x26961ee810b08cd 0xe3a3a8c3490ea1) (w 0xe8c42e49a78692 0x22361d4888c90bb 0x26a62d485030aa9 0x225a4d5c2390569)))) (q (q (q (w 0x1f34000489786da 0x624e86250c1e 0xe5a4d6c41d0941 0x5fc47c49af863a) (w 0x26ce1ee89789363 0x26d60bf831d0995 0x24224dbc3e907c5 0x26e618c8415013e)) (q (w 0x26ee051809b1189 0x26f626383390ef9 0x190a480c9010941 0xdd418349bf8c2a) (w 0x270e1e384029383 0x1f724e2c3c70801 0x1e7c15849c78ae6 0x112c3ff84069393))) (q (q (w 0x273618684109397 0x59a4e7c2c502cd 0x251a4e8c213041e 0x25142d149d388e2) (w 0x275e1b8805c93ab 0x1df24ecc0fb089d 0x27c00449db895e 0x10524efc01b13bb)) (q (w 0x15240f549e18636 0x11ac4c349e389fe 0x27960da84fe930f 0x10524f3c1b10565) (w 0x11c431649e9886a 0xb0423887f28c5b 0x27b60d982b493d7 0x27be23587c312f5))))) (q (q (q (q (w 0x1e0a4f8c4af0a01 0x224c18d841507d2 0x2346468897a93e7 0x25224fac06b0725) (w 0x59a4a4c4290506 0x27e616789f78596 0xafe13f82bf05d9 0x216615d885912f5)) (q (w 0x5f426684f703dd 0x127c3e7844c93f7 0x122c2438306889b 0x1d4e1a4875293fb) (w 0x27fe15982490569 0x2672500c06503d9 0x6cc1594a038576 0x281e2a581ea940b))) (q (q (w 0xe5a504c5730b19 0x6140f74a0b80d6 0x11ac24d4a0d90e6 0x284600f81ee941f) (w 0x1172509c5571169 0x132250ac4630146 0x183c4214a1782e2 0x28661b583609087)) (q (w 0x114c50dc7ff0801 0x287e11782ae943b 0x140427d836f06b9 0x288e11c82b09443) (w 0x289616981010259 0x20404281931179 0x4bc04a8132944f 0x28ae0c781849453)))) (q (q (q (w 0x237631b84af11b9 0x28b6117857b0ad1 0x273a517c17103d1 0x28415749cf858e) (w 0x75c02e4a318566 0x22519c12b025a 0x1a8251ac09b0082 0xbbc3534a3790ae)) (q (w 0x4f609e868a9473 0x28ee18d80670721 0x28f618d80670729 0x118251fc47b08c1) (w 0x1a2a520c30707e2 0x10422f4a438582 0xd541c783970886 0x291e1608836948b))) (q (q (w 0x22524c1ed0d41 0x1a84525c06b00da 0xea61d4838e949b 0x1052527c3750c15) (w 0xba2528c41113be 0x29560e88a538492 0x26424dbc9b70829 0x2646233846307d6)) (q (w 0x15bc2b3824d0475 0x286650c839494af 0x105c209832d0645 0x296e1eb856e94b3) (w 0x290252ec1b112a9 0x5ec1384a419162 0xc640258a0c94bf 0x602530c3950726)))))))) (q (q (q (q (q (q (q (w 0x298e26384cd031e 0x1052532c2f700fd 0x299e18d889307d2 0x8f23fdc7fb0545) (w 0x29a615982b5058a 0x13e2535c3790a39 0x133246ac50111aa 0xcac4c84a6d8632)) (q (w 0x9b2537c3970726 0x60c0b1818b047e 0x8842ae4a7192e6 0x29d61b983c294e7) (w 0x132a12fc22104bd 0x16c44c04a778632 0x5c00c84cc8b63 0x29e610f88549303))) (q (q (w 0x105c20983131481 0xf841f584629483 0xfac1f04a7b8c3e 0x29fe04f856a94fb) (w 0x1c5243dc31110f5 0xcbc1924a818ae6 0x2a162b887dc9507 0x2a1e27d836f0a01)) (q (w 0x1aea544c05b0111 0x13ea545c6ad08d6 0x4fc3454a8d8a1a 0x7ba548c6a7151f) (w 0x1044914a93836a 0x28c4491c1eb03d2 0x2a5e0d28a958566 0x104c3554a9982ce)))) (q (q (q (w 0xf8a54dc419083a 0x59a22bc45707d6 0x15a435b4a9d834a 0x2a861008922953f) (w 0x2a8e0bc80c104e5 0x2a962b4890d0f49 0x16423e8c5730fa1 0xc740104aa78c9a)) (q (w 0x2aae4a883209553 0x1322556c4af0999 0x93c1574aaf895e 0x6440c581e89563) (w 0x2ad616888309567 0x3ba55bc3eb07bd 0x6a442b402b8056 0x144427d4ab983de))) (q (q (w 0x69443882b29577 0x2ac61238ab0957b 0x2afe1ce839f0ded 0x2b06235846d0d3d) (w 0xd7a52cc3db14b1 0x2a9a1afc4671162 0x5e41394ac38ae6 0x2b1e1e78306958b)) (q (w 0x2b26145828502cd 0x2b0434984710e29 0x19cc2b9866e9583 0x2b36022887e9597) (w 0x1402510c1b31441 0x15c448b4acf8366 0x2b4e559816695a3 0x2b5618083030925))))) (q (q (q (q (w 0xac234acac10d29 0x2b5e0858467014a 0x2b6651180a30ad5 0x2b6e20986010195) (w 0x280256ec17d03d9 0x240b38adf82de 0x22570c1a50362 0x7ac571c06500c2)) (q (w 0xedc1834ae195c2 0x6c0f64ae58766 0x8040b34ae7802a 0x2a5a575c20715d3) (w 0x1ac2576c1d903aa 0x14ac29386a102f6 0x2bc60d48a8c95df 0xf02579c10708c5))) (q (q (w 0x127a1dfc3bf0602 0x10c0df43c18736 0x5845598af583da 0x3ba57bc1910316) (w 0x2bee0a98af9805e 0x43a57ec90d060d 0x15b435b4aff8092 0xd0e1a184508adb)) (q (w 0xc1a580c5270d61 0x6a435043b98772 0x66419c84e69607 0xe8c4d3459d8b3a) (w 0x149435486b5160b 0x23143584b078a62 0x2c2635a87ef0a42 0x5c411d800711a9)))) (q (q (q (w 0x237c0b38b0b82ea 0x12bc2b3856f0af6 0x2c3e29286a0961b 0x136c35a84c902e2) (w 0x15ec183816712ea 0x293a588c4af0af2 0x293e1ab8637095e 0xd5c52785b511b9)) (q (w 0x15a42de80a50012 0xc3c18e84af1622 0x241a4864a949f 0x293c0e781af0c6e) (w 0x22325c30f063a 0x2a1c1ab830707aa 0xc74257864b0a02 0x136c264464b861e))) (q (q (w 0x144c5868167149f 0xc1c54383490c6e 0x192c2b385790af6 0x192e187831d095e) (w 0x113c20d8421006d 0x183c3e684010896 0x1a2c23785a30caa 0xf7405186ad0262)) (q (w 0x2201bc3c50d56 0x95c01b441b8c16 0x26448985710b12 0x1aec47f841b07ba) (w 0xde41be83750a1e 0xd941a486370a06 0xe0425784e9060a 0x4d409540378d72)))))) (q (q (q (q (q (w 0x1894361849d0d16 0x100430b860f0ba6 0x170c357846b083a 0x1ad21b2c6bb11ba) (w 0xd94284841b8a4a 0x11c01e86a50d42 0x18dc28088df036a 0xf54356800906ae)) (q (w 0x1aac1e283d107de 0x12bc486821f1152 0x135c58584c886cb 0x23740e788df02ce) (w 0xf5625786370a02 0x133c36188450b19 0x73409889710d16 0x87c0dc890502c2))) (q (q (w 0x135c2aa44218d4a 0x10845788aeb02ce 0x1714353442189ea 0x13242f481690bae) (w 0x59c2d184d70cba 0x108427d8a8d0a06 0x170c357846b083a 0x10863518357043e)) (q (w 0x76c0ec81310d15 0x1aec281851d1222 0x6a427389708c17 0x6540f6461782c2) (w 0x59c0dc81710992 0x108430587fd0c2e 0x1e7c11b80a10d4a 0xe341c483570012)))) (q (q (q (w 0x1ab435d83d50682 0x15c42c083f90afa 0x24341b285670eee 0x1ae401b83071152) (w 0xc7418786ab0c96 0xde18484af0632 0x254426b8b090641 0x59c0dc81710992)) (q (w 0xd960258037095e 0xd742db830511fd 0xcbc19086171482 0xd940b081a912e2) (w 0x8c411b80a1013a 0xdc2578005014a 0x664138432f8096 0x8ec2db84e706cb))) (q (q (w 0x191c47f89130afe 0x7400f835d060a 0x2418b831f11ee 0x12bc01b804b065e) (w 0x108629886a08713 0x8ec1b281670352 0xc1c1e885670b02 0x7447b8389069a)) (q (w 0x2418f8317003e 0xdc35484af065e 0x14c43ca432f8096 0xdc354832f053e) (w 0xc8400283de865f 0x185e18f875e8713 0x191e183834d0711 0xc0418b87d90e99))))) (q (q (q (q (w 0x15bc48686170c8e 0x12bc27a804b065e 0xd64004432f806e 0x192e3ed89608c8f) (w 0x192c2b385ab11fd 0xdc1818313062e 0x12bc1978a8709f6 0x27452083208b57)) (q (w 0x139a325c0050142 0x5dc47b8161151a 0x15f43258009063e 0xd641e885670b02) (w 0xc1c48684fb006e 0x12bc1978a870b56 0x2bb411a89708c97 0x2a34273860b0d4a))) (q (q (w 0x243445484fb02ce 0x182e2578a87060e 0x135c26481710841 0xfe430581610a3a) (w 0xf3449c85670b02 0xd7400180490642 0x16ac183864b0d5a 0xd0419784fb150e)) (q (w 0xcbe01b86a9095e 0x24e42b3858107a9 0x12bc182890d079a 0x15a4552874487ab) (w 0x58c27389710456 0x5d41b284c88b57 0x16240b385690476 0x23fc20784090b56)))) (q (q (q (w 0xf54183850b0a1e 0x1c0da81b70642 0x18dc0e780370006 0xd96257832f0a02) (w 0x185c1ea895f11fd 0xcbc31b84af063e 0xe2428788fe87ab 0x6e21c4c4af060e)) (q (w 0x5dc2a2822f03da 0x140431b81cf11ba 0x12bc48683051302 0x143c28487ee8a1f) (w 0x23dc19084c30712 0xdc257836507aa 0x5da1b2c32f0c6e 0xf442b385810afa))) (q (q (w 0x25043f74177860a 0xdc1908177060e 0xcbc2808637039e 0xf520bbc365095e) (w 0xd940bb887f008e 0x5de257832f0a02 0x10821b2c5c30d5d 0xcbc28086a9036a)) (q (w 0x11921c4c4af006e 0x15bc47f80a10b5e 0x1f7a1eac3dd0ace 0x3cc33a850f8846) (w 0x15bc1e289df0132 0x5c435188d50472 0x15fc0b3818b02ea 0x12bc2808637039e))))))) (q (q (q (q (q (q (w 0x9b435145458ae2 0x3cc33a84230fbe 0xf1405289df0132 0x15c42a288ff0f4a) (w 0xe2400483d51226 0xc5c19889510d56 0x5dc181832d0626 0x12bc35c832f0c6e)) (q (w 0xdc2de87ee81e7 0x166c138403781e6 0x5de182835c81e7 0xc4e28584d5060d) (w 0xc4c273830111b9 0x24342bd83178afe 0x298c0b3822b0ad2 0x12c0da81af0c6e))) (q (q (w 0x12bc266818f0006 0x220d7c0370eba 0x15a40dc80a502fa 0xcbe2bd8a2d0ace) (w 0x8bc004817d0371 0xe262b38569014a 0xcbc1c48581062d 0x63c0e784f502ce)) (q (w 0xdc3ae84af099a 0x5f458741cf835e 0x13545838306862f 0xf5418b86b487ab) (w 0x9b43ae86a114c6 0x15fc2c088ff13be 0xcbc1c4824d04a6 0xdc26681af02ca)))) (q (q (q (w 0x1eec0964317895e 0x3ec234846b0d16 0x1a9a1eac4530896 0x9e407886af02ae) (w 0x16342c78419083a 0x19d41ea861d0eae 0x28c35686ab0a1e 0x1e5400487db07b6)) (q (w 0x1a8c18b81df02fa 0x1aec1e289df04da 0x94c12c857f11fe 0x15c42c0824d04ae) (w 0x59419783890d72 0x1d7426784af099a 0x18dc1a081af006e 0x9b45314157839e))) (q (q (w 0xf7c2c480050b32 0x59c0d483ed0ac6 0x277c3ae818f02ae 0x6bc2578037099a) (w 0x95e31d8008849b 0x29441264259814a 0x13642cb8307069a 0x9642b4890d0b12)) (q (w 0x6b40e78637035e 0x63c0ab81670b42 0xdc3ae84af099a 0x1411b8a62839f) (w 0x106a126c4cd04ae 0x73c35d82578b6e 0x6b4350824d0ade 0x6bc0ab81670352))))) (q (q (q (q (w 0x1d7425784cd031e 0xd5c3f74157806e 0x1494350817d0012 0xdc26685090d6a) (w 0x12bc0ab84fb0a02 0x5ec576823a835f 0x15a40e7cb0f02ca 0x63c27383030b12)) (q (w 0x1ad401b875d099a 0x6bc543851d02ca 0x936257815709f6 0x136418381cf1219) (w 0x1d7435a851d049a 0x2a1c27d8037099a 0x150c0d784af02ae 0x55c27d80370eba))) (q (q (w 0x8c448641af895e 0x63c546831302ce 0x13ec01b875d099a 0x73e0d784af02ae) (w 0x936181857913b5 0x93447f84d9060d 0x8c42b381670a22 0x1d74266818f014a)) (q (w 0x55c54384fb006e 0x6be0e781af095e 0x23340b2857f0a39 0x15a4486830709b2) (w 0x13ec54381cf035e 0x1d74266818f02ae 0xe4a01bc4af006e 0x2854004415786a6)))) (q (q (q (w 0x1ac0368473035f 0xd4c4558397022a 0xebc0348392839f 0xb8c0b282e4849b) (w 0xb8e1e389ca84b3 0x19f2172c2c70565 0x1c7a189c41d0846 0xc4e1898687083e)) (q (w 0x1c1c37f84290cf5 0x31c00443138626 0xcbe02181e8862f 0x9c4135809d047d) (w 0xf5619b80308713 0x29821f6c41d0d55 0x6d43d6445380d6 0xcbe19781ec88e7))) (q (q (w 0x157a26cc0370d6d 0x143e1e389c3137e 0x14460ca818f03d9 0x231c023855303d5) (w 0x11a423086948a87 0x158e19880308a8b 0x15e633281470d5d 0x17a2bdc1b30881)) (q (w 0x2bc07b457d807e 0xae409f87d28aff 0x16661fa85b08b2f 0x275a22bc0a308ad) (w 0x15e435345ab807e 0x16c60648ac48b5f 0x114a1fdc42f07f5 0x4fc4f544538006)))))) (q (q (q (q (q (w 0x185e18088ea8c17 0x33e067800501a1 0x2b62068c48d07f5 0x1c52e43fb8472) (w 0x18de0a28948891b 0x18ee024845906c1 0x15a648685890ad1 0x43a325c015125d)) (q (w 0x1182087c003000a 0xd4c537467b88d2 0x7c2618a2a8e0f 0x1bf41ce86728987) (w 0x198c1ce86908ce7 0x1d1612c825a8cc7 0xe4c18483411439 0x13244a884e68ebf))) (q (q (w 0x1eee2e386ae8f5b 0x223e9c5650965 0x1b442947d980d6 0x1f7e114826a8fb7) (w 0x2672422c5bb10a1 0x2a1c28e48cd857a 0x2aac26648dd89f6 0xc1ab878a91bf)) (q (w 0x23de0d98a9491d7 0x442326c64d0b25 0x5403848ff8136 0x7a2482c1ed065e) (w 0xdbc28d49118352 0x11961e98464925f 0x2a9249cc0c504d9 0x122c4484941846a)))) (q (q (q (w 0x1ce42b987349293 0xacc024811092bf 0x1b44d749619462 0x26be11786b692e3) (w 0xad24ebc17d0965 0xd5c28049db918e 0x28b62b586b693d7 0x7aa520ca6b09fd)) (q (w 0xb3c4c44a51841a 0x7ba52ec2b50566 0x1e4c35b4a6180ca 0x2a1e4a086b694d7) (w 0x9b2555c01d04e1 0x2b1611a89670036 0x6c0b9898904d9 0x2c1e032800895b3))) (q (q (w 0x2251ac0151469 0xcb44444b0b95ce 0xc5a586c413082e 0x5413843178b62) (w 0xc441c845b1802e 0x8d411385869623 0xad402088708b0f 0xb344b44871855e)) (q (w 0x2c4e062867492d3 0x13ea58ac4ff0d65 0xac258bc8dd03aa 0x9b258cc0090466) (w 0x5ec1354b1b818e 0x10c0258392963b 0x9b44c58270963f 0x2c8631e899c9317))))) (q (q (q (q (w 0x2b462278ad10b4d 0x1ac4591ca2f0d41 0x201429085250f2a 0xbd617a85c50d6a) (w 0xbd2592c203145d 0xb1c1628167053e 0x2c9e085892285eb 0x2ca635b80370d65)) (q (w 0x982595c1b31649 0x2ac45694b2d8442 0x2cbe16682b095a7 0x21fa303c6071195) (w 0x15aa598c0470096 0x694518490b9216 0x14bc29587229667 0x5a40cf81e8966b))) (q (q (w 0x2ce61978008966f 0x1aca59dc0fb0d15 0xccc3a04b3d8a56 0x7dc1774b3f8656) (w 0x14043e982b49683 0x1f4e30f810d036e 0x212a49dc22f1275 0x6b455d4b43834a)) (q (w 0xad427b88b29577 0x2d1608589a507ba 0x2d1e4a085951195 0xf5c32588870f19) (w 0x13ec2a48b16910f 0x2d2e56c82709693 0x2d3611b8a7f04d9 0x147253fc90714fd)))) (q (q (q (w 0xfcc2c1437d86fa 0x4a402d8490969f 0xf1c5394b51825a 0x1ccc3d186e694e7) (w 0x14c429586f496a7 0x2d5e0c8821696ab 0x2140408193042d 0x2d6e11a856a96b3)) (q (w 0x2d76052809d0825 0x21244ac1651129 0x7b25afc1db03aa 0xa0c49a4b6182de) (w 0x7fc1028166926b 0x2d961ac850096c7 0x5fc5b3c0c104e1 0x2dae2ab838896d3))) (q (q (w 0x2ce247cc17d11f1 0x2ce652f817b15ce 0xac25b6c4d7142d 0x9aa5b7c101045a) (w 0x2ce659c8a5f013a 0x5ec3d681950332 0x14443d64b718f6a 0x9dc2e74b738992)) (q (w 0x6c4438427784f6 0x173e080800884f7 0x59a438c109124d 0x6d42ed4927851e) (w 0x2dd61ee886c8bb7 0x24825bbc0671059 0x6d40f54b798ea6 0x206a5bec86516f7))))))))) (q (q (q (q (q (q (q (q (w 0x11ac24f481b80c2 0x2e0603581ea96ff 0x27ec1cb4b83836a 0x1f4e1ac87d2970b) (w 0x7b25c3c06d10ad 0x277a5c4c06d02f2 0xd4c47249df86aa 0x18c1aa83929717)) (q (w 0x293e0b88a4e971b 0xf7a0afc15f0a0d 0x2b42283c56f121a 0x2dfa568c6570c36) (w 0x5a42eb439f873e 0x28ae00b8a2a8baf 0xe4a5bfc5270e01 0x9b253ac74914ea))) (q (q (w 0x11c5374b8f954a 0x13fa5c8c50110ca 0x75427f4b938352 0xed41dc4b958392) (w 0xa8404882428773 0x1640424243854a 0x2ce60bd8b38972f 0x23d25ccc0bd0011)) (q (w 0x93c13548f58332 0x5b41c44b9b8492 0x2e7e143857e973b 0x1a7a5d0c33701dd) (w 0x1c8a34dc69b0ae6 0x1c4a34fc799104a 0x255a3ccc73f08d6 0x2a2c24e48258362)))) (q (q (q (w 0x10741ce86fa92af 0xba25d1c49d093e 0x2e9615882b50396 0x2b725d3c06d03d9) (w 0x248c3504add80da 0x1ad401b87689753 0x14ac3504bab900a 0x2ebe0358872975b)) (q (w 0x13fa5d8c46b0b4d 0xdc40745138a26 0x6cc53040379026 0x2ece03681ee94c3) (w 0x2e8c24e841d0ce1 0x14a428f86f69747 0x1a7433189ac976b 0x1cfc33989ac8cc7))) (q (q (w 0x198e5d1866308e2 0x2afc333839b0cd9 0x14c429786f28737 0x19b626d84ca8ccf) (w 0x69455fc1ff03d5 0x2ede05c86749747 0x2ee6102816d03d9 0x14ac35a85090d65)) (q (w 0xa1c0b34bbb8a4a 0x2e660608b98977b 0x2efe29885250ded 0x4425e0c35909fd) (w 0x2ca43584bc38082 0xe260ba8388978b 0x168c2d383690c71 0x2e5e1088b968c73))))) (q (q (q (q (w 0x304033817f1551 0x1640974aa98046 0xc0028110978f 0xc00281169793) (w 0x1afc25786c09797 0x2f3e02d812a979b 0x3da5e3c2df178d 0x2c40954bd1887e)) (q (w 0x2bc0764bd388fa 0x2bc16e812c97ab 0x260e147898297af 0x2f66143822b1271) (w 0x7725edc04f0101 0x2f7602c81ad0a1a 0x28225efc2350d6d 0x2f8637c86fb083a))) (q (q (w 0x1b1636282790df5 0x2f8e11083c70abd 0x75e17081d70255 0x172a5f2c04f0011) (w 0x67207ec0fd01fe 0x4f433240dd81ba 0x4f629786b081ff 0x1a2a2e5c1450ce9)) (q (w 0x1b7209cc6750272 0x10a439f4be78852 0x2f9c33b46898d12 0x2fa6238869c97cf) (w 0x128424e846b0ce5 0x2fae20f86748ce7 0x1cfa588c3611621 0x50c33a4be997d2)))) (q (q (q (w 0xfdc05941438cca 0x12c25f6c129025e 0x83c17d4bef919e 0x2194475414f829e) (w 0x2fce00a88a297e3 0x1cac393846b0001 0xd143d24bf58e16 0xd161a2858897ef)) (q (w 0x53a2c4c36d0099 0x26f420a414f85ae 0x2fee03389f297f3 0x2fe25fec10708bd) (w 0xd5c0464bf98632 0x2ffe3bd8394811b 0x24244b289df0fad 0x26644de877d0ef6))) (q (q (w 0x29c23bec7ad0632 0x277e4738973003e 0x13fa1c4c1630711 0xc6420a4c019052) (w 0x30160db85009807 0x104c20b832d088d 0x301e29886a8888f 0x106a604c3d70d6d)) (q (w 0x17143b84c0b8b8a 0x103445347718d62 0x2f445b4c0d803a 0x3c41f78816916f) (w 0x205e06289390826 0x1ad2607c01f0305 0x4141724c118b8a 0x65426442e58356)))))) (q (q (q (q (q (w 0x52c17d4c1382ea 0x14c45fa4c158592 0x107c3824c178a5e 0x14143874c198d06) (w 0xe641ca839a8a0b 0x145c1ba8b5e9837 0xcdc01945178a32 0x18ea019c07f010a)) (q (w 0x76c1be463b86da 0xdf61658b6e83b7 0x181a3a7c09d0e9d 0x8e45a24607844e) (w 0x29fe0028a7e968b 0x242a108c21117b9 0x12bc2b3490b8472 0x150e03585428acf))) (q (q (w 0x18b2108c2cf0421 0x2f8437e413f827e 0x192c00c89b68c5b 0x26de0e481bc8c97) (w 0x13b630d863f09d9 0x2bfa31fc4230ce9 0x15bc230845d046e 0x1fe60b687f896bf)) (q (w 0x1eb25b7c2330011 0x14b437b4bdd82f6 0x1ada37bc7430e4a 0x2f7435047258ae6) (w 0x307659c86a097c3 0x307e39985270e55 0x1c9a577caef0d65 0x1c0a397c72f0a4e)))) (q (q (q (w 0x14b437e470396fe 0x1694238869a96ff 0x13d43c5469b8b52 0x11a40d744f583d6) (w 0x3fc35741af8b52 0x308e03588ea9843 0x1b52612c46b0939 0x1a62613c6d70a4e)) (q (w 0x1c32614c6970a4e 0x1b4a615c70b0a4e 0x2762326c6dd0c9a 0x17ac3e682a31232) (w 0x1b760b18b9c8da7 0x29b45fc818f0ef9 0xf5c22e418f9332 0xa2c1018b388efb))) (q (q (w 0x233623788cc9233 0x252e1eb894b16bd 0x1caa4ecc5290de5 0x2bd40f44b5f96fe) (w 0x2dfe5dc816695eb 0x1ae25cec4690eed 0x2cec356463f8c7e 0x2fe61198b1a9677)) (q (w 0x2682605cc0b0d41 0x11ca600c3571802 0x5b41974c2d8a06 0x30c611b8b1a985f) (w 0x2cc40f589231599 0x2cc60308b7a959b 0x1c5c2e285210e35 0x242ed87ee96f7))))) (q (q (q (q (w 0x2743f4822b096a 0x2dc41358b3914be 0x1dc42e28c0b02f6 0x2404291895e9867) (w 0x257c291873692bf 0xe4c31487570c5a 0x306c25084cf0ef6 0xc4c355880713f6)) (q (w 0x16c4064801d0286 0x171c2dd8c3316d2 0x8ac25a82091232 0x9ac59c8a5f0fd2) (w 0x1714605817b16e2 0x745c2462d8ee2 0x1bc42ed80090b62 0x12d4316871b0a46))) (q (q (w 0x2ce404e87e90456 0x5ec52f826b16e2 0x302c2e385c50ee2 0x15ac1f984468bb7) (w 0xf6c4d18237018e 0x18b606387f6888f 0x1bc60f581cd0065 0x15c409c8545154d)) (q (w 0x26c0498a7f0252 0x111c1398313013e 0x9d42e385bb046e 0xcbc179828d05f2) (w 0x2b240d484b5039a 0x2f7417b817b03d2 0x176c1458c0b0ee2 0xc4c3b241cd8b8a)))) (q (q (q (w 0x201c2b284cf1236 0x6413981430736 0x24573806500da 0xa3413a85c7039a) (w 0x6a425a81ed065e 0xbdc0bd81e91592 0xa2c605877117ba 0x1cc20e6c5c50bb6)) (q (w 0x6a40e687370a3e 0x1dc40bd81e91592 0x176c17b8c0b0b8a 0xa362e38b7b039b) (w 0x7a40d4851f0e31 0x1c6c0b3828d02f6 0xa1417b828b039a 0x17142e38c0b0bb6))) (q (q (w 0xa162e586a6839b 0x12c4145c6070ad1 0x228a146c235119e 0x60a179c2350f7a) (w 0x2fdc1a2826f02c6 0xd16063889a85f3 0x754414439b8466 0x1ac0f584ff0726)) (q (w 0x28520eac1b506ae 0x25145d8444786a6 0x247c50a45db88d6 0x2944b9460786a6) (w 0x18c475476584e6 0x1ef63de897e9233 0x257e18687b7060d 0x2682564c13d0d41))))))) (q (q (q (q (q (q (w 0x3143fb4b6980c6 0x107421486ab0cf2 0x134409647f78832 0xb40178931178e) (w 0x2a40a480ec89a3 0x2e161a988d496f7 0x13425fbc62d0011 0x26c44d44d18152)) (q (w 0x28c0044c0b8142 0x1bda60dc85f1536 0x2d924f5c69f13d6 0x5240944c33836a) (w 0x30de11982b4986b 0x1d5c4cb4c398366 0x265e31786290bfe 0x128429f853b0eb1))) (q (q (w 0x120c230453b932e 0x265e1698b188eb3 0x1966078865901d9 0x20261dc5cf1521) (w 0x268c3044c3d805e 0x18264118763060e 0x236a098c24b0261 0x113c18387cd0696)) (q (w 0x10541e283cd061a 0x3a414e48db8826 0x9cc053816d04a2 0x8dc1ed8c311346) (w 0x14bc3504c31818e 0x310629386b2987f 0x310427d854916f9 0x1ac43b58ac90362)))) (q (q (q (w 0x233c6204c438966 0x1b9a467c6b11886 0x2942620c6e50a4e 0x8cc3de4c4380c2) (w 0x31161cd80088f7b 0x44cb846d0d2d 0x1c04393841d17ea 0x311429785310a56)) (q (w 0x224cbc8cf0d42 0x12f43914bf59872 0x197c27689c50ab2 0x127431286270c1e) (w 0x1cbc2358573078e 0x1c0a623c703183e 0x16dc623cc47083a 0x265c467876b17ea))) (q (q (w 0x1cbc2358ac29893 0xadc58c4ac3983e 0x18e424f4c4b85da 0x1cbc235857309da) (w 0x17f432b862b183e 0xf146208c4b0bf2 0x106421284270826 0x9d406385331586)) (q (w 0x312400485b717f2 0x1dac0e6899717ea 0x16dc14544ed919e 0x8d415a81b30962) (w 0x10742ed86ba8517 0x2453f86ab0ae2 0xa2c1798c450b6e 0x13b411a82b1056e))))) (q (q (q (q (w 0xa2e35688cf0ed6 0x1a82179c5b70d75 0x2c0435944ed966a 0xe4c50384fc8c73) (w 0x13f60da835700d6 0x12cc5648639101e 0x13ac0d148cf8ed6 0xafc14081c50486)) (q (w 0x174c32b82ed0b52 0x189c4c382bb0bfe 0x11ac24e8c410c5e 0x19fc29386808347) (w 0x1a8429786d4838b 0x7840fa8242857f 0xaec4bd82ed03e6 0x18bc37285ff0ba6))) (q (q (w 0x786235849d0a5e 0x2e0c4fa854b09fd 0x1b3a0f9c1b506ae 0x7cc0fac6d50a5a) (w 0x7c461685a88487 0x13ae23589870576 0x1caa2a5c6fd0dc2 0x152c29686e509d6)) (q (w 0x13ae33986270cae 0x2df22a5c207185d 0x19d2339c1b51692 0x107421486ab17b2) (w 0x310c0e6824309d6 0x16dc0b381f3036a 0x18e4564854b0f5e 0x7ce145876b119e)))) (q (q (q (w 0x2c4c20a89df1535 0x107460b42438d56 0x15cc15d85da89d7 0x1b5439387af8e56) (w 0x233e350852f0dca 0x13a42db84eb0485 0x233c21484190d42 0x13b40e6828b0b6e)) (q (w 0x78439542438ed6 0x974275c52f0daa 0x155c2db841d0d42 0xa2c3b581cd0d56) (w 0x2411b83450486 0x1632121c1f30486 0x183c3ab89c50976 0x11ac24e86250c52))) (q (q (w 0x1b5436d86df0ae6 0x21442ac4345883a 0x2a2c24e86250cbe 0x255a25ec3c7097a) (w 0x12f44e2860f0c4a 0x1b9225ec6ab083a 0xd1420e84bd0f5e 0x1adc14581cd0d56)) (q (w 0x266a1a2c76b0b6e 0x16342c884b904ea 0x1894314865f0eae 0x11ac2b9849d0973) (w 0x1b5436d86df097b 0x31c42884b88f5f 0x280c39544b9893a 0x189c32b84b90dca)))))) (q (q (q (q (q (w 0x2a2c06387af093a 0x25d430444b9839a 0x11ac31b86f90d0a 0x1cbc39e82bb0a5a) (w 0x1ebc25c86eb0e4e 0x1db406384b3039a 0x7cc1a2876b0012 0x14342aa44b98516)) (q (w 0xa1c36b81670402 0x1b545f387ab0a4e 0x15cc15d8836919f 0x307c620895788d6) (w 0x182440f816692eb 0x207e33c86e1050e 0x1a241438af102cd 0x9d4214881f12ae))) (q (q (w 0x1b944ab872a903f 0x7344ba881f0a5a 0x26a240fc2750966 0x59c2fc82010cae) (w 0x11ac15d828705da 0x1bac39e86850f56 0x10a43b581cd103e 0x9d40638419082a)) (q (w 0x5b42ef88cf0b6e 0xf3c05287651636 0x12e420c8a9b082a 0xa2c1a28009018e) (w 0xd163b5824303e6 0x19dc2b882831131 0x100225cc0bd14fe 0x164425d8571122e)))) (q (q (q (w 0x12e413682750c9a 0x1894314860f0eae 0x30c423586ab093a 0x1b5400486df046e) (w 0x16dc24b81cd0d9a 0x25ac5a644b98ed6 0x176c31785710bfe 0x1aec23582bb093a)) (q (w 0x7cc25c80090d4e 0x1dac1a285b70516 0x22145c1cd0486 0x107414544b99862) (w 0x90c1a284b90d56 0x7a20f9c1cd03e6 0x1ab2121c20702da 0x1c53d41f383e6))) (q (q (w 0x279c58c428b8096 0x12e60e68c40868b 0x2fd42efc35914f5 0x14bc35e464d9872) (w 0x2fd462246778c9a 0x12e433b86858fa6 0x12e60e686e503e6 0x152c55e89890569)) (q (w 0x29ec33bc0450096 0x1de44e346bd800e 0x243978233013e 0xd1415b84b908c2) (w 0x15cc39744b983e6 0xadc25c8469128e 0x13b435e8c1f068a 0xaca25cc1f30ed6))))) (q (q (q (q (w 0x177a145cb190516 0x239c23045df800e 0x1af62b9894708d2 0x2435e852f0e4d) (w 0x14bc39546bd8d42 0xadc2ef86bd0ef3 0x12e432686a10516 0x2af40b3428b83e6)) (q (w 0x177e2b989468973 0x22326c72f183e 0x118423183d90cee 0xd1415b864d08d2) (w 0xa2c0f9876b09da 0xa2e0f9828b0d0a 0x11a439785730435 0x1142338463078a))) (q (q (w 0xad410f82270972 0x2435d854b0362 0xd1415b87030c5a 0x10640f9876b09da) (w 0x1c0210dc28b083a 0x311233bc41d0a5e 0x86c35086770fa6 0x2d92145c1f30516)) (q (w 0x86c1458bf50366 0x1dac2db81f30966 0x1a8429786e48437 0xd4c5f888d48517) (w 0x12cc29785310de6 0xf6432346778d42 0x177a342c46108c6 0x1c9c39586bd8576)))) (q (q (q (w 0x1a14234852f0daa 0xa2c35084ed0cee 0xa2e0e681f30436 0x1aac316864708cd) (w 0x1bca33bc419083a 0x2194297853114de 0x18b459a800906b2 0xa2c20c841d0d56)) (q (w 0xa2e0f986a10966 0x118c281846913a9 0x1b841a9868589f2 0x15cc3728c410a5a) (w 0x19cc620481f8dde 0x1bac40f87f70012 0x29447846738966 0xd5440fc0090fef))) (q (q (w 0x149c29686f5119f 0x14a446786f291cf 0x118423188e70e46 0x19344e3846904ea) (w 0x307c3978c270576 0x9d440f867a8c9b 0x7d415d85df138e 0x15cc342835906a6)) (q (w 0x11a44a281ae8cf7 0x13f427c84630a06 0xaec29686f906a6 0x12cc33d86db0e4e) (w 0x1d920d7c6730c9a 0x140400481e5013e 0xd4c27e8a6f08ce 0x6bc395852d0dfa)))))))) (q (q (q (q (q (q (q (w 0x6be33984b30c9a 0x1e2c1c983cb10b9 0x149c29686f500d6 0x86c0d7828a89fb) (w 0x6be0e6876b03e6 0x1eac29489f50de5 0x24e227ec4fd0e46 0x17dc143865f14f2)) (q (w 0x7c4100897b02ce 0x152c022804b03d6 0x10541e283cb09fa 0x307c0e280c51536) (w 0x246198c270e5e 0x107421486ab0c5a 0xa2c33981af0832 0x7cc3b58497039a))) (q (q (w 0x1dac2db821b0966 0x86e1468008835f 0xa2e35086471669 0x8ac307894d171d) (w 0x8044bd81670bee 0x12c46208c1f03e2 0xd541ac81eb03ea 0x1aac2a580450096)) (q (w 0x1aac20e828b0012 0xf141ee83d70436 0x1dac0e6846108c6 0x2d6a145c1f3035e) (w 0x86c15883dd113e 0x7dc335421b846a 0x2420e89190fe6 0x119c43f83dd0d56)))) (q (q (q (w 0x1cac37982bb06a6 0x14c459a86e50daa 0x11a40e686a10a5e 0x7cc0d7828b0436) (w 0xa360f8897a83ef 0x7ac0fa8c41183e 0x114025835506b2 0x12c41a9803683eb)) (q (w 0x7d400482370ade 0x86c24e862f0bfe 0x7cc23381cd08d2 0x1aac06281c483eb) (w 0x107421486771536 0x7d60f9849703ea 0xda10dc9d90e45 0x183c20083091416))) (q (q (w 0x1aac20e849d0c4a 0xf741eb84550012 0x11a40fb81f5078a 0x16dc0f981af0516) (w 0x21741c741af8ed6 0x7d6297870a83e7 0x6bc2768543101d 0x9d458d41f78ed6)) (q (w 0x2846158ac3188e 0x306c0fb81af0012 0x1a3a0fbc1af03ee 0x231a145c6ef08e2) (w 0x182c61444018732 0x248c0f88c1f1882 0x11c0838b350d42 0x20544e944fd800e))))) (q (q (q (q (w 0x309c6208c290ae6 0x24081872f183e 0x205a323c62309fa 0x310c41b815b04ea) (w 0x1a842b982bb08e2 0x309c6208c29038a 0x41c59a872f183e 0x1aac2148497008e)) (q (w 0x2420c81cd083a 0x106420e86ab0c5a 0x7340fb86230c8e 0x7aa0e2c1af0ed6) (w 0x2d242808417071a 0x6cc510809b0146 0x7de4308c450012 0x1c2c39380010e01))) (q (q (w 0x1c521c6c52f0a62 0x140c15b84510d36 0x140427d8a310682 0x195c1c686a10366) (w 0x127431286270f9a 0x3e400481011582 0xfb4259886109d2 0x6bc25981c503ee)) (q (w 0x12cc0d7886112fa 0x21840d741f7838a 0x8921c6c1c50966 0xa8c15282810382) (w 0x18bc2ff85d305da 0x176c24e85df0aea 0x7064c382bb08d6 0x1b9437584bd0ddd)))) (q (q (q (w 0x9740e087ae844b 0x22c07c82250d76 0x7dc1c680090136 0x22e35681af039a) (w 0x217c54d80a3022d 0x7dc0d7838d0116 0x70615e85de8117 0x1bac377868f0516)) (q (w 0xb044e942258d9a 0x1a445ce89468503 0x1a5c346852d102a 0xa92140c7250502) (w 0x11a40cf849d0ee6 0x1bf41a987770a02 0x1cac36f852d102a 0x28c08182250502))) (q (q (w 0x12cc43080f90012 0x10745fb86aa844b 0x22c43082250832 0x6bc0e681c503ee) (w 0x14b437a408b8966 0x1e2a0e2c21b0a4e 0x22a0fbc0490082 0x15a2045c76b0b6e)) (q (w 0x2402384410b6e 0x8d445988cb0146 0x12c404581af0ed6 0x284051856e8437) (w 0x240fb81c4844b 0x28404d8b8e8503 0x6bc3b585b70502 0x309a140c4b10116)))))) (q (q (q (q (q (w 0xd46158c1f0346 0x59c5ec8688806b 0x71420089ee8347 0x68c6158c271882) (w 0x7ac55081f1006a 0x2402080470a96 0xa042ab81af04ba 0x22c27685b703be)) (q (w 0x8940e6821b0ed6 0xd6258808b035e 0x16dc20e84fd0011 0x7340d780350d56) (w 0x16dc4a541a38ed6 0xf5c4598009020e 0xd4112876b0346 0xd60d7808b0962))) (q (q (w 0xba40b18ab111d9 0x11c08287f10e42 0x8d42db80090092 0x7860f086ba8347) (w 0x13fc28486ad057e 0x10740048049008e 0x9740d186a10d56 0x1dac2ab81af039a)) (q (w 0x1ab210dc08b006a 0x2a6c2ab825d09d6 0x26c3de86a1039a 0x22c0d7821b0146) (w 0x68a10dc76b0b6e 0x9740f041a38736 0x31423588da83c3 0x14c433f872b0de6)))) (q (q (q (w 0xafc0f084190a5e 0x11c27f85090d5a 0x3e400480490082 0x68c35084970aae) (w 0x6bc04580350436 0x6bc60581cd0ed6 0x10402389e28347 0xe2c1ae41e18092)) (q (w 0x6a40f5855509fe 0x59c27282010a1a 0x1e940b68303060a 0x9b4139856b04a6) (w 0x24050809b0146 0x6bc0d185b703c2 0x68e04580350ed6 0x55a10dc8eb0ccd))) (q (q (w 0xc0c1f888e90a8e 0x86c1eb845d092a 0x41c27f85090a16 0x240248041008e) (w 0x1dac0d784970d42 0x86e0d1808b006a 0x16dc35082f90ccd 0x28404d80a30ad6)) (q (w 0xd40d7876b0436 0x15520d1c1a30116 0x80428687670732 0x5b4181816709ca) (w 0x15c413a82530f4a 0x15ac13682731536 0x24050809b0146 0xd40d185b703c2))))) (q (q (q (q (w 0xd63b581af0116 0x22e0a381450cc1 0x51e54881051875 0x7120d1c3b116d1) (w 0x18459880850762 0x8345488135009e 0x6be24b81cd0b5e 0x182427a8a830aa9)) (q (w 0x1a41d88751072a 0x8341428639101e 0x6bc00484970b5e 0x73401a876b1592) (w 0x86e0348a50835f 0x203c1a9806914dd 0x6bc24b85af0c72 0x1f240e680351592))) (q (q (w 0x73401a81af1522 0x6be1d88b8c806b 0x9a2140c0350d71 0x2504562428b849e) (w 0xafe11a879a8547 0x7ba17cc179170d 0x224a1c6c1ed1686 0xe6e0028a6707c6)) (q (w 0x9ba1ebc0050c95 0x29b42b284cb0b3a 0x10060d882b484df 0x1ad2220c0450729) (w 0x43453d44518a3e 0x2b1c3294495800e 0xfbc07744bd8faa 0x13d60f586a089d7)))) (q (q (q (w 0xdbe182836f0e8d 0x1a8227ec8150d49 0x26e4004450982f6 0x18261ec886c8aeb) (w 0xe22311c3cb0229 0x20d42ac438991ea 0x191e0d986a08c5b 0x1252325c5ff0f45)) (q (w 0x193c2af464d86aa 0x7ec332464f90ee 0x194e2e186b483f7 0x1a82330cbb70d55) (w 0x7a4350466793da 0xb042b988368ce7 0x19ee0d88a0c8cef 0x2d2342c361072d))) (q (q (w 0x2d607780f504a2 0x1c52344c37509f1 0xd0e39986fd0686 0x1a365da85230e59) (w 0xd0c22785050e19 0x10521a1c6570c36 0x19d2282c019002a 0x50c357468f8282)) (q (w 0xc0418184908287 0x19f40a086688d23 0x14b4372408b8116 0x1a3437a41418dc2) (w 0x189c1e04669976a 0x1a6e32a8bb08d2f 0x1fba36ac5230d69 0x297c35046df8b8a))))))) (q (q (q (q (q (q (w 0x1bce18a87968dcb 0x7b237aca910d5d 0x2fc07746f9841a 0x3242ee470b8152) (w 0x1c3614286ae8bbb 0x1c8e11d87b10afd 0x1b4a392c8070d41 0x4dc34540fb81f6)) (q (w 0x290c35d41378cea 0x4dc35346d38d4e 0x1cae2e186f6826f 0x1b5a396c22f1539) (w 0x2722399c6cf0a52 0x30c4a94747904a 0xacc39682b08ea3 0x1d9e0be8a008e5b))) (q (q (w 0x1e4c4c980470b9d 0x20942e787468ee7 0x19b60b8866c8b9f 0x1d1e18f817d0999) (w 0x1a823bbc2971829 0xadc54a47ab980e 0x19923d7c2ed03e2 0xbc209dc68b0276)) (q (w 0x11c3c947af8f5e 0x213c36147b19326 0x25244b246c3919a 0xc5c13947bd93fa) (w 0x198633086a2862f 0x2aaa105c20b0d41 0x18c44894807803e 0x205600b81848c63)))) (q (q (q (w 0x205e0f48a2b03d5 0x207e0d989610a01 0xf5a42fc3470fad 0x247431743d7802a) (w 0x2336027812a9127 0x12823dec4790f79 0x17dc4bd48cf8f82 0x237c0d484b491b7)) (q (w 0x237e0ff876703d2 0x2082473c0630729 0x3244f04821818e 0x23b6498813291d3) (w 0x212a478c10914b9 0x1c06648f58392 0xf6446249138006 0x135c147894e922f))) (q (q (w 0x233c417491982ea 0x248e13a813e923b 0x4ac4a0c44301ed 0x3bc2218088928b) (w 0x252e0938088928f 0x13fa4a6c0790265 0x18c5ed494f86ea 0x76c0ec813292af)) (q (w 0x39c044496b8a3a 0x16d443a49758256 0x22d41ca48758b66 0x6cc03481ef09f6) (w 0xccc19688aa916b 0x202e405889a92f7 0x1f624c3cad10c4d 0x28641cb47d99766))))) (q (q (q (q (w 0x266e01a86ec932f 0x1846308861b0895 0x133230dc29104d9 0x15cc44c49a982f6) (w 0x101e4df84069133 0x20c24dcc2070d41 0x12c24a49bf9562 0x70c15241bd837a)) (q (w 0x8843fd41c3838e 0xa963c686a0838f 0x1a820ddc1bd0375 0xf1c22741bd95ee) (w 0x1b6c17186d08ff7 0x13e41b5874c8da3 0x1d361008a968db7 0x1b824e4c1b30f5d))) (q (q (w 0x12bc37b46c58d8a 0x11bc56846e18cd2 0x27560d48abe93a7 0x8be530822f13ad) (w 0x20bc4ebc9c90d41 0x277e1a9846693b3 0x27860328023010d 0x1efa4f1c48b179d)) (q (w 0x222014c0290182 0x4aa1dac05b076a 0xb2415947bf8152 0x58c0b2821693cf) (w 0xb1c0fe8a9493eb 0x20540f44a01834a 0x29411e481583d6 0x281e0be8bb29407)))) (q (q (q (w 0x219a3ecc7d903dd 0x25b443848678366 0x17362e685e090e3 0x1d74257832b15f9) (w 0x12843f389c28bc3 0x1dc476441f883e 0xcb44cf475d805e 0x1182196c393072a)) (q (w 0x872476c45d15fe 0x6c419781ef00c2 0x1adc17187909433 0x1aac05b825314fe) (w 0x3bc2bf89570012 0xbc1878311061a 0x12a423489fd08f2 0x59c05789e3087a))) (q (q (w 0xe54184824d0682 0x2023c8c3af00d2 0x2b54017835500be 0x91c053405f86da) (w 0x241c12d4a2b81e2 0x22d412c8a2b01be 0x2441183250ace 0x1a41ca801306c2)) (q (w 0xc9615a874484b3 0xc94133845301a5 0x1b5a192c00701e2 0x18842ff851f16a6) (w 0x1adc35683c70896 0x91c229856b0d56 0xc9413a8847050e 0x964025835703de)))))) (q (q (q (q (q (w 0x59c2be80810026 0x225c18383f507ee 0xcb402f851d08ea 0xd042dc846906da) (w 0xebc0348395049a 0x1842192c6b50f22 0x112a229c9c5078e 0x8c405383c51436)) (q (w 0x1a62229c4530d6e 0x46650e81190a3e 0xf1c05382310d6d 0x242298119078a) (w 0x20400980e701c2 0xd2c1b881670d5a 0x10f435588c90692 0xc942548419086a))) (q (q (w 0x9341a086b50f22 0xebc03483950612 0x10f455880f08233 0x2014118c7530366) (w 0x44c47f8167012a 0xc961d788c70222 0x11641a3843d0951 0x10f41a4880488a7)) (q (w 0x27f222cc24d0693 0x12a42b3c11d187a 0x464229832508b2 0x466034824d075e) (w 0x44c47f80950461 0x18ec0b385670222 0x231c034824d0952 0x2561268349075e)))) (q (q (q (w 0x202118c20d1009 0x225c1fa83f704b2 0x1a402f84930afa 0x1484363425986da) (w 0x148439a43258d96 0x17dc2f18b2d0e4e 0xb8c371434985e2 0xd2419242e38dd6)) (q (w 0x29fc36882e3173e 0x9d44238253016e 0x15fc07780090d56 0xbc1878311061a) (w 0x268412c89fd015e 0xdb40b3851d0462 0x25422c84a908d2 0xc2412683410b72))) (q (q (w 0x4641d78069072a 0x7c410281ff041a 0x17c23a40958412 0xd1c21e84a908f2) (w 0x7fc04a85b9075e 0x1a8202fc24d00d2 0x170c02f80958836 0x4662e1809480bf)) (q (w 0x1a820e6c5c10399 0x81c51742598402 0xc962e88b2c85c7 0x2e621180b9080a) (w 0x250a1a3c3531721 0x52457c434986d6 0x10f64678934880b 0x6cc0f581890f19))))) (q (q (q (q (w 0x11660508bc288a7 0x3b4078833b1111 0x124e08081288677 0x1bda2b3c07d1299) (w 0x17460d8824300d6 0x13fc2c383050a39 0x136c25a8c0d0b3e 0x90c2e88a4f0cda)) (q (w 0x6c4132823502c2 0x28622e8c06b008a 0x99c1a2832f03a2 0x184657481e8868b) (w 0x99c11385d1068a 0x73402081b1002a 0x89c1218610868b 0x1bfc28787088ba3))) (q (q (w 0x1f145d846118e3a 0x16f420d463b85de 0x16f4266869e8d33 0x1a64350878d096a) (w 0x9942d88267046a 0x15f2365cb6f003a 0xdac4a7437186e2 0x10dc21f80cc8afb)) (q (w 0x1b4660c871a887f 0x28e21a8c35109fd 0x2a2c35746d78bfe 0x1ab40fc863a8dd7) (w 0x1ad435786a70d76 0x1a9c34586bb0582 0x16bc08288cc83f3 0x7ba31dc1350dea)))) (q (q (q (w 0x1b2c13381b1068a 0x161c2cf43458b6a 0x161e13280b101b6 0x2cc1fc842d0b3d) (w 0x89c1198587019a 0xfe6365800304ca 0x13c0cd819500fd 0x1bd42d7810514ba)) (q (w 0x1fc2d7442d826a 0x2efc3504587826a 0x1c6e2de83450dff 0x16f436581b70d81) (w 0x41434a4727868a 0x7641594745821a 0x136c1cb81670082 0x13fc60284b3097e))) (q (q (w 0x8d439386c106ae 0x1c6c2de86cb044e 0x15c40fc44bf868a 0x231c2be843f0b3e) (w 0x6dc00182b312b2 0x86406e812a83f3 0x147403183f906f2 0x1c8402682e902ce)) (q (w 0x33424a81f90556 0x76c25984cb0632 0x6dc1ab84ff180a 0x9941138233046a) (w 0x16f4365800304ce 0x1a842da85bf0e36 0x1b0425f85c1068a 0x167a06ec5bd068a)))))))))) (q (q (q (q (w 0xfe431d85990886 0xaa4167842d16b2 0x16d42de8265046a 0x1c6c0318135068a) (w 0x37437a85af009e 0x76e36585c10b7e 0x3141fb81bb0921 0x4a40d58b1f06e6)) (q (w 0xacc4ac812f17da 0x16bc082804f03b6 0xd1406e81350dea 0x8d42e085bf0b6a) (w 0x1c6c36582270466 0x6ee1bb839081bb 0xce00180510065 0x18c2028c1b309f5))) (q (q (w 0x27c3fb87a50c36 0x232c4598507121a 0x211c0b341db846a 0xc0fb41f98316) (w 0x11c40481f684cb 0x59c0b68af483ef 0xe5c1b5839484cf 0x43e0878462868b)) (q (w 0x23ea1fbc2bd0d75 0x9c20c1c183181e 0x11040f940dd81ba 0xc6448483cd10ba) (w 0x59c13d889a87f3 0x2f6449c80c5051e 0x241fc80350d0e 0x1a7213dc2351346)))) (q (q (q (w 0x51c2b88be9148e 0x12bc426890b0f96 0x2f413a8b470fc6 0x1bb411a80090f0e) (w 0x261c24f442d8e7e 0x4340a383990e26 0x1cfc07c88c70e8a 0x259c5cd8926828f)) (q (w 0x21741cb890d098a 0x2c7c0e580430096 0x1ec415b8147114a 0xc4c20e8281085a) (w 0x8d420c827b0d56 0x230213dc5bd0b6e 0x59c14786790116 0x228c4b38b9b016e))) (w 0x243418484c50d56 0xec442e83971102 0x72c021804b0732 0x22e3d88235163e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19109802627395240610011181250073182240),(5,972895730972352647),(20,6752269527285920596103),(21,65289410570967669760229511),(25,435807186068978857755702050955),(26,9150620989088540336225),(27,1990862),(40,1062978719843836079),(47,8301967175609681649809),(55,7674777888649368436870),(69,22199243671217640628070349790545555642720365248536),(70,1058459725174284427),(71,846853145309220565352855535686),(74,1966254),(86,64383048328715367900954771),(90,534854175943384603354314457224),(92,299616249334424700353090347033),(103,117659959230615),(104,9335146994218279608473),(110,9187320823005027131558),(121,1121524412602171542),(125,1022612225890252600466699935773),(126,1824007880823758854),(127,85771571437601),(135,8117553791813754781831),(137,119859250954395),(138,123709286916303),(140,1843374),(146,121508719665298),(152,66497856869826268782346380),(155,105563586494497),(156,85772108308513),(157,85771571175457),(158,1884207),(159,4612122915974116999197),(160,126457663193152),(161,123155504037921),(163,188591443240206516133445338153122699419142735719571516),(167,869295894763380881),(171,1058466322915647630),(175,33853944816841031007174696),(187,981901830581215370),(193,8486439136440018600103),(199,74962330121229603585056975),(209,1085496716705276043),(215,1085487920612253835),(221,7637875395503328444557),(222,1053944579802603566),(224,2535600816706162261670368614023197),(225,1414190210337841178),(226,15705358542),(227,34758831188952601950732314),(230,1581239),(231,8670983144970064019631),(234,9298240006266692165771),(235,41875144472763757057525538908229812372),(237,623995230382283470967301136556),(240,1085496714557874315),(249,1085484072322023622),(250,126458467663919),(251,529900905477604360850783690886),(252,842274846687944858),(253,79172421034033),(261,132504104607790),(264,8892389092256384262289),(268,1080969475564880016),(269,1085481321395208337),(274,133605830647955),(279,581900431904289392926215250055),(280,128654740152465),(289,1085468127255675049),(294,1013423729169260689),(299,2072623),(300,132503030833198),(303,11437499272096421175334),(306,1035945575932190859),(307,70729023460508926341406892),(311,330794342172799683370721218246018749218966),(315,1842038771873669164),(317,330794508184297523506648916027535528763416),(320,1117019163707097185),(322,105563317608481),(325,6973693518111768363158),(326,11806713413031996907552),(337,76171477315281164759916679),(338,1058448727910498350),(351,8966158060200966676649),(369,1085494515534741673),(370,869297544030822539),(377,1974396),(378,12953559227),(380,70729798237272470224715911),(383,186372858675272),(389,623994928667413969166757707983),(393,1117015867252736089),(395,7932924208295196278922),(402,12654984380961251581974),(406,995414828620832910),(407,96768768655499),(413,66800678634040638034854036),(417,69291121041790809157195973726378098714),(418,113813212414094),(419,1058470171944542347),(420,7564079388915934544008),(424,1062978718434410635),(431,8634062630277010899082),(434,1974368),(439,8929291605748087439565),(440,111611974221965),(446,102816485187731),(452,8929264587446643253417),(454,6899915548466227757198),(461,8929206034605582499975),(463,106390084321065885076029457),(468,1085481323207401670),(474,72845344589573134576918664),(476,132505379938449),(479,1080987069898670224),(480,12987016787981905813536),(484,931039717331005828323848421448),(490,941344690761965702),(491,1089990971020664967),(502,117655865139289),(507,138542559223837),(508,73451135912682525975765131),(509,1099011912359174291),(512,842270998598467723),(514,65289410557456870878118033),(515,1670883296013762582),(525,1966127),(527,284755528844462396549617623062),(528,1425487),(534,2810231495502830170800018465135804206042513505),(539,136903762043084),(542,299610809205174961964300107801),(544,936862535571259531),(545,14832836817),(547,1058466873409659027),(550,240188176272891670371462545434),(552,1966187),(553,1058448728514699406),(555,133055739748507),(556,981883135527706767),(562,8117553797862142460051),(569,1062978716488294539),(570,123709890977992),(573,139103053766856),(575,1139531116342493384),(578,139103322218696),(580,106115288629401),(582,8929066404873044705419),(585,56826413324833400558870668),(604,6899893027718841974926),(606,8302003220902327795859),(609,128106460790951),(616,626446022704158281875865084041),(620,15772475506),(629,65289853522512868277403784),(630,15705358510),(634,96768432914478),(638,1135009371148263485),(642,118761685377159),(643,8966135553199758000274),(644,127005875298350),(647,34760233285634986286137366),(648,128104850071694),(649,1058458625931321514),(650,8892375592454766067885),(651,76171182140358783877128334),(666,37783396492999085485949016),(667,1022601344229814078840305811543),(669,36574175444400737622622240),(673,1085481321395085451),(674,9298167934925336166493),(677,1085468127255666827),(689,896308694488260742),(691,66498631664601462463430801),(692,9298276039463032750258),(694,1099002567986659442),(698,8523368657784717525126),(699,1139547611231699122),(700,123154966519841),(701,1103511113872875695),(702,129206643695786),(703,65288783476248604570755208),(707,67706930240855147390500897),(708,66800715464475091397607563),(715,29319845686888028321480733),(718,131957033476281),(725,111611974123661),(727,123158188392481),(728,101167351849095),(741,83569393803297),(742,2908467),(743,8965964399368870273158),(744,72844680538322124993282214),(745,3547451),(746,37782916774058281973399612),(747,11437733493362508881970),(748,33853944816845430664527916),(749,37783211944481459865616416),(750,972895730502393991),(751,309521584070576447957808676896),(752,73450914556265487023046834),(753,3383607),(756,3547447),(757,3383611),(758,3416379),(760,2842939),(761,13872496542762679066649),(762,64685206127272410331078795),(767,3547457),(768,118761685926023),(769,3514715),(770,1090000867430719627),(771,76171182131347190535807123),(772,990912328974688403),(773,4612122915974116933661),(774,1013431426891784399),(775,3383639),(776,4908897787115656909824773274877974),(777,3449175),(778,3514711),(779,8486488679886492393677),(780,2842945),(783,986403780672577675),(785,8302021239699354034383),(789,3514721),(790,1445719259778662482),(795,4464548965583463874585),(796,1917158),(797,67707963330605608711839777),(798,3121523),(799,136349643120727),(800,3449203),(803,129205167022126),(805,15975443353523980795952),(806,8929210537655454359691),(807,284755830743754298146871984154),(809,1843312),(811,3416445),(812,455612715245090992391564951686),(815,3383667),(816,117659959230487),(817,7140032177226189398194071995605024),(819,1058448728715903022),(820,16108044494),(822,1121523314097250473),(825,96768433111086),(827,309521584070553915114117136413),(829,69520134529876093897367686),(831,9150621011629736509529),(834,70730204160229230425260170),(836,1058470171273437386),(838,131957100494927),(839,83567246057489),(840,1135030266232520905),(842,1135030266030686301),(843,15348200029416728420384),(844,2039855),(845,15200680130468276559932),(847,16108044518),(862,2535600816706162261670369016897568),(863,16108011694),(864,16108044462),(865,37783396492986988307562525),(866,9150512907648506642489),(872,8855446079355061403737),(873,138551351279677),(874,1966159),(875,1950164195794616352),(877,8707921672962785812686),(878,8929061902373466005673),(879,1687745),(880,133606770761934),(882,1040432681274490926),(884,131955221332032),(885,138553499271261),(888,3570137421548684402711922130141318),(889,968386083560824967),(890,123158188490785),(891,16108011726),(892,1085463728604979342),(895,16107815086),(897,128658297241686),(899,1058466322848104590),(901,65289927079803932852248712),(902,123158188458017),(912,129206173802669),(913,4381461043096104420541146531512456),(914,1044962120432017454),(917,15436882126),(918,8965964399368870363290),(919,133056612319346),(921,128656686399546),(928,1094495120471548102),(929,15436726385),(930,9298167922280885215325),(931,1040455773166362759),(932,113813011112078),(933,968358042658816138),(934,1085470876840091821),(935,103366643605651),(936,1040450275608043655),(937,1058459725644292241),(938,136349643186265),(939,3449209),(940,1139531116342124698),(941,1445722008624889912),(942,5131915148679515103442208753328265),(943,4219253764885110406635521900691482),(944,1062978718232862859),(945,119311441690777),(946,8929174493463661822102),(947,1040428282691068039),(948,1884273),(949,1966310),(950,2072806),(951,83022926962826),(952,1884353),(953,8965964399369407144070),(954,131951059804241),(955,7121285482350571135129),(956,138553901154351),(957,1117024664621293736),(958,1094495670428688586),(959,1058466323519676623),(960,119311240405195),(961,977397681265098894),(962,116562259992721),(963,1094475876802961555),(964,954876934080757899),(965,8486466158039661658246),(966,1058448728514674830),(967,8670902062582974505095),(969,1094478076094898346),(970,129204092354606),(971,968386083359498375),(972,9298276025712023183453),(973,1040440377856114857),(974,1044962120431952007),(975,1094477525801844870),(976,1013423728900579470),(977,11806479192865622130736),(978,1135043461982617785),(979,109962371203209),(980,118211527385238),(981,1687726),(982,9150666051479267508390),(983,96720965439677298989531168),(984,1094478076094898315),(985,2629947),(986,1044962122311065775),(987,1139531116141191322),(988,37782916796576829731733536),(989,1581152),(990,8929264586899236511901),(991,66496823744058005826723980),(992,2892097),(993,1445708812874547232),(995,309521584070549411513952895005),(996,120407060603014),(997,102814874558598),(998,3383643),(999,2892123),(1000,37783396492986989851140125),(1001,1058472370967634059),(1002,1013428127551529110),(1003,1040449725382910154),(1004,932341341542989970),(1005,936862533691826311),(1006,36574286084320138514333728),(1007,828762948898177171),(1008,963870386218524806),(1009,1040432131183337622),(1010,136345952133207),(1011,2892119),(1012,106114953126063),(1013,1040445877025063113),(1014,1687665),(1015,1966286),(1016,103366643826827),(1017,29319845722916825407553568),(1018,842269349062525062),(1020,8670811988390934077609),(1021,12765664863547799822362),(1022,1094504467595583658),(1023,2842967),(1024,1085494517078286505),(1025,1917041),(1026,1966314),(1027,109413756493959),(1028,1040432130981970062),(1029,8486326530506415587471),(1030,1687655),(1031,1884366),(1032,1917007),(1033,1917134),(1034,8486322025807343861928),(1035,8597218666330316988586),(1036,66196252509633430609363084),(1037,842269899086766219),(1038,932347939015483531),(1039,71032730812568866141888668),(1040,972895731307700371),(1041,118211795427475),(1042,846779546028187787),(1043,72543814295617704243101838),(1044,1135039063399211180),(1045,1080987070167130256),(1046,1040445877024571527),(1047,11806208971939372072977),(1048,8929070911221921120426),(1049,6494024117452704669832),(1050,3039553),(1051,37783211921949166198521888),(1052,932325396946477190),(1053,113809252556943),(1054,986406530055766216),(1055,3039543),(1056,65289669010057027776749704),(1057,1544801199621603384),(1058,136352394813555),(1059,102816753819802),(1060,98967926169768),(1061,101716906614956),(1062,8633918497494601515146),(1063,3121467),(1064,138555109056627),(1065,936862532081139847),(1066,13651153631026661179442),(1067,8633913992245169733770),(1068,37781330205425513064038426),(1069,93469629595694),(1070,132505379938511),(1071,8523382168583667310797),(1072,129207784136843),(1073,1058466322848465038),(1074,129207784038539),(1075,9335137998015013806255),(1076,105561236906039),(1077,986406529451647123),(1078,990912328639144083),(1079,968387732693991562),(1080,8670956116774760177821),(1081,96218677321870),(1082,76473487377727443290259635),(1083,11585073225236054728730),(1084,851282596369686674),(1085,1085481323139809415),(1086,9150688548034176155800),(1087,1094495120404332698),(1088,1040449725315760270),(1089,968390482010407111),(1090,7084252354570109820987),(1091,73450914497709894297575559),(1093,995413729243439254),(1094,1085485721589465289),(1095,8855301946026721869968),(1096,123709622509772),(1097,1589874576673144864),(1098,1116998273120706712),(1100,113643639274792352479641625),(1102,1135043461982617789),(1103,136355885326525),(1104,58337054090517623562469515),(1105,1094477526070509718),(1106,1094477526070542490),(1107,977398780709625990),(1108,133605831188693),(1109,1058466322915647686),(1110,118209782145162),(1111,1135043461982658740),(1112,120410617782426),(1113,1094498968359362743),(1115,828762948898070675),(1116,127007620407462),(1117,11806479192865420607517),(1118,109412682498185),(1119,1544788004408262688),(1120,29319698144468883111936022),(1121,515043509127709532471063355532),(1122,1040449725517127830),(1123,114363102093451),(1126,66496823744058005491163275),(1128,309517654212968340240143351840),(1129,1085494518957400233),(1130,8670987639222433071242),(1131,100616656593031),(1132,55616491349509745386070151),(1133,15200680102428179562528),(1134,9298240006267967209642),(1135,599232802376341099175820443793),(1136,1058459725509836934),(1137,8670983144970466771151),(1138,114363102478471),(1139,936862535235281035),(1140,972895730905047175),(1141,8671005660219421343883),(1142,8117553796211801292946),(1143,824256049930616982),(1144,8080516178031825715357),(1145,896316943107408007),(1146,101716906614955),(1147,1058449279075877039),(1148,1040455772629491847),(1150,29319845722928921377816598),(1151,981870491076845706),(1152,36574286156395326617550880),(1153,8670992145571644792974),(1154,7600851288121161212048),(1155,98416425255046),(1156,1040450275608510671),(1158,133605831123122),(1159,8634058125577939419334),(1160,1058442681200779430),(1161,117657945956491),(1162,1117024664621220025),(1163,8523382168583599734931),(1164,72846303851798961763590289),(1165,1040449725516931207),(1166,240186966941167111731060932625),(1167,9298240006267967611082),(1168,76171182131347190535807180),(1169,6825858310558175469597),(1170,13651113095330674655303),(1172,972895731106144394),(1173,869298643475431581),(1174,544757697290793403921059741836),(1175,1135037413930393772),(1176,139103053611165),(1177,1666456664415027250),(1179,8929206035155875692742),(1181,1139544311555645621),(1182,986374640459923590),(1183,222108463186019),(1184,66800863101481375130353800),(1186,4239479217460481894408915371786376),(1187,4482848325663525781442146834940040),(1188,1013431426757615773),(1189,547232368480420023590592848008),(1192,127008761258150),(1193,1040450275608019079),(1194,8929066404872709161106),(1195,62871780292669494613074056),(1196,1058449279075721355),(1197,118207768879242),(1198,63475173277808086433841299),(1199,76472638732920062094139546),(1200,8043694750228364476572),(1201,1666456664482406482),(1202,8929264583050610270409),(1203,1094477526137757862),(1204,139100906021032),(1205,623994324093756131316914692244),(1206,121510733349021),(1207,37782916796570231252451357),(1208,1040445326933483655),(1209,8929061901822569136274),(1210,36558171682005433899783182154179158156),(1211,11806479192865622130720),(1212,990912328638898323),(1213,1058466323519627465),(1214,986391133134340230),(1215,842273746773524627),(1216,127008760782983),(1217,65288746528717261354746001),(1218,139100905865373),(1220,842273747646120104),(1221,8523238036351483216022),(1222,130306826453197),(1223,106115557032093),(1224,986403230916870298),(1225,1094478076094898330),(1226,53199119357155448965939336),(1227,8634058125027579117706),(1228,1044962122311327951),(1229,74961887183172657987985472),(1230,14020088512500852293692),(1231,121510599155912),(1233,1094493471136735379),(1234,1094495119531794579),(1235,1058460275534569670),(1236,1040455772025577647),(1237,1094477525197996179),(1238,12987052816778589241376),(1239,102816485367922),(1240,1040455772629557383),(1241,1094495670428213395),(1242,1044962121035997319),(1243,1053939631262097546),(1244,132503030800430),(1245,1040449725315375251),(1246,9150666051479267909830),(1247,8929070911222122463402),(1248,130306356682952),(1249,12618090910408166268950),(1250,12618090910408166268998),(1251,309521584070535900715876286496),(1252,96722736381154319414001696),(1253,27808651550416138681237526),(1254,972895731106570441),(1255,106115557187752),(1256,106114953126033),(1257,1032515441575152628214060523546),(1258,1058442131310518414),(1259,96722736381093845670412320),(1260,96722736381093845670297617),(1261,7674777882602323132555),(1262,116008611299462),(1263,1058466323049865370),(1264,62870636662092568835793031),(1265,68009641239055374371422353),(1266,1062978718233125003),(1267,869297543829495962),(1268,1013428126947156118),(1269,1080990369574109323),(1270,1058448728716075162),(1271,309514329630138468605683433504),(1272,1094503917571096746),(1273,968387729405624455),(1274,1080969475833340078),(1275,851283145454321821),(1276,103916399558813),(1277,71032915212461105579409543),(1278,123709890822301),(1279,102816485294234),(1280,106115422871725),(1281,1089987120515678387),(1282,1058449279075868826),(1283,1040445325121503367),(1284,13872514559911175979096),(1285,932356186829086859),(1286,8486322025257252274310),(1287,12987070831177367224400),(1288,896312544523829383),(1289,124807925784691),(1290,120960977551507),(1291,1044962122311000233),(1295,1094478076094881962),(1296,71032730812578761746538634),(1297,1094478076094660755),(1298,76472675500278829288685715),(1299,62871485144761566481203340),(1300,8117414157133615882380),(1302,134154512908402),(1303,1040428282691272873),(1304,103366643761299),(1305,544755278406032920444406988938),(1306,10403111055),(1307,8633913987295756763182),(1309,7933036814230610911367),(1310,968388282986668167),(1311,1139531116342476954),(1312,76171182131344440615600298),(1314,8080651300866537078923),(1315,37783211921949165929889821),(1316,96768164479022),(1317,113811198722191),(1318,113809252540462),(1321,9298023808193931870364),(1322,9298023808193931911324),(1323,8966135548799832473746),(1324,73450730012249808406995078),(1325,1094498968963571890),(1326,6899906535768945041562),(1327,1040432681274695830),(1328,8670811983992216232071),(1329,8523413684433464967302),(1330,58337496812368794716569736),(1331,968391031765778567),(1332,73147133372170714242826386),(1333,846779546565165170),(1334,1040455773166624934),(1335,986402131404865678),(1336,599232499111764944048062873734),(1337,111829918476942290041921591),(1338,72543814313632103021019278),(1339,1044962121573064870),(1342,1089992620221554834),(1343,1099011909875818634),(1344,9298140864396686942298),(1346,74051170959814380025741344),(1347,76171477238698530483658866),(1348,62871706577752443885592712),(1349,138553095626845),(1350,1085496717980573866),(1351,85768417058849),(1352,105563586043937),(1353,1058442130840731787),(1354,846779546095444138),(1356,6936818043812968784040),(1359,134155586650226),(1361,824256600088977543),(1362,9298276039463032791218),(1363,36574286124867380446691360),(1364,8523328107792261324935),(1366,1094503917571063974),(1367,1094503917638443174),(1368,102816753819818),(1369,101716571013289),(1370,76473487157030168680571050),(1371,995415378779332754),(1372,6862977020473640075402),(1373,1139539913509134509),(1374,842269349196808334),(1376,1135026963334570077),(1378,1094477526137757831),(1380,1884334),(1381,9298248963432396005392),(1382,73450324183863695800156299),(1383,1058470170803527855),(1384,1032515441575152628765896966170),(1385,842274846889312426),(1387,986399381686542483),(1388,6899911046515666509959),(1389,7969961829223346929810),(1390,1040445325188653191),(1391,792729753027223687),(1392,6899893028269067485329),(1393,96217066512527),(1394,123709286916241),(1395,96768768532615),(1397,132503232192687),(1398,130304678682797),(1399,15704973479),(1400,1085496717980590253),(1401,990912328102027403),(1403,1053944579802652841),(1405,65289410719586457463455889),(1409,129204227498030),(1410,1085496716705767622),(1411,788210208870621322),(1412,131955825459350),(1413,792729751819272330),(1414,995413729243398294),(1415,1425521),(1416,4746623651983399795855580090941575),(1417,118209782145048),(1418,129755929460842),(1419,9298240006267967250602),(1422,1040432681274720431),(1423,114363102224523),(1424,13688047119174080364604),(1425,1040428282355720238),(1426,1040437628540108969),(1427,8080516174183870578843),(1428,15503081578),(1429,8671010152272834715817),(1431,1139513522210095258),(1432,1058442681200550027),(1433,846779546028318867),(1434,15705358383),(1435,96768767647783),(1436,1040432681274704047),(1437,119857236893723),(1438,1916975),(1439,1094495120404390089),(1440,11806208974138395328529),(1442,8966176086144348250259),(1444,1135036313881682090),(1445,6899911046515666370695),(1446,1099011912090706067),(1447,1135043461982863577),(1448,41875225666782005104206695762565955729),(1450,15705161775),(1451,8855301948225745174700),(1452,4868293345967603203088656224075916),(1453,1099011913835569335),(1454,118761685672083),(1455,138553901826172),(1456,792729753027199111),(1457,98967926202513),(1459,828762947891437703),(1460,1058460275534078091),(1461,6863017558368784269427),(1462,1085494518957334697),(1463,842273747645841542),(1464,9150666051479267631279),(1465,74962256293718159898493070),(1466,1094495670428459155),(1467,1040445877024596103),(1468,623994324019996184869332181137),(1469,55616380669045303061651592),(1471,6752319075129433923726),(1472,932341891634380939),(1473,1058459723698135179),(1474,71032730817082911062605962),(1475,70729798237268071574225031),(1476,932345739992227975),(1477,1058466322915647623),(1481,1062978718233125037),(1482,129206173704365),(1483,72845455256526777952116878),(1484,100615582834826),(1485,103916131229862),(1488,65289705903524282327285908),(1489,842269349196734606),(1490,76169411027718040785748122),(1491,932341891634348167),(1492,792727003308638254),(1493,1990896),(1494,1425515),(1495,932341341543014539),(1500,824254950418817166),(1501,16980484143),(1502,833266547921584281),(1503,16107814959),(1504,1062978719373934731),(1506,7651278950),(1507,76472675437228434505547921),(1508,119857237680263),(1509,119859250946183),(1510,133606770761902),(1511,66498483964537087903039633),(1512,75263159371343042257780872),(1513,66196547657538609962229900),(1514,55617266144289887205113992),(1515,76472675473257231524511897),(1517,62870046285209169762017416),(1518,74962256293718160435437736),(1519,102816619585650),(1520,74962256293718160435380270),(1521,111829881506892948957519927),(1522,707145415577936006),(1525,83569393999959),(1526,465519862336850895076083253388),(1527,73450730066282560789627019),(1529,8965959893569615552647),(1530,71031291808897980798419078),(1533,968387729405649031),(1534,8117553796212875042955),(1535,74962256302714915336290446),(1536,623994324019910590635405590667),(1537,1040450275608486038),(1539,1687599),(1540,120410953375858),(1542,119310837670039),(1544,1581168),(1545,1040455771018895529),(1546,7121285486749087408281),(1550,1040432681274703918),(1551,138554170458236),(1552,123155772473377),(1553,8671005660219421614219),(1554,12987070831177367224352),(1555,128658297012282),(1556,128658296766492),(1557,128658297274458),(1561,1058470171944280203),(1562,56825306493165181198278796),(1563,842273747041992851),(1566,62871558931738411075223692),(1567,1425511),(1568,128658297061440)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2535520,get4 s2535520 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2535520 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131445180b711f9 0xe5c48686ab0612 0x1041cc885d1102 0xad446387450092) (w 0x22e2db82350116 0x94c14e8aa70859 0x2d6c0ba82750ae2 0x9cc1368ac11522)) (q (w 0x26c08587cb0146 0x2a120bac009046a 0x29fc13a86790b96 0x5ec3f18967017a) (w 0x94e4c982b7046a 0x21345a284af03b5 0x72c11a83fd04a6 0x105a0edc8a51326))) (q (q (w 0x94e18c83db018e 0x1aac0ed842d0d0d 0x22c004817504a6 0xa0413d85bd0b6e) (w 0x276a045c6af0b7a 0xfa45ad41db963e 0x76c1fc885d07e6 0x9ee11a82530012)) (q (w 0x76c15b83990879 0x10a40a282350f62 0x2d340fc8272851f 0x1f742b883f994fe) (w 0x22944c981cb056e 0xa0c147800902ea 0xa3e0a282350852 0x22940e5823507f1)))) (q (q (q (w 0x2dd438943f99326 0x10b62b8889f0bb6 0x5d44c982b707f2 0x2d0221ec73f0012) (w 0x207431786a10bfe 0xec42a984a10ce2 0x1ec40ed82b70732 0x8d40a2828f087a)) (q (w 0x1b9a147c5b70b7a 0x15342f0881d175a 0xe8e0ed83a30aa6 0x2dd437182850bb5) (w 0xfe415b8571113e 0xe8c00481751326 0x9ec189828f0dde 0x3542de82350b6e))) (q (q (w 0x10b20bac6af0116 0x28c1fc427b856e 0x248c136428f96b6 0x9ec3b9874f0d3a) (w 0x268c189427b846a 0x24147827b0832 0x2fbc486427b8e7e 0x76c15b885d028e)) (q (w 0xd40a2827b0f62 0x35435781751336 0x16f42db82350116 0x542a6882c8117) (w 0x5fc18e88a30996 0xa1c1088166828f 0x16bc1428a9111ae 0x744514175958a))))) (q (q (q (q (w 0x224c3c941db803e 0xe6427b827b8942 0x541898395072e 0x2b1413a80c10192) (w 0x107413d428f83b6 0xe5c1cc86ab09ee 0x5e400b818313e6 0x1a9c147827302e6)) (q (w 0x9d411a86b902ea 0xa8c0a384b1158a 0x22c0ed85b70b7a 0x7342e186a90d5e) (w 0x5e00b8bf28117 0x51e45281cb03f1 0x264a045c08b1755 0x8d41368273028e))) (q (q (w 0x5d61568b26828f 0x12720c1c1651569 0x374135427b883a 0xc0c1e58a3e81bb) (w 0x5cc14880dc851f 0xe8e473806e8547 0xbea1fcc7590de9 0x1a9a216c213052e)) (q (w 0xe04346443d8276 0x12560038a7e887f 0x10b225fc1ad1519 0xa1c45b415382a6) (w 0x136e10a8918885b 0xdba2ccc15113c5 0xc04379436f86f2 0x17e0aa805e8bb7)))) (q (q (q (w 0xca2f0caed00a1 0x9f405c403382c2 0x7de02081f68173 0x1bc21d1c0030745) (w 0x9bc462461b82c2 0x18c60d981ea84df 0x7da01ac58b0069 0x1c56641f78006)) (q (w 0x186e0ff861a8d0f 0x2d82137c31904dd 0x1074553468d80da 0x1b2e3f489b68d3b) (w 0x2ffa200c10d0801 0x1e7456e819500da 0x21a435146e7863a 0x1bc63e0827a8ddb))) (q (q (w 0x1bce35386af05da 0x1c6e3a489c10725 0x1ab435c83c710a9 0x1cfe0b686a08e4f) (w 0xca1adc36b06b5 0x1144c840338082 0xec09947458082 0x4b2089c1170226)) (q (w 0x65451741d783ae 0x27bc3534773942e 0x1e4635686a50d76 0x45a3d8c2a302cd) (w 0x8e42b747c590c2 0x624477456f87b6 0x1fde02081168313 0x2136002800700e1)))))) (q (q (q (q (q (w 0x215609a812f0de9 0x25da434c6ed0d71 0x7ec35a488984f2 0x1e463c881fb8d4e) (w 0x1c2a449c0bf16f5 0x6444b348978ec6 0x29a0b6c16d0ff2 0x44c09647f9817e)) (q (w 0x1bec29687288227 0x118c53e84668df7 0x22d615d88d09137 0x2f448381b50fb1) (w 0x22de52f8b1d02f6 0x21404181491179 0x23261d68b1e8107 0x232e33a82830d71))) (q (q (w 0xc3442e84411119 0x16ec2dc870c8883 0xaa455980ec919f 0x204a154c09d012e) (w 0x110c04388d180d2 0x2a43a78a2501de 0x1bd457082d311ee 0x233c2dc802d16c6)) (q (w 0x54a467c5bb026a 0x5c431c48ef85ea 0x23445b181ed11f7 0x2d8c570810113da) (w 0x1bd40168ae10552 0x241e09a8b6311de 0x4b2485c8f711a1 0x404054818b1282)))) (q (q (q (w 0xb40438ae103da 0x1bd4483890b16c6 0x241e09a8b6311de 0xaa408089ed1005) (w 0x23bc016816105d2 0x2012154cb6315c2 0x1ad4154890b91ee 0x2d8c09a89070b86)) (q (w 0x170c40242a9919e 0x241e5b188f7119f 0x20122e7c5cf0d6d 0x23dc483870d0b8a) (w 0x4e2483c2a916c6 0x2436357870d0592 0x1e540348a2f101d 0x246614f81df0c62))) (q (q (w 0x27e41658b6311f6 0x23ec46881ec91f7 0xb2c4fc8b631232 0x234648685c7026e) (w 0xa6a47dc163120d 0x73417d85c106fa 0x206c00488cf0e1a 0x23ec09a86390ece)) (q (w 0x1da214dc23111a2 0x2435a8a6102fa 0x28144ac820d0202 0xa6e468829b11ee) (w 0xa6c09b81390f75 0xbec14a8a988537 0x1da610488ef139e 0x170c5d180690fdd))))) (q (q (q (q (w 0xa6c3b486f502ce 0x170c3f7481b826a 0x1a41b88084919f 0x59446783af049a) (w 0xa6c3b486f51036 0x58c1544371826a 0x17c3f742a98536 0x1da437a8371041a)) (q (w 0x17e15481350536 0xabc004822f162d 0x2564518820d16c6 0xa7c0ef879511ee) (w 0xaa44fc8805045f 0x1d9c31c437180be 0xcea3b4c20d0f96 0x4b402d822d1616))) (q (q (w 0x1da409482b1108e 0x4d40578371041a 0x27e4412822f0536 0x145a19dc2a900be) (w 0x774599874d160e 0x2d8c0b381a500b2 0x8bc09a88250676 0x8be02f82a913f2)) (q (w 0x298219dc0a90925 0x2ac400480ed0036 0xa7c0ef87951462 0x2094106875d100a) (w 0x242a14fc0af13f2 0xa7e4fc829f0b6e 0x2403280231329 0xa7c5b181671666)))) (q (q (q (w 0x17c4fc822f104a 0x8be09a829b0552 0x1a9c34581371175 0xa6e35386750506) (w 0x13bc25685cd0445 0x113c22585590122 0x1ab41e387270fa2 0x300c46740918d72)) (q (w 0x9fc04886ab018a 0x197c3e6825d096e 0xb0435c899d0caa 0x194a111c1cd0d4e) (w 0xa7e2c782eb0a7a 0x88c04884350d55 0x1d5c14d829f04fe 0x196c2ff87cd0cbe))) (q (q (w 0x21444ce865d0caa 0x1a9c160825d096e 0x1ae435d868b039a 0x2c741158aea8123) (w 0x170c5d542239672 0x24414dc6b704ff 0x11d424289fd0b7e 0x884361409188d2)) (q (w 0x149402f86a0853f 0xa7c52386a50276 0x1ae442886a710d2 0x11a435a85bf0b8e) (w 0x121435d84750d5a 0x24435189fd0d16 0x17e2e1827f0d6e 0x1ac4048c5210ca5))))))) (q (q (q (q (q (q (w 0x1a8202fc05f0277 0x94407742a9903e 0x1164157425181ea 0x25c09542c18566) (w 0x1a8211fc23f0142 0x76c190437191ee 0xe5402285748643 0x296222cc00b0fae)) (q (w 0x26c3f14485800a 0x12bc1124493846e 0x13be3e08c24844b 0x14f63bf897b060d) (w 0x27b22e6c06d0d41 0xb1450f46538f3e 0x1d361498b668d87 0x29ca3aec3571415))) (q (q (w 0x1e7435047698ae6 0xf4c4b689788f3b 0x1f4612a812e87a7 0x206e003804f0166) (w 0x1c3240fc1cd0d4d 0x26c431c4825839a 0xe04045878f096a 0x12d44d88b349177)) (q (w 0xe0404588bb0d42 0x16c4079891491a3 0x22e4431854d002a 0x23940bf831d136a) (w 0x234409e80f386a6 0xa7245dc8bb0d42 0x9c40118197044e 0xa760e6802104e6)))) (q (q (q (w 0x1c5a468c3b10d3d 0x21d2477c7190a4e 0xb0415981dd023a 0x262427389690606) (w 0x16c427b82730332 0x5fc41688e5002a 0x12d42da85b7136a 0x4761c0808b1362)) (q (w 0xf0c0cc85b10689 0xc740bf88b90ef6 0x13c408e41dd936a 0x16e410c81dd11ca) (w 0x1e3c0e685b70b6a 0xe0404589b1096a 0x7762cd80dc823b 0x1cdc05b84230a1d))) (q (q (w 0x1a0c10f87350e1e 0x235c3cd85251316 0x15343bd81610332 0x163a10cc17f03ba) (w 0x17fc32489d91596 0x2a02211c6450cbe 0x13c62af855b078e 0x186422544238846)) (q (w 0x1c7c3cc83c7105e 0x108e21187130ce2 0x1cf4417841d09dd 0x1c44337873b0e3a) (w 0x106a211c5790846 0x87c21184ef8b86 0x16c41a0827304ea 0x86441688e5002a))))) (q (q (q (q (w 0x1a84355811d03ba 0x133c25584b50f1e 0x5fc18e89b51362 0x22ec1c0808b103e) (w 0x243c25f8988823b 0xc4403680151016 0x13942a6830110f6 0x22c259859b09c2)) (q (w 0x47445d81990702 0xc0419a8b108433 0xa8c27144238006 0xe5419a854d09be) (w 0x47410c85b1100e 0xd843c786be8433 0x201c1cb88bb068a 0xa8e08e80030b62))) (q (q (w 0x3c135819d1311 0x154c25f8b4b15b2 0xe541cb83610546 0xc2d88807068a) (w 0x22c08e84b31176 0x27620cec2190702 0x15cc317872f0bfe 0x23ca10cc69d04f6)) (q (w 0x1e3c1c68997044e 0x89e001806d02f2 0x14bc33582190e51 0x7342d7421988d6) (w 0x1de410c81f48547 0x89c35082a30d5e 0x22c2e185b70b7a 0x1afa0fac2750702)))) (q (q (q (w 0x1aac0ce81f5044e 0x47608e88bb103e 0x1c0439489ad0e2d 0x7d63478664833b) (w 0x9c413981991311 0x1c1420f870e8433 0x149430887350d06 0x66415f826b043e)) (q (w 0xebc3bd88250626 0x1a8445d83990762 0x26c42558aa9136a 0x19c0bf829d016e) (w 0x20b408e8ac9063a 0x89e08e80671592 0x1a7a14ec42309cd 0x2ee437c829d136a))) (q (q (w 0x19c113817914c2 0x1afa113c8bb023a 0x26d214ec2270b7a 0x89c14e817f03ba) (w 0x3741448b62853b 0x89c14e817903da 0x59a08ec11d00ce 0x5e4001811d1572)) (q (w 0x1fcc357422780da 0x1b4214ec69509fa 0xcd614e86b10a42 0x2fb42d581bb00b9) (w 0x218c1708bcb066a 0x26d440385b502ba 0x6540c882071772 0x1440f81cd044e)))))) (q (q (q (q (q (w 0xc08e88571572 0x1b40bc81ed03e2 0x1e409441bb904a 0x8743ed807980fa) (w 0x58c03681ed039a 0x9ac12582711736 0x2ae42de81790512 0x215c40388631796)) (q (w 0x6ec144806d02f2 0x1aba03ec11d0006 0x207c03e829d17d6 0x20940f681f10d56) (w 0x6ec144880710c6 0xc0bc811d10ae 0x5e43a685b500da 0x26d20ddc09500fb))) (q (q (w 0x2e1c5e6422789a6 0xc1c0808b155a 0x89c4d8831d02fe 0x9ac07984b484d7) (w 0x9bc1cd40f39362 0x5fc00188ad12a6 0x16fc11380f30376 0x5fe00a885281e7)) (q (w 0x3cc2de81df0d7d 0x6ee06489f281e7 0x209c010807b0729 0x1f447480c90636) (w 0x16fc036817903da 0x3cc350407d8b7a 0xd2451d407d80fa 0x19c18d87970f0a)))) (q (q (q (w 0x30453381350046 0x89e1438bd481e7 0x2c407783f10acd 0x1640e880810f0a) (w 0xc44222426b932a 0xa44c180210162 0x89c135816702e6 0x19c01180f30dea)) (q (w 0x1f40e681350546 0xc17c40298182 0x89e5c486a081e7 0x51a014c0291049) (w 0x22cc28380a3013e 0x42c61b4147846a 0xd5c4f242358012 0x27c04d89de84d7))) (q (q (w 0xc035867a84df 0x69410081e8853b 0x2c7c02642a382f2 0x18c463834b00a6) (w 0xbe62df86f480a7 0xc464f68a531409 0x2219acae70d41 0x223a087ca15021e)) (q (w 0x153c264436182c6 0xe360be898103da 0xe6e4c0817d16e5 0xfc626481990f59) (w 0x66e19e819b09cd 0x3c219ec3b102fd 0x28c04c8ba5108e 0x29c0558ba4883f))))) (q (q (q (q (w 0x15042d240a7883e 0x178446e40ab85d6 0x108e3ff844e883f 0x111629c853f0f71) (w 0xc1a25fc7c112ed 0x16f435c44d3868a 0x8ec43c813089bf 0x134e18c84d28263)) (q (w 0x112a270c7cf0895 0xb4c3c944e38c06 0x107e0d9841e8a0f 0x247229fc3471709) (w 0x5160a282830852 0x1e32141c14912e9 0x1f8a2a0c01b002a 0x12c4cb4579848e))) (q (q (w 0x5ec4bf459b872e 0x5e40bd80348b57 0x7b426183948b63 0x178613780088987) (w 0xd4c18d806d072d 0xea618783a88637 0x184644883a1134d 0x2b4a30cc17d14c1)) (q (w 0x7a458e82af03a2 0x2f444a466b82f6 0x6fe0e681bf0012 0x15ae2b5859510f9) (w 0x2b6a2cac3030881 0x2cdc150466f87c6 0x8842f485d304be 0x19c655686b68bd3)))) (q (q (q (w 0xffe24c83ff089d 0xe941a2805b144d 0x172e2e5867c8cf7 0x118233eca5b0d6d) (w 0xeb41c9447788ee 0xfce1f9889c8d07 0x6cc4ff84530971 0x12e64d586b688a7)) (q (w 0x2272242c4850d6d 0x66407b468f8b5a 0x1bd2273c19b09ce 0x172c33c427f84fe) (w 0x2ce41158b628b97 0x1640b34679963a 0x1aec3d186a48da3 0x74449647018d4e))) (q (q (w 0x26a435041d383a6 0x1c3e10089108e0b 0x1c461aa896d17f9 0x1ada38bc7fd0d6d) (w 0x160435b422b8456 0x12be25786b68b03 0x16122c1c5570b05 0x1e7c35b45858aae)) (q (w 0x12d62ab84b48e3b 0x1ada2b2c5650d6d 0x155c11e45618ac2 0xf8e2ab83e2847b) (w 0x1ada1e6c3cd0d6d 0x155c1f043d187a2 0xf962ab83e487c3 0x1ada1eec3dd0d6d)))))))) (q (q (q (q (q (q (q (w 0x155c12043db87b6 0x8e611c86b68483 0x181211bc2370d6d 0x21fc35b46058aae) (w 0x12ce2ab84b28e3f 0x1ada397c8b30d6d 0x155c49b47359146 0x34606886b68e6f)) (q (w 0x259239dc8a90d6d 0x1d0435b473d8aae 0x1d364d286b68e83 0x1ada185c5570615) (w 0x155c53847799366 0x1e4e2ab89728f1f 0x12323cbc55714d1 0x155c22b448d8aae))) (q (q (w 0x1e6651186b688af 0x1ada1fdc3fb0d6d 0x15dc35b479b954a 0x15a62b486b68aef) (w 0x1ada3cfcac50d6d 0x2d6c35b47a392ce 0x1ee652b86b68f5b 0x1ada3e7c8870d6d)) (q (w 0x24ec35b47f3967e 0x125624a86b68ffb 0x1ada3ffcad10d6d 0x2dd435b480793e2) (w 0x1e1e3c386b69017 0x1ada01bc0370d6d 0x2f3435b48259756 0x63e2ab818e904f)))) (q (q (q (w 0xdba36ec5570db9 0x155c1eb436f8aae 0x1d962ab876487af 0xe22343c6870d6d) (w 0x155c32643898aae 0x1df63be86b68c9b 0x1ada07dc0fb0d6d 0x229435b472d8e5a)) (q (w 0x214e2ab89be905f 0x237a418c5571061 0x2abc35b48758aae 0x21f64c986b690f3) (w 0x2d3a045c08b0d6d 0x274c35b487f8aae 0x223e2ab8954910f 0x1ada00bc0170d6d))) (q (q (w 0x76c35b425384a6 0x60e2ab818283b7 0x1ada44ac5571135 0x155c11f42bf857e) (w 0x15be2b786b6847f 0x1ada190c3210d6d 0x141c35b416d82da 0x1b0e36186b68a0f)) (q (w 0x1ada112c2250d6d 0x124c35b46538ca6 0x226e2ab8a028927 0x1ef20a3c1470d6d) (w 0x88c35b47bd8aae 0x15ae2b586b68447 0x1ada2abc5570cdd 0x19e435b427f84fe))))) (q (q (q (q (w 0x19e637086b68cdf 0x1ade3cc87f50565 0x167a33bc2790ced 0x107438946e18832) (w 0x213c2d247138e12 0x1f9c4e247998542 0x28a408b812e8fcf 0x22760738080909f)) (q (w 0x28b2451c5b70779 0x74417048a58142 0x22ce10f8a2c9153 0x22ee05b8c030cc1) (w 0x169229cc5390b49 0x107a2d2c5f90cae 0x24bc2aa48dd895e 0x1a41d883930986))) (q (q (w 0x69e0d38b808987 0x20560b081a51029 0x215246fc62b093d 0x1ac2472c6f505ba) (w 0x5ae0b4816b12a2 0x270a09cc1390d5d 0xfe2211c3c70846 0x2f9404243f988ee)) (q (w 0x148c36c447793c2 0x27141c2849a8db3 0x18743e686130c4a 0xe1c3f38a0e870b) (w 0xf1c1c2844b0706 0x97c41f8be28707 0xe1e5908768870b 0x17942f682a10e65)))) (q (q (q (w 0x1864004426384c6 0x184e13c82ec8937 0x18660e6885305f5 0x18762b984cf0b1d) (w 0x1bba399c39d0941 0x184a377c4fd110a 0x3cc01a46f18de2 0x1f9e41c85ae8ed3)) (q (w 0x20e604f8a4b1591 0x2eb4594889507c9 0x27c0048045146a 0x1a64350483f802a) (w 0x199458981450d72 0x2402287d70732 0x5441f86a10d4e 0x73404f8a4b1072))) (q (q (w 0x2e6403e863e828b 0x23ac31c483f8012 0x16f441548539732 0x20e641c8852910b) (w 0xeb435686eb1395 0xe5443183410b6e 0x164c31c83970976 0x183c29086490d6a)) (q (w 0x5420186b91196 0x33441f807d003a 0xf1405b88391226 0x1ac40e686a7013e) (w 0x19bc44244bb8d56 0x23945b1466f8526 0x23f446086eb0b5e 0xc2433786b9083a)))))) (q (q (q (q (q (w 0xe640f6859b007a 0x7dc2fa817b1012 0x2e6435581cd016e 0xf7c1818ab70d5e) (w 0x12ec04f83e509b2 0x20e65d68b288cdf 0xf9441c806b0cdd 0x19be04f8b990976)) (q (w 0x19bc0fb804b14dd 0x27c52588091732 0x240c07948398976 0x33408e801d11f2) (w 0x27c52588091072 0x210c20148398976 0x26d435c88cb099e 0x244c066883f00fa))) (q (q (w 0x1a9c04f83c5016e 0x20fe25d86ab039a 0x202446481b51009 0x27c08c88439496) (w 0x46641f8b990976 0x107418483991181 0x16bc35c83970726 0x1ad40d185bd028a)) (q (w 0x2dc5d685250d66 0x1a8435786ab039a 0x46433783551072 0x232a08cc83f1732) (w 0x210c35044bb8b7e 0x170c35a876b0a4a 0x46420588e90012 0xd5c401466f813e)))) (q (q (q (w 0x18c35a8803872e 0x20e40a288029073 0x19bc357840f0d6a 0x102c04f88e90012) (w 0x138424f48038232 0x4ac345846d09c3 0xd0401f80490732 0x5140ae8397072a)) (q (w 0x23a4004840f078a 0x1c34357809f0816 0xfbc06281cd0cde 0x4641e586ad07d6) (w 0x5741d888e682bb 0x102c4748009081e 0x576401809f0232 0x11b62ca878903e5))) (q (q (w 0x57423683571009 0x27c20588e90012 0xe5a2cac119081e 0x165433786af028a) (w 0xe420a2c119081e 0x5141c8c0630f0a 0x103c004815d0b2a 0x27c08c840b11d2)) (q (w 0x22e41e883068233 0x218c0bf8345096a 0x4aa0a2c015099a 0x23320aec03f0092) (w 0x55425445958292 0xeb40bf4155875e 0x5400e88630d3e 0x51408c809f01a6))))) (q (q (q (q (w 0x27c069801d0036 0x16f41e1466f8232 0x19bc0bf83e10606 0x34c00e8015068a) (w 0x218c4688119013e 0x34c00e801502fe 0x1a7a1e1c119013e 0x218c1e183d110ba)) (q (w 0x34c00a801d02fe 0x20121e1c119013e 0x5fc1e8878990ba 0x34c00a801d10c6) (w 0x2b9a401c119013e 0x13f436648398aa6 0x20e40bf44fd8dde 0x200c1f0882b175a))) (q (q (w 0x46404f80d302fe 0x22fc20146cd8cde 0x1bbe3988719083a 0xf1405b85af0d9a) (w 0x5400e88630d56 0x34c0bf83990cde 0x1b361e18119013e 0x100c3f2866f0d5d)) (q (w 0x1aac1e186250c1e 0x672201c0b7078a 0x2dc37784030a4e 0x19bc43186ab078a) (w 0x5400e817f0732 0xf0c08c809f01a6 0x100e3918568833b 0x100c4f386cb1829)))) (q (q (q (w 0x36406d83e10b76 0x308451980af0162 0x33c366819d026a 0xd14337800f0006) (w 0x12c41cb845508b6 0x34c00a801d10c6 0x23441e18119013e 0x5400e817f10c6)) (q (w 0x33e08c809f01a6 0x33a0ceca331841 0x34c00e801b028a 0x2092067c119013e) (w 0x27c067814587ca 0x67609a819c868b 0x5400e80030d09 0xe641a084e08787))) (q (q (w 0x5400e817f072e 0x150408b819d02ff 0x1abc54586ad187e 0xf0c33885b70d62) (w 0xc1e283450b86 0x464069801d0036 0xfbc18283e5156e 0x45e04f80cf07be)) (q (w 0x33c08b833d0289 0x33e08c809f01a6 0x2194236806b104d 0x30c04f83cd0012) (w 0x25208bc0cf081e 0x23841cb414580d6 0x103c04f80c3022e 0x21744124117819e))))))) (q (q (q (q (q (q (w 0xf3408b80cb0016 0x33c2058119013e 0x1ab4545817e822f 0x2c41585b70d5e) (w 0x4641e280cb0286 0x103c08b8737013e 0x4aa0bfc0cf0816 0x21444b1419d8296)) (q (w 0x1ac432f85bd14c6 0x20ac24f852f0c4a 0x1d741c786a10732 0x1abc545800906ae) (w 0x67219ec737078a 0xd5c1cb80410072 0xd162d78c210012 0x20ac1ca8a4b00dd))) (q (q (w 0x30c1a2833d0b6e 0xfbc04f811902fe 0x103c08b873707d6 0x1d2a037c0cf0816) (w 0x1a8208bc0cf013e 0x148429286b113f6 0xec400a83970d6a 0x1bc08b80cb147a)) (q (w 0x33c2078119013e 0x33c207806f011a 0x5845dd882880df 0x1a8427f88b90302) (w 0x1d7402187450966 0x22ac4318353068e 0xd4c00a81f30012 0x1bc60483cb10c6)))) (q (q (q (w 0x33c2078119013e 0x23604f876e80df 0x1e2208bc06f0c71 0x102c22c806f079a) (w 0x5fe0678117081e 0x12d4263854d1009 0x102c08b845902fe 0x1be03780cf081e)) (q (w 0x45e09a815d0de9 0xd2c01f8c3d060d 0xfe3c280630722 0x1dbc4cb86230729) (w 0x1bc067840f013e 0x27ec1d6876a80c7 0x277404a8395072e 0x18c0468395075a))) (q (q (w 0x18e03780cf081e 0x2192046c3ad1009 0x1d841cb415d8966 0x604265417f86ae) (w 0xe5c414815d02c2 0x139c046835702fe 0x45425383cd07de 0x16fc2e183a3074e)) (q (w 0x33c207840b0b72 0x18c00180cb00de 0x2832046c09f0232 0xf3425a85bf031e) (w 0xe540258115075a 0x2343ae806b1416 0x103c03780630006 0x29ba025c119019e))))) (q (q (q (q (w 0x242434f406386aa 0x242450681b50096 0x1ac0258003039a 0x1034217878280df) (w 0x2342e2806e811b 0x12c4e6406f80d6 0x242403786be819f 0xc06980cb0096)) (q (w 0xe46004119839a 0x46201cc055007a 0x1f5c35f41198b8a 0x15c1a5814b128a) (w 0x574020808c82bb 0x3843b1842f08da 0x46420680db01c6 0xc06580d300de))) (q (q (w 0x24ac089408d839a 0x20403f83730426 0x41c0208057029e 0xb5c28c4119820a) (w 0x576089837f05b6 0xde41a884b51379 0x5c4549417f808e 0xb5c0b38bbf0d42)) (q (w 0x5fc089815d05aa 0x10402b80370dee 0xefc08281070092 0x10d421d814b0232) (w 0x11cc33441198ec6 0x6741bc86ff0406 0x4a416a82d702ce 0x4643b180570296)))) (q (q (q (w 0x303406d80e301c2 0x73400180cb01a6 0xcbc35040db811a 0x1bda08ccbbf01c7) (w 0x23408c415d8996 0x96a08cc18d0326 0x1d0412084830b06 0x6061f1803682ff)) (q (w 0x5fe0e6879702fd 0x5fc2dd85c70d21 0xc0c19885c1006e 0x13c0a5812d0062) (w 0x4a402a803d02ce 0x34c06f8119131e 0x73400180cb0296 0x122202ac0db011a))) (q (q (w 0x52c02a80f71142 0x36c0e680030196 0xbec0fe86fe80ab 0x162409741198296) (w 0x80c37f405780ae 0xbec08c816702ff 0x2bc06c808d0296 0x73400180cb00aa)) (q (w 0xcbc0b886f680ab 0x263c04686ff0406 0x18437f405580aa 0x64c0f386fe8233) (w 0x46c24480f7031a 0x1040a582d7131e 0x5fc17d418f808e 0xc20bfc14b052e)))))) (q (q (q (q (q (w 0x1fa414a857f0e7a 0x2efc40386a103d6 0x5fc0a586690dee 0x2340c780d30092) (w 0x1540208107008e 0x73400180cb01b6 0x96c1fa85828063 0x59c08980370482)) (q (w 0x20410782f701ae 0xec020814b010a 0x41c082818f02fe 0x32c04680db00aa) (w 0x16ec2e081cd0006 0x1ec2bf81668093 0x34e0a582fb029e 0x12406980df14c9))) (q (q (w 0x5fc01d80410296 0x23406d8055031e 0xc40e680030196 0xee3a580318b8a) (w 0x2f12024c0af0251 0x1563508bad0a5e 0x1a9c32480ab0b1d 0x28144f3865f056e)) (q (w 0x281c25587cb0ab2 0x15cc2d081b3083e 0x148435888050fde 0x17ec35a85250d42) (w 0xaec29c408d8cb6 0x17ec2d086a70e02 0x171c055c6a50cb6 0x1ad42b983c7011a)))) (q (q (q (w 0x8bc21a81f4811b 0x1d744e486e70aea 0x171c18c86a70156 0x1bac345808d0d56) (w 0x16842c5844908de 0x1ac440287ef0ae6 0x1ad429286a10a42 0x1314549408d8bf6)) (q (w 0x220418e830b0012 0xd4c50a8a4b072e 0x11a42d0808d0d5a 0x148435888050fde) (w 0x23635a85250d42 0x4b41bd820900b9 0xadc054812905f6 0xa9c150800901f2))) (q (q (w 0x52c0cf81a9036a 0xdec01c805c8157 0x2bc09485bb025a 0x8240fe8167131e) (w 0x263a01cc14b0406 0x2202ec2fb145e 0x196404d87e100de 0x7f401c8167015e)) (q (w 0x52c02e82030412 0x13140f7405d839a 0x21142ad406f8a02 0x12ac2e086250cbe) (w 0x1a8c35282210a02 0x32e1a98807039a 0x11a40658c2104f5 0x1ae403486ab142a))))) (q (q (q (q (w 0x245c2e386af0b82 0x22aa065c35304de 0x25b4077830f066e 0x2854065814b0152) (w 0x245c27f836f0a7a 0x32e1a9880704de 0xe64357814311bd 0x98445581cf0bce)) (q (w 0x22ec05c827d0612 0x1a9411080cb0cea 0x14f43558a1508d2 0x9bc48b84ff06de) (w 0x1a8c0348353100e 0x2e62e086b9039a 0x2e459589cf15ad 0x1bc43140b986a6))) (q (q (w 0xbba037c3530172 0x37205cc6a703f6 0x32e0b2828915b2 0x34e484804b1805) (w 0x154c41640db886e 0x28b206fc06d15ba 0x40c096414b913e 0x1dfc0f9414f92da)) (q (w 0x5fe1a980d30632 0x59a0c7c5b5083d 0x6cc3fe8abb0ee6 0x2e4a0cec4af11ba) (w 0x90c0b341cf8a1a 0x81c0f641cf839e 0x34c22187d683cf 0x30cc4be8bf483d7)))) (q (q (q (w 0x32c3d841f382f2 0x79e0b881e68197 0x85a13ec9f70e59 0x15a216bc8c303a2) (w 0x241eb80670cf2 0x40408481050556 0x58c0b082e116b2 0x16c18081df05ae)) (q (w 0x170c2dc81510866 0x58c4fa88c28617 0x5442e1830b125a 0x16c182830103be) (w 0x1ac408e880c8617 0x5cc2578735115a 0x1e7c3d88167150e 0x12c44da8b5482e7))) (q (q (w 0x2b4c54381990d42 0x1e7c3d8816702e6 0x141c16582cf0f96 0xaba0b9c10514d6) (w 0x1a245c541998516 0x1c7a145c92106a6 0xf3c056433786a6 0x12441f58b0c815b)) (q (w 0xd1641e8b0c867b 0x16621a5c1f50d4d 0x1dd43c843519036 0x814350437b8d5e) (w 0x34c19c8998840b 0x70623881c08673 0x81c2aa85b70a35 0x1f7c5b5439182c2))))))))) (q (q (q (q (q (q (q (q (w 0xefe3c28b688747 0x534385819701e1 0x20c20a6c0a9086a 0x1a820cbc2cf035a) (w 0x14c433343c38fc6 0x2fc58643df887e 0x11ac3e1897687cb 0x100e3ff85f887eb)) (q (w 0x104a205c4a51295 0xf6c3fc440d817e 0x5ce0b9882e8867 0x10de37b819d0cd1) (w 0x74a018c0070061 0x5940cb41d382ca 0x1afc611869e832f 0x131402088628893))) (q (q (w 0x5ec360853f112a 0x252224c44906aa 0xe4a04acc0903ee 0xd54020809510ba) (w 0x1ac02a409587a2 0x1d220fbc35514de 0x11660fb804106aa 0x1c4768373118d)) (q (w 0x41c1c0808b012a 0x2e54019445b83ee 0x5642a38c0114ea 0x55c27f8b0d018a) (w 0xc1c39d84b111d6 0x10402381cd08b6 0x116423a835508fe 0x254003810711da)))) (q (q (q (w 0xce1c0808b03ee 0x201c4048b3d0d41 0x7dc02380410066 0x15441c9403386aa) (w 0x5ec03587b5065e 0x12d43598355175a 0xfa452240958066 0x55e18c80d308da)) (q (w 0x1c1fe82651129 0x13b20acc03306aa 0xcba0fbc09500d6 0x11c42cb81f115de) (w 0x307c61486a111de 0x1c446138c41166a 0xe4c1cc885d0796 0x1aac44681cd0d06))) (q (q (w 0x7dc1aa809502b2 0x584272851482b3 0xacc15a8a5314aa 0x12c4b68043068a) (w 0x16f4231888d14de 0x564326810d0c3e 0xcc0e68355012a 0x1a944b7868a812b)) (q (w 0xe6428186af0d76 0x231c302843d0d06 0x193444a81070082 0x2541a384b302ae) (w 0x7341aa8007035e 0x75434f40958066 0x10402380951012 0x1a8404a841a82af))))) (q (q (q (q (w 0x2540a2415782ae 0xe3a031c15700c6 0x11043b540958f52 0xa3c231830703d6) (w 0xd54326810d0f6e 0x2520a2c0630066 0xa3c025847b12be 0x1c44a846708c6)) (q (w 0x256031803306aa 0xc341ca83330821 0x1e3a0abc45708f6 0x22040ab845d0096) (w 0xcc1aa80070006 0x254020814500c6 0x16dc224876482af 0x18c22e804b000e))) (q (q (w 0xd54019814502ae 0x12c3a4847a8097 0x18c1aa80950082 0x12cc2db89ea8097) (w 0x1ac53780471012 0xd5401980630096 0xc0238a0c8067 0xcc03583551102)) (q (w 0x12e035835514de 0x13141a385431009 0x1e2c505804703de 0xd54001806b0096) (w 0x21a437986b88097 0x29ba04ac6ab00c7 0x12e1aa806b0096 0x1a8425983471669)))) (q (q (q (w 0x7ac1aa871f0096 0x1520a2c35508c6 0x51400388950096 0x1a0c610414586aa) (w 0x1040838355035e 0x12c350841b028a 0x21dc5dd83f682af 0x1aba0acc6450ba6)) (q (w 0x11fc47186bb12de 0x1c6c0ac855f078a 0xd1c27f84ab0a06 0x1a8429582210d66) (w 0x1d2402380f90096 0x1a8c0ab83930732 0x1a2c02083550066 0x51408686a5020e))) (q (q (w 0x22019c04b00aa 0x1182025c033088e 0x1b44f941459812 0x12c42b2891a82af) (w 0x6be03286f882b3 0x640bc86710e55 0x226435d41d580da 0x540bc879283ef)) (q (w 0x59a0eac1d5000a 0xa8c12185d10332 0x1b43f7419982f2 0x7540d980150332) (w 0x7b44258270802b 0x66412382728333 0x9c40bc80031572 0x6660bc80150f1a)))))) (q (q (q (q (q (w 0x1aac33a81f70d71 0xbc42fd87570b7e 0x32406081ed03e2 0x12ec0bc80150332) (w 0x32640f81990182 0xd2c37c87a10fdd 0x30400e81cd0192 0x16e40bc80150332)) (q (w 0x2e2c02540158536 0x666257879a8193 0x17cc29a87570119 0x1ae421485330ae6) (w 0x58c0c281990d76 0x91c13a85bb039a 0x7b403486de8333 0x66435a41b38412))) (q (q (w 0xbec2e285c1100a 0x5c430d8167131e 0x1b7c03480d502fa 0x1a8c0d987710412) (w 0x1c340a18139039a 0x4e606a8497026a 0x149406a8c110e19 0x35624b81390d42)) (q (w 0x169c25586070dd5 0x17ac32086550ab6 0xadc11080ab0bde 0x2e0c17d87950012) (w 0x20141018a2f052e 0x170441288510dce 0x2ae35085bb0d76 0x24057809b0cb1)))) (q (q (q (w 0x7240da81670072 0x1704373805d05f6 0x15d43554039931e 0x2a2c29a8419083a) (w 0x2e0c0d4800900de 0xe414a82f702ce 0x1b9c35c86bb0156 0x209435885c10b76)) (q (w 0x149429086a1100a 0x50c36f85c50d6a 0x7343518497026a 0xf1c203403981fe) (w 0x17625584af17c6 0x1be24b80390b5d 0x22055c4af0f71 0x4e60d183b116ee))) (q (q (w 0x143c321849909c5 0xf1c26684ab17c6 0xd0405b80c30d56 0xe5c01082210d5a) (w 0x8c0be86a310c6 0x3542e58029063a 0x8bc35284d9092e 0x1bc35a85250d42)) (q (w 0x180c1ff89c48043 0x1745f186430c2a 0x1a8c07c87c50956 0x2024356804d0d56) (w 0xcc1ab83090632 0x243ae81b5009e 0x136411786a50042 0x1ad429286a11522))))) (q (q (q (q (w 0x1bc41d806f0272 0x83459880088043 0x1a8403785230d6a 0x1d9c01086a90a62) (w 0x148c35086b5041a 0x1bc01086a90a62 0x17623583828043 0x2a445b182dd0acd)) (q (w 0x16416f813280df 0x66614c8bd08273 0x2a44142813508ed 0x6a624b85af15c6) (w 0x6ce14288230041 0x1ab4081896d08c9 0x79c03486a900ba 0x1aec43c841d0042))) (q (q (w 0x5c42db84d70d56 0x66435c83030366 0x2a4401683b50162 0x4d414285af040e) (w 0x1a4406405d892e 0x17435884970b5e 0x21c1d8880c80bb 0xa1424b85af005a)) (q (w 0xf4a0ccc207026a 0xd7402e41b38606 0x1a40308ae30366 0x81c548802d076a) (w 0x125c09a82850b5e 0x79c0cc86b080bb 0xee40d4405d80ba 0x2db20ccc4970b5e)))) (q (q (q (w 0x3dc1938ab309e6 0x81c26e8555067e 0x200429686b081ef 0x1a435480f7114e) (w 0x225c1dc8307010e 0x1740cc80050152 0xa14548802d076a 0x125c09a82070b5e)) (q (w 0x3de0da8bc080bb 0x6a639c85230df9 0x184a0d9c57914bd 0x16ba0e4c8770f66) (w 0x9420eac1ff03fa 0x6620f3c0c30046 0x1b9c3504199841a 0x35606a867483ef))) (q (q (w 0x1a2a0fec3d709b1 0x3543dd41ff853e 0x4a412587f081ab 0x22101c2d5009e) (w 0xdac4c883d70232 0xed403f8089074a 0xb421c876300b6 0x81e33c8a9e8233)) (q (w 0xe941dc8119115e 0x484141843b0ec6 0x46c07a80b1024a 0x224c11d803b01da) (w 0xb414b877705b6 0x3540b1821302a6 0xc1a090c135039a 0x1fc043805b0f52))))))) (q (q (q (q (q (q (w 0x44c05880e501b2 0x3a428240d985f6 0x49602c80090266 0x263a109c6d1025d) (w 0x4840b3423b8242 0x4d411d82fb052a 0x25b4092424781aa 0x2401185db132a)) (q (w 0x3943d48088824b 0x41c097812912da 0x91c02c81250062 0x4d411d82fb01aa) (w 0x53c21c8afa848f 0x8ec12380bf0152 0x104a0a7c13501aa 0x30d44a380a301d6))) (q (q (w 0x2a40b38059109e 0x20a11dc007017e 0x1e1402d8b510fee 0xfac0c083071262) (w 0x44c2098415080a 0x3ac2218a888107 0x20e08980830ec6 0x48c0c087850111)) (q (w 0x3643fb82128227 0x3a407284130226 0xa5411d80830162 0xa5411d803b05f6) (w 0x4d406a85c705f6 0x4844c7814f0242 0x8c1eb89948077 0xb2430c81ab0012)))) (q (q (q (w 0x30c5fd80368107 0x49417280830012 0x59c02c82e50676 0xec60a82c9052a) (w 0xee090813501aa 0x80a041c0c311b1 0x2bc0418009020a 0xec09a89d1052a)) (q (w 0xdf40b340d981aa 0xec107812101b2 0x21fc196803681b3 0x4a424780a104b6) (w 0x1ec21d87631452 0x224c078807500ee 0xda03ac0af017e 0x96a03bc443118e))) (q (q (w 0x24c403b824110fe 0x4a4099843b0872 0x24018804f01e2 0xa54057808300ea) (w 0x35406c8167039a 0xec1078121026a 0x104a018c121131e 0x275201dc0b509d6)) (q (w 0x201429286a100d2 0x59c2e286b50fde 0x156a03ac0d502a6 0x1ae4428899d0c7a) (w 0x12ac27d86b280ef 0x170435a80770a3e 0x209203dc2210b8a 0x11c403d80838b8a))))) (q (q (q (q (w 0x72c0ec86bb0d4a 0x73435182d9058e 0x171c3578075056e 0xb9a03dc0310d16) (w 0xc403d82f50b76 0x2de4350407580ea 0x14943f786ad0956 0x1ae411081ff00ee)) (q (w 0xaf4238851f0d66 0x1a8c35786a5104a 0x1a2c2e286b5039a 0x171c2dd86bb0b82) (w 0x82458740318062 0x1ad409a82c505f6 0x1d414a80310b8a 0x30c015403181aa))) (q (q (w 0xe4357402b8872 0x2292018c5c70062 0xddc03f403987b6 0x176c4b64075810e) (w 0x1de018870d0dea 0x4dc18a80c313d1 0xc403b847908ea 0x2cc185881880ef)) (q (w 0x22403289f50d42 0x10ac2e180050102 0x4dc1a5889100b6 0x4d403b84a9086a) (w 0x1f442cc407b8062 0x22f40ae408780b6 0x1ec01287a70336 0x10d4218834b147a)))) (q (q (q (w 0x4d42e185bf0952 0x1eaa03bc0770062 0x16c040806500ce 0x8c37a81350ec6) (w 0x1dc38680678b5e 0xc54420407b8062 0x16c02c830702ce 0x3562828080816b)) (q (w 0x3bc07a80b1016a 0x30c011807b03ce 0x1dc38686f50b5e 0x35203bc031026a) (w 0x27f203dc1350046 0x1ec2d784a90bb6 0x35203dc031026a 0xd2c25489fd004e))) (q (q (w 0xc409a807b0e1a 0x2c2ab8036804f 0x12a424389fd0bba 0x1401881350e1a) (w 0x48c015407b80ee 0x2d2015c4a913fa 0x79c07a80ef0162 0x30c01585af0046)) (q (w 0xc409a802700f6 0x30c011803a804f 0x4d40138137087a 0x19a013c0050062) (w 0xae0188027086a 0x27d418580b30b31 0x20404480650d42 0x16c4a4842b000a)))))) (q (q (q (q (q (w 0x9c44885c30696 0xac09b81350e1a 0x145c1bf40678062 0x21c5e5878d06c6) (w 0x230c0e9821702ce 0x19c01287a7001a 0x252402d85c3147a 0x16e421584311122)) (q (w 0xac38681370696 0xc409a8077004e 0x27a42d740258006 0x3c00980310696) (w 0x2b942158414804f 0x3c01380230e1a 0x3e01280310026 0x1082009c9530ded))) (q (q (w 0x12cc265877b0a22 0x7400d86690db6 0xf341f7896b0026 0x1aa430085050796) (w 0xeec4fe842b0b72 0xedc57283b3075e 0x4d409b834b0b7e 0x7ba009c0250062)) (q (w 0x1bda00dc1ed11ea 0x3bc0588953022a 0x3c09a84350186 0xec00985c3004a) (w 0x4d400980c3086a 0x2012009c00f000a 0x6445ab88490a26 0xd2400f80750036)))) (q (q (q (w 0x176c2828415060e 0x3d407780b10772 0x3c012813503ce 0x1c3406185af0dea) (w 0x1afa011c0310026 0x6440c58adf0996 0x4e4099824f02ce 0x1bd409a80e90b3a)) (q (w 0x17243b183770886 0x942d7842f0772 0x4c38680230876 0x4c410340278062) (w 0x26440b383e311ae 0x46c2d682d305be 0x17241bb8785000a 0x3b405785af0772))) (q (q (w 0xae38686f5026a 0x16142b089bd0ed5 0x3b4057802b0b66 0x3c09a8409004e) (w 0xccc22180c30dea 0x17243b183750f02 0x942d7842f0772 0x4c38680230876)) (q (w 0xc7c37b400f8062 0x1e14061800f082e 0x1c34011842f0772 0x9401880130b5e) (w 0xf64081845e801f 0x4c57980088027 0x4e01886f5001e 0x14c435a81990d41))))) (q (q (q (q (w 0x1aa42d786af0a46 0x4c019847d0062 0xc437a800f0012 0x25b43b184048047) (w 0x120401180bf0152 0x16bc37a870d0026 0xfe435d40138062 0xc437a83d90206)) (q (w 0x8840b582628047 0x68405b80c50d46 0x2d8c0c886a101ea 0xadc0b3802f00fe) (w 0x1acc25a8763060e 0x51405780b1178e 0xd64022834f025e 0x13c08b8033020e))) (q (q (w 0x8c35d80090906 0x1bd4386800f026a 0x4c01886a50b5e 0x4bc05788a88047) (w 0x1042012c04f0b2a 0x1fc195802508aa 0x1d8c183802f0102 0x13c022834f17a6)) (q (w 0x16bc37a870d026a 0x225a013c5a10062 0xae240896d005e 0xac096824903ad) (w 0x2405483d90ff2 0x1c340078135004e 0x168401885af0dea 0x1bd400980230f92)))) (q (q (q (w 0x1fba009c00f0062 0x3c00485c30066 0x10d420640238026 0x9e1ec8031026e) (w 0xf64013847912f1 0xf52009c0130046 0x4d405f870b029a 0xf8a011c435001e)) (q (w 0xc141b983770f7e 0x2c42ca8008804f 0x9c183833d1042 0x16bc37a800f026a) (w 0xae018870d018a 0x1fdc02388090841 0x136401580a30012 0x4c2d085290d66))) (q (q (w 0xcac00783230d52 0x228a015c409119e 0x134201dc3e3060a 0x1362033c70b0146) (w 0x1aec03388110076 0x1bd409a84090056 0xc8c35480130b5e 0x233c386832b001e)) (q (w 0x14a4354402b8062 0x1e4c114823e8077 0x136436d84c504e6 0xddc1ba803b0d66) (w 0xac209888b0ec6 0x1bd43868135018a 0xc8c01888cf0026 0x1b52015c32b001e)))))))) (q (q (q (q (q (q (w 0x16bc386842f0772 0x19e018803b8d52 0x197c32a86eb1339 0xf1411085730aba) (w 0x1d615d841309b2 0x2fc03bc0210d5d 0x4c352870d00ea 0x1d601886bb0d46)) (q (w 0x1ee1ba85bd0779 0x9402180d70b0d 0xef41b9857d0b2a 0x4d436d86050b7a) (w 0x16bc37a804f0e1a 0x2fc20780090156 0x19c03a86b900f6 0x3c19180130056))) (q (q (w 0x233c018870d0656 0x9c05183e2804b 0x13642de83bd060a 0x1d435c80250826) (w 0xc8c37a870d026a 0xac033832b001e 0x204446780310026 0x16dc36a40258d52)) (q (w 0xea012c0250d52 0x1aca013c031119e 0x14b429486b100ee 0xae01888cf0d52) (w 0x9c01580bf0829 0xc4467870d004a 0x1daa012c0310d4e 0xe941d8876301a6)))) (q (q (q (w 0x94018870d0b5e 0x1a8413586b2804f 0x25ac35a85250a3e 0x2c42dc83a713fa) (w 0xe841d68135022a 0x10f400780230012 0x9401883af0696 0x33c3ea4023804e)) (q (w 0x9e25489fd004b 0xd2c2d7843d086a 0x17a015c031026a 0x8c09a84a9004a) (w 0x10e10d86a08077 0x243a98823060d 0x1d603486a080cf 0x1a843598b6900cd))) (q (q (w 0xac007852f0a4e 0x1aba033c6b10046 0x225c0044077806a 0x19c180802f12ae) (w 0xc409a803b0dea 0xee011802b001e 0x1a43a982310109 0xc1c02d81351592)) (q (w 0x8c0158439085e 0xc401d84350dea 0x58c0b082e08077 0x14c427806905ae) (w 0xc04245805b0cf6 0x14c448802680a7 0x1c3409b85b90b86 0xc409a802b0076))))) (q (q (q (q (w 0x1a82013c0230026 0x9c407402b95c6 0xc1c0518bce804f 0x2fc05488230826) (w 0x72c2948b148077 0x28c094824f02ce 0x1c2c20980f1005a 0x1aa405480bf026a)) (q (w 0x1cc10686b480cf 0x3ac04480810a46 0x1aca03dc6a9026a 0x156c29484ab09f2) (w 0x133c2c686490cbe 0x1ad410684190aaa 0x297c35182210a46 0x1aec2b981eb0d52))) (q (q (w 0x1ec042c4210d72 0x1aa401b80670876 0x16c1bc836d03d6 0x3c49883070d4a) (w 0x208c05f80070046 0x10e42024067804e 0x1aa4112881080f7 0x1b5428586b2810f)) (q (w 0x2ce35480ab8a52 0x155435d84cf1411 0x1b543ab820d0b6e 0x1f8c35188770bde) (w 0x21c05985310d42 0xadc35286b90d52 0x10ec07c80a11376 0xec09581330832)))) (q (q (q (w 0x1ec183806700b6 0x208c05f8023026a 0x1c2a01dc0a9004e 0x19e0a689e90ac6) (w 0x4d401d85af086a 0xee05f800f0062 0x10d439e805f0951 0x4d401d86f504fe)) (q (w 0x9c01180130062 0xdc39e805e8077 0x8c00981350952 0x204a03dc02701a6) (w 0x34c01d86af0042 0x21e018807b004e 0x1a82059cb630d41 0x1fdc44e40b5841a))) (q (q (w 0x1bd409a88550266 0x3ac04240c38b5e 0xc1c1bc85af01c2 0x267c0f586a9085e) (w 0x10ec37a84391262 0x1082067c031086a 0xdc067808100c2 0x30c4cf81eb0d52)) (q (w 0x10e40138023026a 0x2402780130d4a 0x16bc37a800f0076 0x30e0188087086a) (w 0x243f380610f55 0x10d42d7800f0076 0xdfa030c031010e 0x16bc37a804f022e)))))) (q (q (q (q (w 0x33c4cf8084819f 0x3ac4c280370156 0x1aa401680e101ce 0x30c03084d30102) (w 0x1a940048307009e 0x10e421d86f50b5e 0xec0438435085e 0x8c0078031026a)) (q (w 0x14c3f74027804e 0x16e403d88910b86 0x9c38681370696 0xc409a80130046) (w 0x1fcc0228bda8027 0xf944b68009005e 0x30240a2871f1162 0x1c3400781350212))) (q (q (w 0x4c01885af0dea 0x9e1df80368047 0x1c7408080a90865 0x1c34009800f0012) (w 0x16ba01dc0310dea 0x9e018803b004e 0xb3c1ab81a31481 0x34431d8129006e)) (q (w 0x4d40db80270162 0x13c00981050e1a 0xc42d786f50076 0x1343f38036804f) (w 0x13c0828007001e 0x16bc00986f50076 0xb2c094404d8062 0x8542284053815e)))) (q (q (q (w 0x59c016883300c3 0x14c01386b30356 0xec08285af009e 0x4c018870d0dea) (w 0x2c44a2407b826a 0x1fc1ad81910f0a 0xfa03fc02d0102 0x15c01b80b11106)) (q (w 0x1fc0b382cf0252 0x14c03d804d008a 0xec082804f004e 0x1c3400981350046) (w 0x8e01885af0dea 0x2408281ab0565 0x4d402c82cf0676 0x1bd43868013001e))) (q (q (w 0x462013c0310b5e 0x16bc09a80c50312 0x8c018870d0dea 0xfe10a83b48077) (w 0x1acc1df83df0d51 0x8f401f86b50a3e 0x4d421787630076 0xb408280070046)) (w 0x16bc386802702ce 0xee01886f50026 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,19109802627395240610011181250073182240),(5,972895730972352647),(7,14429511713),(9,14429929505),(10,1058469619772547207),(11,842273745229897842),(13,833264898855452814),(16,8671010151720326799393),(17,123159731650593),(18,1013428677844263113),(19,123159732133921),(20,1008920128266493985),(21,80274080784430),(24,14429986849),(25,14698537099),(26,1035928528602734689),(27,1687666),(28,1098996516981465202),(29,8265118744350599241761),(33,1085481321059459118),(36,56826191963904516446953612),(37,1058466873409659014),(40,1062978719843836079),(41,56523960509000859153277068),(42,1425522),(46,72846451466283398330064929),(47,15101305032),(48,97318121644139),(49,614085966415816465603772252192),(51,37388918914287727404696021911299293318),(55,42041298014327739239642237186431787041),(58,113809185431598),(59,1035951071879544953),(60,63173310847859545213141137),(62,136903090692231),(65,1581170),(69,102816619053134),(70,126946066059707925521997880),(71,846853145309220565352855535686),(72,1843303),(74,614085967227518290321625022496),(83,343040518906877851178566094303334310789267),(86,64987621918987124745617555),(89,98967925956654),(90,132503030603822),(92,11806997176647462387744),(100,1058466873409667279),(101,1121499123834781831),(105,127008090284239),(109,1121523315238363340),(110,1121499123901980838),(111,1085494517682266247),(113,96768164454446),(121,8634008573885799587975),(123,1062978719373975691),(125,1022612221130992629449635618845),(126,1824007880823758854),(127,85771571437601),(135,8117553791813754781834),(138,123709286916303),(142,963884132261617799),(155,105563586494497),(157,1884385),(158,1884207),(159,4612122915974116999197),(160,126457663193152),(161,123155504037921),(163,8338910223695779127410),(165,9150580471538992431218),(170,8302025743848468324497),(171,968387731083411591),(172,70730536237639808068935794),(175,33853944816841031007174696),(182,8670811988390866919538),(185,842273747042017394),(186,8080525187430506422427),(187,981901830581215370),(191,8892389116448727556303),(193,9334894774494520754291),(199,9187559541825710022831),(203,8670811987840976789619),(206,8855495628299160641650),(209,1085496716705276043),(211,932341891634405515),(212,138554572914812),(215,1085463728604979335),(217,1040432131384664214),(221,968387731620216967),(222,1053944579802603566),(223,5030616993865876554747850454548614),(224,309521584070576445756839034909),(225,1414190210337841178),(226,15705358542),(227,34758831188952601950732314),(228,299616248522722925113529073690),(230,1581239),(231,72846451511323793389117610),(234,1008903635055517729),(237,896319142465953906),(238,1121524412870746278),(240,1085496714557874315),(245,1040453024387555530),(249,71032730817071915745009831),(250,83572547919905),(251,9150666051477992169518),(252,842274846687944858),(253,131954281414705),(254,8671010166018608849031),(258,97318121644078),(261,132504104607790),(264,8892389092256384262289),(268,8597025012095827361942),(273,8892371076209278574706),(274,1058472916428152946),(275,932345739991900206),(277,100617462112370),(279,102816082436129),(282,8080516178031825469574),(283,100617327632498),(284,102816350888050),(286,819754100241612915),(289,1085468127255675049),(294,1013423729169260689),(296,7969808679346279465096),(297,8523364149785433104498),(299,2072623),(300,132503030833198),(303,11437499272096421175334),(307,70729023460508926341406892),(309,1062978718568669323),(311,1058466322848080019),(315,1842038771873669164),(317,12987052816778924843040),(318,56523739202121217682391154),(319,105563586183201),(320,1117019163707097185),(325,76171182131347190535807111),(326,11806713413031996907552),(334,8486434621845811880075),(338,1058448727910498350),(340,71032730812568866141732910),(351,8523287577596651708530),(352,8043627195683057139855),(369,1085494515534741673),(377,1974396),(378,12953559227),(380,136902083837985),(383,186372858675272),(392,623992811276126011666770133146),(393,1117015867252736089),(395,7932924208295196278922),(397,8670956121173276352647),(400,64685132308770368613965938),(402,12654984380961251581974),(406,995414828620832910),(407,96768768655499),(410,96767157788718),(411,8670956121173276180594),(412,1040455773166624969),(417,69291121041790809157195973726378098714),(421,105563317993505),(424,37389000036512102301834581669250736267),(431,8634062630277010899082),(432,1080969475833340048),(434,1974368),(439,1067473522573025395),(440,1058449279075876910),(445,623994323614131771605886566432),(446,102816485187731),(450,284755831075917288663650066470),(451,2535600816705977789725482202652727),(452,8523413677836462268531),(454,1085494518957334663),(456,72846414752957380297089193),(461,9150666051479267565703),(463,106390084321065885076029457),(465,6863017558367844589683),(468,1085494517682487497),(476,132505379938449),(480,12987016787981905813536),(481,1040432131183132718),(484,931039717331005828323848421448),(488,120410819158130),(493,118211661160562),(494,120410684416114),(496,963886882650996851),(502,117655865139289),(504,9150666051479267647654),(505,1135043461982658749),(506,309514329630138468605683499040),(509,1098981675721973874),(512,986391134678147211),(513,794811307032386466852062593050),(514,65289410557456870878118033),(517,557139817803616813334603636872),(518,972895731106128019),(525,1966127),(527,9298240006267967332527),(529,34760011924706101771321366),(534,100617461899411),(539,1080977172817371250),(542,105563586428961),(543,16108044367),(546,37783101264017565484982304),(547,1058466873409659027),(550,240188176272891670371462545434),(553,1058448728514576526),(570,123709890977992),(578,8486470661086043594866),(582,6899902034917157068915),(585,8523220017003292156018),(586,134150553231474),(589,71032915140390865211629706),(599,129208120270962),(601,15436898419),(602,15705333875),(604,842266599142613106),(606,8302003220902327795859),(607,13023964301730452537376),(609,5111763977948954719381432126767249),(616,626446022704158281875865084041),(620,15772475506),(621,8892371075658583056529),(623,1974392),(625,1932094823784398922),(631,1843247),(632,916151799441142539984130727986),(634,96768432914478),(638,1135012671697158205),(644,127005875298350),(666,37783396492999085485949016),(667,1022601344229814078840305811543),(669,36574175444400737622622240),(672,1058448728514551943),(673,1085481321395085451),(674,9298167934925336166493),(677,1085468127255666827),(693,63475689912756135013843058),(694,1099002567986659442),(695,1017931725836279922),(699,1139547610090455154),(701,1103511113872875695),(704,134704470073458),(716,8301958157414907936913),(717,8634058125027579355278),(722,1445724207648178236),(725,8523238035801190350995),(727,123158188392481),(728,824254950284402785),(742,113809051148334),(743,6936818041062914310258),(744,72844680538322124993282214),(745,3547451),(746,37782916774058281973399612),(747,11437733493362508881970),(748,33853944816845430664527916),(751,309521584070576447957808676896),(752,8670956116771471442054),(753,3383607),(756,1072109273214080734491128037431),(757,3383611),(758,3416379),(760,2842939),(762,64685206127272410331078795),(767,3547457),(772,990912328974688403),(773,4612122915974116933661),(774,1013431426891784399),(775,3383639),(776,8670983143871089336518),(777,11806461178467179749408),(779,8486488679886492393677),(782,13873000950870357991480),(789,3514721),(790,1445719259778662482),(792,1058448728581857422),(795,4464548965583463874585),(796,1917158),(799,136349643120727),(800,3449203),(803,129205167022126),(805,15975443353523980795952),(807,284755830743754298146871984154),(809,71031291772857637833588850),(811,3416445),(812,455612715245090992391564951686),(815,3383667),(816,117659959230487),(817,7140032177226189398194071995605024),(819,1058448728715903022),(821,8523238035801391882410),(822,1121523314097250473),(825,96768433111086),(827,309521584070553915114050027549),(830,1017933926738837618),(831,9150621011629736509529),(835,8080642274973436698738),(838,932341891634372743),(839,136355885252797),(842,1135030266030686301),(843,15348200029416728420384),(844,2039855),(845,15200680130468276559932),(846,36574286124867380379582496),(847,16108044518),(859,6936818041062712983666),(862,2535600816706162261670369016897568),(865,869297544567799922),(866,9150512907648506642489),(873,138551351279677),(875,1950164195794616352),(876,131953878229050),(878,6863017558368448749683),(880,1121530463204606041),(882,1040432681274490926),(883,9150666051477992497287),(884,131955221332032),(885,138553499271261),(886,105565331071033),(888,299610809352780439751368302624),(890,123158188490785),(891,16108011726),(892,1085463728604979342),(893,136354878570616),(897,128658297241686),(898,1040455772025577518),(899,1058466322848104590),(902,123158188458017),(903,1085496714558021798),(905,9150593986729276547159),(907,1062978720179241074),(910,842271545871089778),(912,129206173802669),(914,1044962120432017454),(915,111834788881267204559659058),(918,6936818041063652671602),(919,1017928977057505394),(921,12986944725439192760337),(922,842273746773524594),(927,100616656707630),(929,15436726385),(931,1040455773166362759),(934,986399381619105906),(935,103366643605651),(936,1040450275608043655),(937,1058459725644292241),(938,136349643186265),(939,3449209),(940,1139531116342124698),(941,1445722008624889912),(943,4219253764885110406635521900691482),(945,119311441690777),(946,7785363769252576936051),(947,1040428282691068039),(948,579425459257975626493840007265),(949,1966310),(950,2072806),(953,1040455770481967273),(954,131951059804241),(956,990912325082046578),(958,990912328974811250),(963,828762947018973298),(969,6863013045421294633075),(972,37783211994004011390222378),(974,1044962120431624238),(977,842274297670320242),(978,1135043461982617785),(982,1098993770350174322),(983,96720965439677298989531168),(985,2629947),(986,1044962122311065775),(989,1581152),(990,8523409193480435769459),(992,2892097),(995,309521584070549411513952895005),(997,102814874558598),(998,3383643),(999,71032472544640484764606578),(1001,1058472370967634059),(1004,932341341542989970),(1005,936862533691826311),(1006,36574286084320138514333728),(1009,1040432131183337622),(1013,1040445877025063113),(1014,1687665),(1015,1966286),(1018,842269349062525062),(1021,12765664863547799822362),(1026,1966314),(1028,1040432130981970062),(1029,990912327095312498),(1031,1884366),(1033,1917134),(1034,8486344547104082747565),(1035,8597218666330316988586),(1038,932347939015483531),(1039,1499200),(1041,118211795427475),(1044,1135039063399211180),(1047,842273747041992818),(1048,6936818044912748806259),(1049,6494024117452704669832),(1050,3039553),(1051,37783211921949166198521888),(1053,113809252556943),(1059,102816753819802),(1060,98967926169768),(1062,113259563843727),(1064,138555109056627),(1067,8633913992245169733770),(1068,37781330205425513064038426),(1069,93469629595694),(1070,132505379938511),(1071,8523382168583667310797),(1072,129207784136843),(1075,9335137998015013806255),(1076,136352328237113),(1077,986406529451647123),(1078,990912328639144083),(1079,968387732693991562),(1080,8670956116774760177821),(1081,96218677321870),(1082,571992983282041853086264336499),(1085,1085481323139809415),(1086,846779546565034098),(1091,1032495794575179479080858001434),(1092,96718677800160054364004384),(1095,6899902032168378056819),(1096,123709622509772),(1097,64986551913254707258335368),(1098,8080637785666051260531),(1099,64987289796530653948436616),(1101,950359589014364275),(1109,1058466322915647686),(1112,120410617782426),(1113,134154512384051),(1114,37782916774043986778521632),(1115,581901641567992283501677453446),(1122,1040449725517127830),(1123,114363102093451),(1125,136349642924089),(1129,1085494518957400233),(1130,8670987639222433071242),(1133,15200680102428179562528),(1144,8080516178031825715357),(1148,1040455772629491847),(1151,981870491076845706),(1152,36574286156395326617550880),(1154,7600851288121161212048),(1161,117657945956491),(1167,9298240006267967611082),(1170,13651113095330674655303),(1172,972895731106144394),(1176,139103053611165),(1177,1666456664415027250),(1182,986374640459923590),(1183,222108463186019),(1187,4482848325663525781442146834940040),(1192,127008761258150),(1197,118207768879242),(1198,63475173277808086433841299),(1200,8043694750228364476572),(1204,139100906021032),(1206,121510733349021),(1208,1040445326933483655),(1211,11806479192865622130720),(1213,1058466323519627465),(1215,842273746773524627),(1217,65288746528717261354746001),(1220,842273747646120104),(1222,130306826453197),(1227,8634058125027579117706),(1231,121510599155912),(1238,12987052816778589241376),(1239,102816485367922),(1242,1044962121035997319),(1244,132503030800430),(1245,1040449725315375251),(1249,12618090910408166268950),(1250,12618090910408166268998),(1251,309521584070535900715876286496),(1252,96722736381154319414001696),(1255,106115557187752),(1258,1058442131310518414),(1259,96722736381093845670412320),(1263,1058466323049865370),(1264,62870636662092568835793031),(1276,103916399558813),(1278,123709890822301),(1279,102816485294234),(1280,106115422871725),(1282,1058449279075868826),(1283,1040445325121503367),(1286,8486322025257252274310),(1288,896312544523829383),(1289,124807925784691),(1296,71032730812578761746538634),(1299,62871485144761566481203340),(1302,134154512908402),(1304,103366643761299),(1306,10403111055),(1307,8633913987295756763182),(1315,37783211921949165929889821),(1316,96768164479022),(1318,113809252540462),(1322,9298023808193931911324),(1326,6899906535768945041562),(1327,1040432681274695830),(1333,846779546565165170),(1334,1040455773166624934),(1337,111829918476942290041921591),(1339,1044962121573064870),(1349,138553095626845),(1351,85768417058849),(1354,846779546095444138),(1361,824256600088977543),(1363,36574286124867380446691360),(1368,102816753819818),(1369,101716571013289),(1374,842269349196808334),(1383,1058470170803527855),(1385,842274846889312426),(1394,123709286916241),(1397,132503232192687),(1400,1085496717980590253),(1403,1053944579802652841),(1409,129204227498030),(1410,1085496716705767622),(1412,131955825459350),(1415,1425521),(1422,1040432681274720431),(1425,1040428282355720238),(1426,1040437628540108969),(1427,8080516174183870578843),(1431,1139513522210095258),(1433,846779546028318867),(1436,1040432681274704047),(1437,119857236893723),(1438,1916975),(1444,1135036313881682090),(1454,118761685672083),(1455,138553901826172),(1457,98967926202513),(1462,1085494518957334697),(1463,842273747645841542),(1464,9150666051479267631279),(1467,1040445877024596103),(1471,6752319075129433923726),(1476,932345739992227975),(1477,1058466322915647623),(1483,72845455256526777952116878),(1484,100615582834826),(1485,103916131229862),(1488,65289705903524282327285908),(1489,842269349196734606),(1491,932341891634348167),(1492,792727003308638254),(1495,932341341543014539),(1502,833266547921584281),(1503,16107814959),(1508,119857237680263),(1515,76472675473257231524511897),(1518,74962256293718160435437736),(1519,102816619585650),(1520,74962256293718160435380270),(1521,111829881506892948957519927),(1536,623994324019910590635405590667),(1539,1687599),(1540,120410953375858),(1545,1040455771018895529),(1550,1040432681274703918),(1551,138554170458236),(1552,123155772473377),(1553,8671005660219421614219),(1554,12987070831177367224352),(1556,128658296766492),(1557,128658297274458),(1568,128658297061440)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2535520 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x414003888f0045 0x1e00980310dea 0x59c00380c51305 0xc438685af004e) (w 0x414029803b026a 0x4d4009870d0dea 0x18435940078062 0xb400381b71066)) (q (w 0x4d4082805302ce 0x16bc37a870d0026 0x251a003c0270062 0x59c01688930322) (w 0x2fc05480530256 0x4d400380090202 0x1bd43868013001e 0x1e01380310b5e))) (q (q (w 0xc1c0b3822d0159 0x2fc0548405005a 0x243b188970202 0x9c003804f00b6) (w 0x4d438686f50b5e 0x1e009800f0062 0x3bc053802f13f9 0x28c05280990952)) (q (w 0x2fc411841315ca 0x16e40098031026a 0x1c0078009086a 0x2405f80668047) (w 0x4d421a8023087a 0x8e003800f0062 0x12a425e87bd0e85 0xf3c04c8ae50b32)))) (q (q (q (w 0x170c35a841307b6 0x102c0f18072804f 0x49c0128331144e 0xad400784a913fa) (w 0xac4013809f0822 0x4d4009810116ba 0x8c09b834b000e 0xebc3f740278062)) (q (w 0xc41a585c3004e 0x2c22013c0070046 0x166404c80930b86 0x4c08080271122) (w 0x1c09b800f0012 0x3e01880230696 0xf40b38baf161d 0x4b409582cf0596))) (q (q (w 0x4541a586b50162 0x4d44fe84a9075e 0x10f402f81548047 0xc40128023026e) (w 0x8e003800f0026 0x224409b83510695 0x8c21a842b0946 0x3c0038031026a)) (q (w 0x231c1d7843c8047 0x4c0188023020a 0x1c2e1800f000e 0x1e00385c30fde) (w 0x1b8c38a860b0e11 0x2804350400f8d26 0x8e0d286a08027 0x1a82012cabd0d41))))) (q (q (q (q (w 0xaec4e340278cda 0xbe19289c2805b 0x1a82018c4bf1849 0x1ebc350403b8736) (w 0xfe22986a0807b 0x13613e82cf0e59 0x2712029c9c90d49 0xf1c2b98001124a)) (q (w 0x189432f860f08d6 0x6743504001984a 0x16e17f808e80af 0x2f7202fcacf0d41) (w 0x10b40b340618712 0x107400040678012 0x21a429d86b480e7 0x1cc203dc6a70d72))) (q (q (w 0x1b2203fc7290a4e 0x80440a40818a4e 0x14e4448052810b 0x1b1a043c01b14bd) (w 0x56c32c408f8a5a 0x6fc11b87e28127 0x6cc043409f8012 0xae40e4408782f6)) (q (w 0x2ae4268792814f 0x136c59c88751779 0x27a056c20d02f6 0xcbc3b381e909b2) (w 0x27e106817b0446 0x2be32285ff05dd 0x2022058c75f0729 0x3cc004806b0b36)))) (q (q (q (w 0x130a061c31904a6 0xec4034820d172e 0x12d427b8808819f 0x346126806100d2) (w 0x107406ac0d30d55 0x36629d80d78832 0x38606983190c21 0x2dc2072c0870d41)) (q (w 0x122073c6a1095e 0x11c02789131736 0x215c404808716c6 0x1f8a023c17b03da) (w 0x1a40234049817a 0x5ec0558086808f 0x18603086a0809f 0x1d943c980a113bd))) (q (q (w 0x2402043c17b0fc6 0x12c1cc89b5099e 0x13f42ef40ab8192 0x15cc055846912da) (w 0x21c37385e08157 0x18343f540bd8066 0x25b406440e988ea 0x3ae1a983b10752)) (q (w 0x3be18783ab071d 0x3c60bd83a30011 0xf7411b80490ad5 0x3cc111800915ee) (w 0x27c35040498066 0x15c44598260813f 0x10644628591016e 0xbb207ac0d31812)))))) (q (q (q (q (q (w 0x6ec01a41078eb6 0x20604086c68227 0x1a8208ac0f90e0d 0x11e402541178ed2) (w 0x4862d282ec8233 0x6a091c5b104e1 0x9ca091c1230b62 0x48e2d881230456)) (q (w 0x1a82092c1570d41 0xe6406440f381e6 0x32613d89ad08d2 0x2572032c0650d41) (w 0x2fe1ed80bf16ba 0x1b42a987db0245 0xe2091c0351712 0x1b1201cc8370ae2))) (q (q (w 0x44a047c279011e 0xe2036c03500da 0x1df4004827908d2 0xcc19b831b0d46) (w 0x31c242403986a6 0x44e4ea8b7e818f 0x1b3a095c2910db9 0x2645d0412f8db2)) (q (w 0x3bc4ef88ab0286 0x25b4081830f12f6 0x2661378353026a 0x3be1cb8a111419) (w 0x1a41ee84b311a9 0xd4c4ef87071076 0x3f449f40698066 0x1ad41cf86ba8207)))) (q (q (q (w 0x14d2098c6ad0cca 0x12c23481eb07da 0x149435886a10dce 0x201435a83530a42) (w 0x17042e280830d72 0x4ce2dd86af0d76 0x106420e80d50d61 0x1aec37585350a42)) (q (w 0x16ec04186b90d6a 0x4cc35785c10b8a 0x1032041c5c50fde 0x24cc43040d587b2) (w 0xd6422e8463078a 0x19fa06ac0d50012 0x352099c41901a6 0x4cc18940d58ea2))) (q (q (w 0xd4c019810e8267 0x4de10486a0821f 0x43e1a980e9021d 0x1a8209cc1b50d41) (w 0x5f4350414582f2 0x53e0b786a0829b 0x1a820a9c1df0371 0x79435041558362)) (q (w 0x1ae03586a082af 0x1a820adc1e30d41 0x2074350415d82e2 0x5ae2fa86a082c3) (w 0x1a820b7c8730d41 0x123435041718ea6 0x5ee54a86a082f3 0x1a820becaeb0d41))))) (q (q (q (q (w 0x288435041819566 0x62e57886a08313 0x1a820c8caa30d41 0x202435041998a86) (w 0x6763da86a08337 0x1a820d0c7cf0d41 0x2b4c35041a59666 0x6c65b686a08357)) (q (w 0x1a820dacb270d41 0x90c35041b79746 0x6fe34386a08373 0x1a820e4c1e10d41) (w 0x152c35041d39846 0x7862e786a083af 0x1a820f1c7470d41 0xc5c35041e58ece))) (q (q (w 0x7a640b86a083cf 0x1a820f5ca050d41 0x14435041ed93c2 0x7be43386a080a3) (w 0x1a820ffc2e30d41 0x10043504201940e 0x5d60ba86a08407 0x1a82103c6310d41)) (q (w 0x2c74350420984ce 0x83e2e886a0841b 0x1a82109c68d0d41 0x22dc3504215845e) (w 0x86e3ec86a0842f 0x1a82114c7730d41 0x15ec350416d82da 0x8c613586a0845f)))) (q (q (q (w 0x1a8211dc6f90d41 0xa74350423f8ca6 0x90e24986a08483 0x1a82123c41f0d41) (w 0xe3435042498622 0x94e5d386a0849b 0x1a8212dc5410d41 0x19ac35042618b56)) (q (w 0x9962f486a084c7 0x1a82111c2230d41 0x16c435042678e1e 0x9c63fa86a084d7) (w 0x1a82139c8f90d41 0x126c3504085810a 0xa0e26186a084fb 0x1a820d3c1a70d41))) (q (q (w 0x77c02a42858d6e 0x37e06f86a080ab 0x1a820c7c18f0d41 0x7cc35041cf839e) (w 0x13602686a083bf 0x1a820f9c3910d41 0x14c350428f886e 0x6e00d86a080a7)) (q (w 0x1a8214acb250d41 0x75435040f781ee 0x6be0d786a083ab 0x1a820d9c1b30d41) (w 0x1743504015802a 0x1be03786a080bb 0x1a82027c04f0d41 0x4ac35041138226))))))) (q (q (q (q (q (q (w 0xa5e48286a08257 0x1a82043c0870d41 0x25c435040f181e2 0x3be07786a08533) (w 0x1a82056c0ad0d41 0x30c35040d181a2 0x2f605e86a08187 0x1a82024c0490d41)) (q (w 0x48c350406d80da 0x33e06786a08247 0x1a82023c0470d41 0x1c35540398072) (w 0xa764288a728537 0xa7e2558be3095d 0x19ca041c5c70105 0x140c3cc42a38416))) (q (q (w 0xd4c28084f9033e 0x20dc1c3829a8573 0x1aec15d86ad0dd6 0xaf415c880e857b) (w 0xaec11084b310a2 0x1db435386a50d76 0x20c35c825d10d2 0xe406486aa8573)) (q (w 0x25dc2fe852f0c56 0x1a9415d88690d72 0x24f201cc0830d4e 0x16bc1d880691716) (w 0x1abc0198039151e 0xe604186a70d62 0x70c00480f9017d 0xda42ec868b0462)))) (q (q (q (w 0x16a407d800b0a06 0x15c435585eb0cae 0xe6420c8425084e 0x20dc03185f70bf2) (w 0x25dc1fa8031027a 0x19d4356886909d2 0x1abc15d86b90c6e 0x7b40c2400b8d4e)) (q (w 0x17403a80b50476 0x4d42d783b10a5e 0x1bac31b86750016 0x1ac435c86af0072) (w 0x1a9c35286bb0576 0xae440780830d6a 0x974358876d0a42 0xf9c307805a8017))) (q (q (w 0x184c37887dd0bee 0x244005403984f2 0x20c353400b8d62 0x1762e6800880b7) (w 0xd4c145891f0095 0xd0428185d480d3 0x1daa048c50109f6 0x1ea005c00b0b7a)) (q (w 0x2fe35c86af083a 0x1ec35740fb8d56 0x3ea03dc0d30832 0x97403d808304ba) (w 0x1ee3f780830016 0x1ec00580e10fdd 0xd4c14c8118830b 0xa7441a88888233))))) (q (q (q (q (w 0x46435685b90d76 0x1a2a0e1c6b90d56 0x70c0878b3b014e 0x1ae435286a70fde) (w 0x61403d80830016 0x7dc074804a80f7 0x26422340a786a6 0xa843d982ea8133)) (q (w 0x216c524819f03e2 0xe1408181c681d3 0x3a611080e902d2 0x134403c832d04a1) (w 0x1ba03cc0a917ae 0x3e405883ab1262 0xa6c09a80b300f2 0xa9a037c0a900ea))) (q (q (w 0x12b42f6863301fa 0x67c12f83850bca 0x1bc52484f502d2 0x2dc05d80e9056e) (w 0xa6c1e380750442 0x1ae442882bc80df 0x1ab4017806f00f3 0x10743f780210132)) (q (w 0x16bc38686f50d5e 0x1ec14d84b709d2 0x1a9412e86b90dda 0x86041800b0d4e) (w 0xaec1c386410119 0x16e435c86bb053a 0xa6c08c802f8d5a 0x1a9c12e86b90dda)))) (q (q (q (w 0x43c017406f8fde 0x1a9c01087ef00de 0x97435c86ed0d4a 0x1ec14d80830016) (w 0xbe01682f28043 0x97435c86ed01ae 0x20c00586a70d4a 0x197c23480d480df)) (q (w 0x17dc41b84190eaa 0x1e444482bb005a 0x1bb42db86bb10a2 0x884353825d0d72) (w 0x1074017402d8d5e 0x1ec01686aa80f7 0x1a9c12e86b90dda 0x994328402d8d5e))) (q (q (w 0x1aec42882bb0b22 0x16bc20e80b50b6e 0x1bb4357802d0536 0x170c353825d0d72) (w 0x84041800b0d4a 0xb61a988948043 0x1aa203dc41b0041 0x14c403d86af00de)) (q (w 0x170c03d406f8042 0x16dc03d406f80de 0x1e407586a8811b 0x14c413c85af0dea) (w 0x1ec352808d0d4e 0x20c005806f0042 0x14dc32440218d72 0x170c010406f8b22)))))) (q (q (q (q (q (w 0x8600584d900f6 0xaec15040798b6a 0x16f403487ee80f7 0x13fa034c0790042) (w 0x236019835302a6 0xa8422285eb11b5 0x1aec35786a70576 0x26437a40b18442)) (q (w 0x1ad423486a50162 0xa640cf80090096 0x1e4041835309fe 0x2c63f7800b01ee) (w 0x236058808d177d 0x842de80790a3a 0x88415d864e8163 0x3e40d4812f0dd2))) (q (q (w 0xde442f83c508c6 0x2341b78829131a 0x12ac03c800b0106 0x16f4058834d00d2) (w 0x111405740698042 0x1ab4235829f0d6a 0x1aec35782bb0d56 0x17c4150408d8d4e)) (q (w 0x1a9c37582bb0896 0x138a057c3c70442 0x13ec14f86430dd6 0x1aec1e380af033e) (w 0x20c1a086a50d5a 0x1aac005806900f2 0x1a9c2e9807a815f 0x1aec356829f0c8a)))) (q (q (q (w 0x13fc0cf86a50442 0x36c35580af09f2 0x1a400580210106 0x1ee3f780790a3a) (w 0x5c4057c08306f5 0x1e4034807b0163 0x1ec04181710b5e 0x82034c41b0fde)) (q (w 0x1112034c0690b7a 0x1abc35d88b50576 0x1ad4234805b0d4a 0x13fc14c85030096) (w 0x2c0c03c800b06a6 0x2c406d407b80d2 0x1ec03c80210016 0x2de03a80ae8163))) (q (q (w 0x1ab437583c70121 0x1a458186bb0576 0x1a9402d808d0d56 0x2c03c807b0162) (w 0x842de841b0106 0x1e601085bd0fde 0x16bc0ea807509e9 0x1e403480831606)) (q (w 0x16f43f780210d32 0x136401085bf0042 0xaec05c400b8016 0x2c40240218d76) (w 0xfbc05483e080d3 0x1e62418759025a 0x1a203dc5b700d1 0x1ec35d408d8b86))))) (q (q (q (q (w 0x2a600586388123 0x5a435c861d0991 0x17ec2f1875704be 0x12d405489770bee) (w 0x20c12e88690016 0x1a9402d807b0d76 0x1bd406788128163 0x2e659e81350b5e)) (q (w 0x1a4005825d0162 0xe52058c08300f6 0xe43bc8309149a 0xe641b3832908d2) (w 0x3d4250849d0d56 0x18ac356868b0b26 0xc409f85e30eae 0x35c2fb85fb0bfa))) (q (q (w 0x1ae4357881312ee 0x2a4005825d10d2 0x24415d80b10106 0x2c402a805b0d4a) (w 0x2c03d825d0172 0x16f4046808300d2 0x45c357400b80d2 0xc600586a30d72)) (q (w 0x232c37280c1042d 0x1abc06c803984ea 0x1a8c35a86b90d4e 0x16e3b580830016) (w 0x16c25a80610d45 0x201202dc76b0016 0x16e3b5805b09b2 0x16a034c00b0d45)))) (q (q (q (w 0xa4c3c3407b8b6a 0x2460d38208811b 0x3c2054c0b3015d 0x292409c88490512) (w 0x2c6284812b0336 0x1ac05785e1010d 0x1a403e80b100ea 0x201403d805b0ed6)) (q (w 0x8340de856a80f7 0x20c11b83dd011a 0x1f603e80330012 0xa4c106822b0151) (w 0x3945248a371226 0x142426c807d0186 0x1ec3b580690b6a 0x136403e80b700b6))) (q (q (w 0x1a402d807b0b6a 0x10b4089405b8ed6 0x16bc386800900ea 0x1c04181d30052) (w 0x1a7c005805b0d46 0x44c143821680f7 0xa42d7870d00ea 0x16bc02386f480fb)) (q (w 0x1a8c03e8007026a 0x1ec023c0830016 0xf1c316405b80b6 0x34425586ad0042) (w 0x18405e88510d4a 0x16e440f808301ce 0x1a402d80e10d56 0x201402d85bf0ed6)))))))) (q (q (q (q (q (q (q (w 0x9d432586448043 0x7ec25582170ab2 0x18442883c703ea 0x29c35686bb01a2) (w 0x16e435285bf01ce 0xa6c02d8083002a 0x2c01086a3103e 0x1ab200ac8050ed6)) (q (w 0x1aec0008859022a 0x10740f8819f0b6e 0x1aac11385cd10b6 0xe04036803504d6) (w 0x1ae42748069002a 0xd9404186a50d4e 0x8600a85bd002a 0x5401085c30061))) (q (q (w 0xd92010c0150b7a 0x5401086b90246 0x964048402180d2 0xc600a81d702ce) (w 0x8600a85bd0041 0xa641378b990199 0x5fc0198353010e 0x16e0348021002a)) (q (w 0xaec41b85c30dd5 0x16c01c80618d76 0x16dc40f86a510a2 0xe60348021002a) (w 0x3c415d8275020d 0x16dc01986bb10a2 0x133c079881f002a 0x1a401c84b5033a)))) (q (q (q (w 0x16e35286b90042 0x182036c5b70029 0x3c413a806d10a2 0xe4079881f002a) (w 0x16c352802100d2 0x38c2a8816a80b7 0x674536895100b6 0x142400a8039096a)) (q (w 0x542de80690042 0x18fc61283648073 0x2411b83c31732 0x16e2db86bb0d5a) (w 0xc407282871225 0x17f4315805b00d6 0x207c35286bb12ee 0x1aac079822304ea))) (q (q (w 0x13642db80490186 0x1a400a80390106 0x8600a85bd0042 0x1ae42e1802900ed) (w 0x2c01086a3002a 0xa42e180468053 0x542de8021002a 0x1af2010c13d002b)) (q (w 0x16dc0bf86bb1516 0x95c00a402989b2 0x1ab4234804a8063 0x1aec15d80010bbe) (w 0x35c01486ab0062 0x149435a83810d5e 0x1a9435384e909b2 0x20c00a80210d72))))) (q (q (q (q (w 0xa627780148003 0x177c26a80ab1515 0x35c35d89b50576 0xa435780310002) (w 0x5426c85250d6a 0x1a9c35286b90042 0x2cf4041800b0d46 0x149400a4001802a)) (q (w 0xaec29b869a8053 0x16dc35d8a8b10a2 0xec407580d70d5a 0x1ae437a85af0d5e) (w 0x414d86a70d4a 0xa435a802109b2 0xa435a85c30106 0x52000c015167a))) (q (q (w 0x600085bd0836 0x9ac0d740158fde 0xa6000880e8043 0x16405080970251) (w 0x59c0e581e70056 0x2b452480e3050e 0x9ac05a8c1d0ce6 0x1a8c26d86b90002)) (q (w 0x1aa429880150016 0xa42e186af0002 0x401b402b802a 0x170c00a402b8056) (w 0x1abc3aa802e8063 0x1a9435c85c3013e 0x20c35186a71196 0xa429880150016)))) (q (q (q (w 0xae00086a90056 0x1a8c35c802f013d 0x1a9c46586a50016 0xa429880150106) (w 0x5240a886af0eaa 0xae00086a90056 0x78a017c97705e5 0x1364071800902b2)) (q (w 0xf0c027817d109a 0x406281b301ca 0x2c3518509002a 0xa5c14686ba8073) (w 0x18bc02785b70bfe 0xe435589ad006e 0x1ae42e186af073a 0x435486a70d4a))) (q (q (w 0x142400a802b0cca 0xa400580830d46 0x1a9c01786a48073 0x1cca017c0150106) (w 0x17f431583650eaa 0x5401c88cb005e 0x199400086a90d4e 0x301a015c0830056)) (q (w 0xae015802f8002 0x861b280210069 0x1aac13a80c50dc9 0x704238841d148e) (w 0xdc2db86bb10a2 0x1a9435c80150002 0xac34580290d4e 0xd9400580830d46)))))) (q (q (q (q (q (w 0x1d5409f4029802a 0xc42db86af0d76 0x1a9c00a80291196 0xbc041802b0d16) (w 0xae2e185ae8053 0x1a8c35c80150042 0x86014800b0106 0x5404185c30e19)) (q (w 0x4056809e8063 0xc4010802b002a 0x2c04186a3002a 0x16f40178029000e) (w 0x1d3402e4001802a 0x191c120835301de 0x17c259808b0002 0x2e000838106a6))) (q (q (w 0x85407f40158dee 0x226c1af40218002 0x44ff82b502f2 0xbe11680008053) (w 0x2018c9af0001 0xb340004035858a 0xe61658000806f 0x2023c1ad0001)) (q (w 0x1c7400040498c8e 0x13e08680008097 0x202cc10b0001 0xaac000405b8212) (w 0x17e082800080bb 0x2030c1010001 0xacc0004069855e 0x1b6158800080d7)))) (q (q (q (w 0x203dc2d30001 0x2f7c000407d856a 0x8e0118000810f 0x2046c1550001) (w 0x8cc00040918472 0x2861688000813f 0x2053c2cf0001 0x58400040a9855a)) (q (w 0x2b639780008157 0x2057c7350001 0x12e400040b190da 0x2de51880008167) (w 0x205dc9cf0001 0x62400040bd82f6 0x30e1fd80008183 0x2062c2a50001))) (q (q (w 0x25fc0004025804a 0x33e4238000819b 0x2068cab10001 0x297400040d59312) (w 0x3663a7800081af 0x206dc9610001 0x1e8c00040e394d6 0x39e3d6800081cb)) (q (w 0x2074c7d30001 0xbd400040eb8342 0x3c6597800081df 0x2079c1a50001) (w 0xdf400040f58356 0x3f60da800081ef 0x207fc80b0001 0x6dc000410192d2))))) (q (q (q (q (w 0x41610880008207 0x2083c7cb0001 0x784000410993f2 0xf601e80008217) (w 0x2086c82f0001 0xaa4000410f9062 0x4560f580008227 0x208bc6670001)) (q (w 0x21c4000411991e2 0x14602880008247 0x2094c1ef0001 0x21f4000412b86e2) (w 0x4be4eb8000825b 0x2009c0130001 0x22c00041398c12 0x52610180008117))) (q (q (w 0x20a8c1750001 0x3740004153840e 0x556107800081bb 0x20acc1f90001) (w 0x5c0004161911e 0x5a60ed8000802f 0x20b5c1830001 0xafc0004171842a)) (q (w 0x5e6160800082eb 0x20bdc56f0001 0x5b400041838642 0x616361800082db) (w 0x20c4c22f0001 0x8fc000419b8432 0x6861208000833f 0x20d2c2350001)))) (q (q (q (w 0x92400041a7848e 0x6ae0ee80008353 0x20a3c1470001 0x96c000411d823a) (w 0x6ce1308000835b 0x20dac2630001 0x9c400041b793fe 0x2160428000837b)) (q (w 0x20e0c27d0001 0x63c00041c3850a 0x15e02b8000831f 0x20e3c1df0001) (w 0x32c00041cb96de 0x13602680008197 0x20b9c1730001 0xfc00041d390d6))) (q (q (w 0x65e0cb8000807f 0x59a000c28f0001 0x96012816f82de 0x1a7a0eac1710b5d) (w 0x17340dd4015802a 0x1cfc06e41bb823a 0x26e410941d78522 0x11c413c8a4683b7)) (q (w 0x307c6148c410ae6 0x542e2808100fe 0x16c00a85b70d5e 0x21ec30b83068103) (w 0x15b20eec5cd10ba 0x7740b383d10b02 0x18e20edc67d03b6 0x15cc09041dd8092))))))) (q (q (q (q (q (q (w 0x1bec5af8141011e 0x1f415b81510416 0x140c094800b00d2 0x222047c4b300a2) (w 0x17141748127023e 0x11f42e281a88113 0x19cc0c680890772 0x2940be81670162)) (q (w 0x4540b081b7109a 0x152407e4089807e 0x144094808f0112 0x77400a80850966) (w 0x198c35740518016 0x3ac35586d70c5e 0x2d44dc81010012 0x1640a881f10416))) (q (q (w 0x1f40a482b700b6 0x3a40cf408980d2 0x59c3398ba9029e 0x224018809102fa) (w 0x54042800b00a2 0xe2c0f9400b83ba 0x5bc23388b103d2 0x1f4052817d02ce)) (q (w 0x2140b08029036e 0x2c0ee80150102 0x7140ed800880a3 0x21403e814900b2) (w 0x171403140818962 0x114355846308d2 0x53c15b8009037e 0x19cc5d480bd09ea)))) (q (q (q (w 0xc4048817d02ce 0x77400580510102 0xa0a005c015010a 0x752018c0b50b6e) (w 0x2e00a800b0b8a 0x2e00585bd0029 0x4340aa84b3038d 0x9a2022c049022e)) (q (w 0x34400481ad028a 0x354034810105d2 0x13c02c80fd04b2 0x1240dc8119008a) (w 0x1dc35c4045839a 0x542de80518376 0x5402281c50016 0x7c4cb400b8016))) (q (q (w 0x7e2e68253002b 0x6dc00485cd0049 0x12440240458166 0x5ec09281bc80ef) (w 0x3bc095408192b6 0x86c2e680148113 0x5603480b70096 0x3b2047c8610181)) (q (w 0x24602481ad01a2 0x41a036cb5d00d9 0x14a058c8ff035a 0x197443486a70bfe) (w 0x214428185a30b8a 0x12435c84b309f6 0x2ce2db86bb0d46 0x1aaa044c20b0111))))) (q (q (q (q (w 0x9ec1e284191252 0x1f34315844f184a 0x1a9c02985f70bfa 0x11407c808910d2) (w 0x1ab454586bb0166 0x68402486b90d46 0x16f4005876b0b6e 0x16ba029c6af0ed6)) (q (w 0x1dac02985c50086 0x4ca021c80f0092 0x21ba029c6810a4e 0x56c0b3899701ee) (w 0x41c03640899372 0x1b6044801f037a 0x87c10d85e30bad 0xf403480b70bee))) (q (q (w 0xadc20c806d04f2 0x20dc5538c290e06 0x310413c86770d3a 0x307c2e2857308d6) (w 0x684042807f1856 0x2c021876d0ed6 0x204029406d8d46 0x12c420e84290e06)) (q (w 0x7c085405380fe 0x184c17882b703e2 0x4fc3178c290bfe 0x7e13c8c2b184a) (w 0xadc07c805d0805 0x14c00a8045007a 0x11ac6208279003e 0x1fc6158c1f0b8a)))) (q (q (q (w 0x684021876b0016 0x16f4351806d0eda 0x16ba00fc6af0ed6 0x214018801f0b8a) (w 0x10c0e280430ed6 0xc60dd8280803f 0xc406080030501 0x7c00584b30d5e)) (q (w 0x1e940bb81ce8007 0x28c13680e7049e 0x17240e4800911fe 0x5cc1c08bc90202) (w 0x21c086816d01c6 0x2c02480030116 0x7a001c01f039a 0xc0e2403180a2))) (q (q (w 0x16f40d340038062 0x1d408140318b6a 0x12cc018869e807b 0x59c14480dc8063) (w 0x10e0eb802302ae 0xc600185bd0061 0x11601180cb0379 0x1460b380a101e5)) (q (w 0xf0431388870d59 0x1a2c07c82b70d2a 0x45c07181730d76 0x21c04580490b6a) (w 0x1a5a029c5bd0d6a 0x3e415b86950686 0x11408680e302e6 0x51c05680c7078a)))))) (q (q (q (q (q (w 0x2c02984b10aee 0x1ad40458381010e 0x7c00180310b7a 0x41c026400b8d5e) (w 0x2c38686f50322 0xc0eb8031010e 0x4ba001c01f039a 0x6dc012400b84f2)) (q (w 0xe09d8002803f 0x960c9818d0ce5 0x3600680110189 0x59c07682050695) (w 0xe408d80a701ea 0x5c421e4011826a 0x16402780088063 0xd601a8166808b))) (q (q (w 0x2fa026c1171009 0x3b41a540538b72 0x1b6024881280bb 0x59a03fc1b702cd) (w 0xa540db80818026 0x22603b80858006 0x213446285b901f5 0xc0288b23040a)) (q (w 0x6dc44d803f0112 0x13403b8161013a 0x184c41a872680a3 0x1aac35186a70d76) (w 0x1ae410f89df118a 0x6dc44d8115056e 0x1443f78161013a 0xc02680770112)))) (q (q (q (w 0x2861028b2280a3 0x1fa028c0511009 0x29c21e407f82d6 0x6dc00f816700ea) (w 0x1dc028808900d6 0x5840b8884c815b 0x14403b80ad003e 0x25c04e805c803f)) (q (w 0x604012823d040a 0x4d400f81631646 0x134001808900a2 0x15c402401f80ee) (w 0x7e00f8003004b 0x7a026c2950175 0x267c09c40518b8a 0x15e069833903a6))) (q (q (w 0x1ae435d841d027d 0x1a2c35786a710d2 0x12d40d8816701ee 0x17635580230092) (w 0x6f402880570b86 0x7c02484b504e6 0x55c2cd40898006 0x25e024831914da)) (q (w 0x170c02484b500ba 0x9cc0de80510112 0xc0d8816701e2 0x8c00f8049096a) (w 0x226389800e80bb 0x9cc0de802f00b9 0x7c00181b102ce 0x204c02484b50046))))) (q (q (q (q (w 0x9340de402f8092 0x17142e181d480bb 0x1bd42a28094815b 0x62c2e184c5082e) (w 0xadc0b3819704ce 0x58404280a5013a 0x1fc08b8115036e 0xbc001801f03fe)) (q (w 0x1a2c2378836810b 0x21a435686bb10a2 0xbc03e40958d4e 0x11a42e18062813b) (w 0x226c02b84610d56 0x1ac0db8161056e 0x252014c4b50052 0x6dc15b8167014e))) (q (q (w 0xa40ff807f00d6 0xbc042809d00a2 0x7c0568003003e 0x34c1f98a2c8053) (w 0x52c07f402f87b6 0x1bac031405187ba 0xadc01786ab00a2 0x37c0de81c30096)) (q (w 0xa42db85c30b8a 0x1b4046801f0006 0x7c2e185c503aa 0x12c0558812805f) (w 0x7643398717029a 0x6dc03e816702fa 0xa401781ff00d6 0x17200fc003003e)))) (q (q (q (w 0x12425a801f00b2 0x1da014c00300ee 0x1b4c031402f8b6e 0xbc2e285c30d2a) (w 0x25c0de86ab00c2 0x12d400f800304e6 0x1b401480770092 0x2d40f281bc8053)) (q (w 0x170c37a85af00c2 0xc03b80290b8a 0x16ec0294029803e 0x291c35d402f8d56) (w 0x1a542b886a710d2 0x42c02c80c30d16 0x170c2db80df037a 0x7c05480770b8a))) (q (q (w 0x12e03680030052 0x9fc010c0210f75 0xc0fb810b00a3 0x12c00f80a90002) (w 0x6bc2d740018052 0x53400085c50b86 0xa402580510216 0x600f80030152)) (q (w 0x36c10d8a13072d 0xa608980b702f2 0x2c8c0ca8a77005d 0x5ac01b816702ba) (w 0x80402281070052 0xbe000801f0006 0x240e880411801 0xde00182011752))))))))) (q (q (q (q (q (q (w 0xadc017804d0129 0x80402281070052 0xbe000801f0006 0x105a01ac0130069) (w 0x1fba025c09b0146 0x804004402f805e 0x2012026c06100be 0x134001402f805e)) (q (w 0xadc05d8094809b 0x16dc026802900a7 0x7fc00f8201008a 0x1360018001005e) (w 0x6402bc54f0f39 0x240a6805d90b6 0x7c02c804f01fa 0x13e0018001005e))) (q (q (w 0x216c33980b500e1 0x724088804b1426 0x4aa025c08f020e 0x41c0ff85b700a6) (w 0x7c000802f009e 0x1a543fd406d8006 0xadc36b40718112 0x44403880b70c42)) (q (w 0x7c410581c90b86 0x41c02586ab00da 0x7c026804f01f2 0x12e000802f0b6e) (w 0x17fc351800b0d4d 0x1a410f84f10c8a 0x7f40b386ab0072 0xa8c42d82670d72)))) (q (q (q (w 0x16dc025814d1792 0x134027808f0956 0x401781ff003e 0x804022400b8006) (w 0x14c05e40398006 0xbc2db803903fe 0xc0008201020e 0x1f1c353404b803e)) (q (w 0x41c35686bb0d16 0x16dc02581f10416 0x7c10086b90072 0xbe0018001005e) (w 0x2e017800b1025 0x3084083800d0121 0x4dc12585c70286 0x3d401a82fb00d2))) (q (q (w 0xc14a801302ce 0x440874013826a 0x704058800d06c2 0x18402f81071752) (w 0xc4009800300b6 0x2c000801f0026 0xc01d8106801b 0x3400584b50042)) (q (w 0x41c0184011803e 0x3425a80110076 0x36005801f0006 0x1bd405a80611751) (w 0x342e285c30056 0x2e000801f0016 0xc14a81850101 0xc0058024801b))))) (q (q (q (q (w 0x12bc5a48ba88023 0x18a009c003044a 0x18415b86ab0d2a 0xe400480151376) (w 0x170c00682010332 0xc00885b70026 0x3600f80010016 0x442db80131025)) (q (w 0x3400f80010016 0x53402e8ba8801b 0x142002c003000a 0x44002800d020e) (w 0x600f80010016 0x2f841f88c131839 0x86c3f740058a12 0x12d402481b5013e))) (q (q (w 0xc0008509000a 0xc0c34784948017 0x5d400b81830012 0x4b406781670036) (w 0x22c1c080e5015e 0x142404381e70046 0x10fc045400d811a 0x4002800b095e)) (q (w 0x36400440058006 0x59c0cd801d1736 0x12d446984c90e0a 0x14240248023011a) (w 0x2e0018001000a 0x55412c80f50419 0x14284800b0ce6 0xcd2005c0030002)))) (q (q (q (w 0x90c004816900ae 0x2bc0da808d001a 0x1424002800b010e 0x2012000c0030002) (w 0x1ad43f6889b13be 0x1603b81b700fa 0x4c2005c10900d5 0x1a9c35782ef0f82)) (q (w 0x16fc03a82b703f6 0x16d42e0803f022a 0x1fbc40280050002 0xf1c3ba844c800b) (w 0x1aac1a086ad0d5e 0x1a544dd8721007a 0x1142df803705d2 0x16d42e08107021e))) (q (q (w 0x3e403b80030002 0x3a006c805000a 0x3143fd84c10dc2 0x87436b80750c42) (w 0x1a542e0818f03e2 0x1ab2007c5b50b7e 0x167c33084190846 0x19cc03a84c10126)) (q (w 0x26ec355800f02a6 0xdc12a86950136 0xa406885bf056e 0x16d40c785c10312) (w 0x3e403b80030002 0x114083816502c6 0x1fbc4028005001a 0xd840e8810e800b)))))) (q (q (q (q (q (w 0x6401385c1043a 0x53442d867300ca 0x65c0508166801b 0x17042df86f50b5e) (w 0x16fc2e086f4801f 0x3c25a82290016 0x403b800d000a 0x41c17c400b8006)) (q (w 0x1dc00680050b82 0x2c002c0030002 0x1dc00281b68017 0x16f400180250016) (w 0x35c52a40058002 0x2e0e68117022a 0x2c25a81ab0339 0x4342da81d70ce6))) (q (q (w 0x374144801b0086 0x1400180010a12 0x640d587248017 0x10451a81b30012) (w 0x374144801b0016 0xc00285090002 0xe03d80788003 0x2002c13d0001)) (q (w 0x362db800b8836 0xf22007cc070001 0x9dc0af863505fa 0x163412282c3030e) (w 0x1d5c2ef8aa70b46 0x189c31484710cae 0x48c20e80c90d16 0x1aac35788510d72)))) (q (q (q (w 0x5fc2e185bd0752 0x1aec00784b706a6 0x14cc2748005001a 0x21a455340118016) (w 0x1bac20c88510d72 0x34c2de85c50d5e 0x3c006800501c2 0x137a002c0110016)) (q (w 0x3c1c086af00e6 0x2c274800d0d76 0x4435680050d56 0x459e800b0b86) (w 0x56413640058d46 0x2402c826f019a 0xcc0e581a5008e 0x1d8c4658aa68013))) (q (q (w 0x5fc58284190dd6 0x1abc35c831901a6 0x1cc00486ac801b 0x1abc00686ab023a) (w 0x170c35c86bb10a2 0xe0400585bd0b6e 0x13a400281cd0d4e 0x2cf4000813d001e)) (q (w 0x16c00140058002 0x4d42dc86f50e1a 0xb2001c005000e 0x16c00280070132) (w 0x4140d18066800f 0x2e2004c70d0dea 0x46038003000e 0xe002800b0dea))))) (q (q (w 0x16dc42886eb00dd 0xec443480030d5a 0x301c2de86b9083a 0xa6c00585af0002) (w 0x2cf2001c6af000a 0x2ddc00184db0012 0x16bc0008c070762 0x4f400580050e1a)) (q (w 0x170c00540038002 0x2001c0830006 0x300aa 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h55 h59 h79 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2535520 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1212,(R (R Z2191 u47 47) u59 59),Z3620⟩,⟨Z401,Z1412,Z2364,Z3935⟩,⟨Z650,(R u98 Z1735 98),(R (R Z2752 u119 119) u125 125),Z4118⟩,⟨(R Z964 u81 81),Z1958,Z3001,(R Z964 u81 81)⟩⟩,⟨⟨Z139,Z1248,Z2231,Z3741⟩,⟨(R u65 Z449 65),(R (R Z1469 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),(R (R Z3963 u15 15) u79 79)⟩,⟨Z714,(R Z1794 u97 97),(R u63 (R u55 Z2811 55) 63),Z4140⟩,⟨Z1038,Z2039,Z3177,Z1038⟩⟩,⟨⟨(R u65 Z231 65),(R Z1287 u81 81),Z2267,Z3837⟩,⟨Z546,Z1516,Z2624,Z4029⟩,⟨Z794,Z1852,Z2872,Z794⟩,⟨(R u18 Z1077 18),Z2062,(R u128 (R u127 Z3297 127) 128),(R u18 Z1077 18)⟩⟩,⟨⟨Z329,(R (R Z1364 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3895⟩,⟨Z600,Z1548,(R Z2695 u114 114),Z4067⟩,⟨(R u82 Z906 82),(R Z1903 u97 97),Z2946,(R u82 Z906 82)⟩,⟨(R u55 Z1133 55),(R Z2114 u97 97),Z3559,(R u55 Z1133 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1216,Z2198,Z3661⟩,⟨Z405,Z1424,Z2369,Z3939⟩,⟨Z654,Z1746,Z2781,Z4124⟩,⟨(R u82 Z997 82),Z1985,(R Z3017 u114 114),(R u82 Z997 82)⟩⟩,⟨⟨Z175,Z1264,Z2242,Z3760⟩,⟨Z486,Z1478,(R Z2483 u111 111),(R (R Z3969 u15 15) u79 79)⟩,⟨Z718,(R u34 Z1811 34),(R u63 (R u55 Z2820 55) 63),Z4156⟩,⟨Z1053,Z2043,(R (R Z3201 u61 61) u64 64),Z1053⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1319 82),Z2276,Z3858⟩,⟨Z558,Z1529,(R (R Z2642 u119 119) u123 123),Z4045⟩,⟨Z814,Z1881,(R u128 Z2900 128),Z814⟩,⟨(R u82 Z1103 82),(R Z2089 u33 33),(R u128 Z3316 128),(R u82 Z1103 82)⟩⟩,⟨⟨Z336,(R Z1388 u95 95),Z2329,Z3909⟩,⟨Z607,Z1552,Z2700,Z4075⟩,⟨Z917,(R u34 Z1917 34),(R (R Z2960 u123 123) u125 125),Z917⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2145 98),Z3579,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1224,(R (R Z2217 u111 111) u123 123),Z3718⟩,⟨(R u1 Z423 1),Z1429,Z2376,Z3949⟩,⟨(R Z666 u79 79),Z1779,Z2788,Z4130⟩,⟨(R u82 Z1007 82),(R Z2006 u111 111),(R (R Z3094 u59 59) u64 64),(R u82 Z1007 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1271,Z2254,Z3771⟩,⟨Z498,(R (R Z1496 u95 95) u125 125),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3975 u15 15) u79 79)⟩,⟨Z722,(R u98 Z1829 98),(R u63 (R u55 Z2826 55) 63),Z4160⟩,⟨Z1063,Z2047,Z3222,Z1063⟩⟩,⟨⟨Z276,(R u82 Z1328 82),(R (R Z2300 u47 47) u61 61),Z3864⟩,⟨(R Z563 u79 79),Z1535,(R Z2670 u50 50),Z4055⟩,⟨Z818,Z1888,Z2904,Z818⟩,⟨(R u82 Z1113 82),Z2096,Z3337,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z1392 u95 95) u123 123),Z2345,Z3916⟩,⟨Z614,(R (R Z1631 u31 31) u64 64),Z2732,Z4105⟩,⟨Z950,(R u98 Z1938 98),Z2965,Z950⟩,⟨Z1182,(R u98 Z2154 98),Z3595,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1232,Z2223,Z3733⟩,⟨(R u65 Z441 65),Z1440,Z2448,Z3956⟩,⟨Z675,Z1789,(R Z2801 u114 114),Z4136⟩,⟨(R u82 Z1011 82),Z2011,Z3112,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1280,Z2258,Z3816⟩,⟨Z522,Z1503,(R u55 Z2595 55),(R (R Z3979 u15 15) u79 79)⟩,⟨Z790,(R u98 Z1839 98),(R u55 Z2863 55),Z4164⟩,⟨(R Z1070 u81 81),Z2056,(R u128 (R u127 Z3293 127) 128),(R Z1070 u81 81)⟩⟩,⟨⟨Z287,(R u82 Z1334 82),Z2311,Z3875⟩,⟨Z594,Z1541,Z2681,Z4061⟩,⟨(R Z826 u79 79),Z1898,(R (R Z2933 u59 59) u61 61),(R Z826 u79 79)⟩,⟨(R u82 Z1120 82),Z2103,Z3491,(R u82 Z1120 82)⟩⟩,⟨⟨Z395,Z1401,Z2359,Z3925⟩,⟨Z618,(R u128 Z1651 128),(R (R Z2747 u119 119) u125 125),Z4111⟩,⟨Z960,(R u98 Z1948 98),Z2994,Z960⟩,⟨Z1191,(R u98 Z2163 98),Z3615,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1213,(R (R Z2193 u47 47) u59 59),Z3632⟩,⟨Z402,Z1413,Z2365,Z3936⟩,⟨Z651,(R u98 Z1736 98),Z2753,Z4119⟩,⟨(R Z966 u81 81),(R u55 Z1961 55),(R Z3012 u114 114),(R Z966 u81 81)⟩⟩,⟨⟨Z172,(R Z1256 u17 17),Z2233,Z3756⟩,⟨(R u65 Z450 65),(R (R Z1470 u31 31) u61 61),(R u128 Z2473 128),(R (R Z3964 u15 15) u79 79)⟩,⟨Z715,(R Z1795 u97 97),(R u63 (R u55 Z2814 55) 63),Z4153⟩,⟨(R Z1046 u17 17),Z2040,(R (R Z3198 u61 61) u64 64),(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1290 18),Z2269,Z3840⟩,⟨Z547,Z1520,Z2630,Z4030⟩,⟨Z795,Z1866,(R u128 Z2896 128),Z795⟩,⟨(R u18 Z1083 18),Z2063,(R u128 (R u127 Z3298 127) 128),(R u18 Z1083 18)⟩⟩,⟨⟨Z330,(R (R Z1367 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3896⟩,⟨Z601,Z1549,(R Z2696 u114 114),Z4069⟩,⟨(R u82 Z907 82),(R Z1904 u97 97),Z2948,(R u82 Z907 82)⟩,⟨Z1158,(R Z2115 u97 97),Z3572,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1217,Z2200,Z3670⟩,⟨Z406,Z1425,Z2370,(R (R Z3940 u15 15) u79 79)⟩,⟨Z663,(R Z1769 u33 33),Z2782,Z4127⟩,⟨(R u82 Z998 82),Z1988,Z3071,(R u82 Z998 82)⟩⟩,⟨⟨Z176,Z1265,Z2250,Z3762⟩,⟨Z488,Z1479,Z2488,(R (R Z3970 u15 15) u79 79)⟩,⟨Z719,(R u98 Z1826 98),(R u63 (R u55 Z2821 55) 63),Z4157⟩,⟨Z1057,Z2044,(R u128 Z3214 128),Z1057⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1322 82),(R (R Z2297 u47 47) u61 61),Z3859⟩,⟨(R Z559 u79 79),Z1532,(R (R Z2645 u119 119) u123 123),Z4046⟩,⟨Z815,Z1882,Z2901,Z815⟩,⟨(R u82 Z1107 82),Z2091,Z3325,(R u82 Z1107 82)⟩⟩,⟨⟨Z342,(R (R Z1389 u95 95) u123 123),Z2332,Z3912⟩,⟨Z611,(R (R Z1628 u31 31) u64 64),(R u55 Z2704 55),Z4076⟩,⟨Z935,(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125),Z935⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2148 98),Z3589,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1225,(R (R Z2219 u111 111) u123 123),Z3719⟩,⟨(R u65 Z434 65),Z1430,Z2380,Z3951⟩,⟨(R Z667 u79 79),Z1780,Z2789,Z4131⟩,⟨(R u82 Z1008 82),(R (R Z2008 u111 111) u119 119),(R (R Z3096 u59 59) u64 64),(R u82 Z1008 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1273,Z2255,Z3773⟩,⟨(R Z509 u66 66),(R (R Z1497 u95 95) u125 125),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z3976 u15 15) u79 79)⟩,⟨Z723,(R u98 Z1836 98),Z2859,Z4161⟩,⟨Z1064,Z2052,(R Z3228 u125 125),Z1064⟩⟩,⟨⟨Z277,(R u82 Z1329 82),(R (R Z2302 u47 47) u61 61),Z3866⟩,⟨(R Z564 u79 79),Z1536,Z2678,Z4056⟩,⟨Z820,Z1892,(R u128 Z2905 128),Z820⟩,⟨(R u82 Z1114 82),Z2097,Z3339,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z352 u79 79),(R (R Z1393 u95 95) u123 123),Z2356,Z3917⟩,⟨Z615,(R u128 Z1645 128),Z2733,Z4108⟩,⟨Z951,(R u98 Z1942 98),Z2966,Z951⟩,⟨Z1184,(R u98 Z2157 98),Z3596,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1233,Z2226,Z3735⟩,⟨(R u65 Z443 65),Z1444,(R (R Z2456 u47 47) u64 64),Z3958⟩,⟨Z703,Z1790,(R Z2804 u114 114),Z4137⟩,⟨(R u82 Z1012 82),Z2019,(R u128 Z3115 128),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1282 u81 81),Z2259,Z3823⟩,⟨Z532,Z1504,(R u55 Z2600 55),(R (R Z3980 u15 15) u79 79)⟩,⟨Z791,(R u98 Z1840 98),(R u55 Z2865 55),Z4165⟩,⟨(R Z1071 u81 81),Z2057,(R u128 (R u127 Z3294 127) 128),(R Z1071 u81 81)⟩⟩,⟨⟨Z288,Z1337,Z2320,Z3876⟩,⟨Z595,Z1542,Z2682,Z4062⟩,⟨(R Z827 u79 79),(R Z1899 u97 97),(R (R Z2934 u59 59) u61 61),(R Z827 u79 79)⟩,⟨(R u82 Z1121 82),Z2106,Z3496,(R u82 Z1121 82)⟩⟩,⟨⟨Z398,Z1403,Z2361,Z3929⟩,⟨Z628,(R Z1653 u95 95),(R (R Z2748 u119 119) u125 125),Z4112⟩,⟨Z961,(R u98 Z1949 98),Z2995,Z961⟩,⟨Z1202,Z2166,Z3616,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1214,(R (R Z2195 u47 47) u59 59),Z3639⟩,⟨Z403,Z1421,Z2367,Z3937⟩,⟨Z652,(R u98 Z1739 98),Z2755,Z4120⟩,⟨(R Z967 u81 81),(R u55 Z1964 55),(R Z3015 u114 114),(R Z967 u81 81)⟩⟩,⟨⟨Z173,(R Z1259 u17 17),Z2235,Z3758⟩,⟨(R u65 Z452 65),(R (R Z1471 u31 31) u61 61),(R u128 Z2475 128),(R (R Z3965 u15 15) u79 79)⟩,⟨Z716,(R Z1796 u97 97),(R u63 (R u55 Z2815 55) 63),Z4154⟩,⟨Z1051,Z2041,(R (R Z3199 u61 61) u64 64),Z1051⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1299 18),Z2270,Z3841⟩,⟨Z548,Z1527,Z2636,Z4038⟩,⟨Z796,(R Z1875 u33 33),Z2898,Z796⟩,⟨(R u18 Z1089 18),Z2064,(R u128 (R u127 Z3299 127) 128),(R u18 Z1089 18)⟩⟩,⟨⟨Z332,Z1370,(R Z2327 u125 125),(R (R Z3897 u15 15) u79 79)⟩,⟨Z605,Z1550,(R Z2697 u114 114),Z4073⟩,⟨(R u82 Z910 82),Z1905,Z2958,(R u82 Z910 82)⟩,⟨Z1167,(R Z2116 u97 97),Z3574,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1218,Z2205,Z3697⟩,⟨(R u1 Z417 1),Z1426,Z2374,Z3945⟩,⟨Z664,Z1777,Z2783,Z4128⟩,⟨(R u82 Z999 82),Z1997,(R (R Z3092 u59 59) u64 64),(R u82 Z999 82)⟩⟩,⟨⟨Z184,Z1267,Z2252,Z3763⟩,⟨Z489,Z1481,(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z3971 u15 15) u79 79)⟩,⟨Z720,(R u98 Z1827 98),(R u63 (R u55 Z2823 55) 63),Z4158⟩,⟨Z1058,Z2045,(R u128 Z3216 128),Z1058⟩⟩,⟨⟨Z244,(R u82 Z1323 82),(R Z2298 u47 47),Z3860⟩,⟨(R Z560 u79 79),Z1533,(R (R Z2646 u119 119) u123 123),Z4050⟩,⟨Z816,Z1886,(R u128 Z2902 128),Z816⟩,⟨(R u82 Z1108 82),Z2093,Z3327,(R u82 Z1108 82)⟩⟩,⟨⟨Z345,(R (R Z1390 u95 95) u123 123),Z2333,Z3914⟩,⟨Z612,(R (R Z1629 u31 31) u64 64),Z2706,Z4077⟩,⟨Z948,(R u98 Z1936 98),(R Z2963 u125 125),Z948⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2151 98),Z3591,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1227,(R (R Z2221 u111 111) u123 123),Z3722⟩,⟨(R u65 Z437 65),Z1432,Z2381,Z3952⟩,⟨(R Z668 u79 79),Z1781,Z2795,Z4132⟩,⟨(R u82 Z1009 82),(R (R Z2009 u111 111) u119 119),(R u128 Z3110 128),(R u82 Z1009 82)⟩⟩,⟨⟨Z194,Z1274,Z2256,Z3800⟩,⟨(R Z510 u66 66),(R (R Z1499 u95 95) u125 125),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3977 u15 15) u79 79)⟩,⟨Z777,(R u98 Z1837 98),(R u55 Z2860 55),Z4162⟩,⟨Z1065,Z2053,(R u128 (R u127 Z3291 127) 128),Z1065⟩⟩,⟨⟨Z281,(R u82 Z1331 82),Z2307,Z3873⟩,⟨Z565,Z1538,Z2679,Z4059⟩,⟨Z821,Z1893,(R Z2908 u119 119),Z821⟩,⟨(R u82 Z1115 82),Z2100,Z3341,(R u82 Z1115 82)⟩⟩,⟨⟨Z385,Z1394,Z2357,(R (R Z3919 u15 15) u79 79)⟩,⟨Z616,(R u128 Z1647 128),Z2736,Z4109⟩,⟨Z952,(R u98 Z1943 98),Z2978,Z952⟩,⟨Z1187,(R u98 Z2160 98),Z3613,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1234,Z2229,Z3737⟩,⟨(R u65 Z446 65),Z1446,(R (R Z2458 u47 47) u64 64),Z3959⟩,⟨Z706,Z1791,(R Z2805 u114 114),Z4138⟩,⟨Z1021,Z2020,Z3117,Z1021⟩⟩,⟨⟨(R u65 Z226 65),(R Z1285 u81 81),Z2262,Z3833⟩,⟨Z541,Z1510,(R u55 Z2606 55),Z4019⟩,⟨Z792,(R u98 Z1841 98),(R u55 Z2866 55),Z4166⟩,⟨(R Z1072 u81 81),Z2058,(R u128 (R u127 Z3295 127) 128),(R Z1072 u81 81)⟩⟩,⟨⟨(R Z296 u66 66),Z1341,(R (R Z2323 u111 111) u125 125),Z3879⟩,⟨Z596,Z1545,Z2692,Z4063⟩,⟨(R Z828 u79 79),(R Z1900 u97 97),(R (R Z2935 u59 59) u61 61),(R Z828 u79 79)⟩,⟨Z1126,Z2109,Z3521,Z1126⟩⟩,⟨⟨Z399,Z1404,Z2362,Z3931⟩,⟨Z637,(R u34 Z1719 34),(R Z2749 u119 119),Z4113⟩,⟨Z962,(R u98 Z1950 98),Z2997,Z962⟩,⟨Z1210,Z2170,Z3618,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1215,(R (R Z2196 u47 47) u59 59),Z3651⟩,⟨Z404,Z1423,Z2368,Z3938⟩,⟨Z653,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2776 u50 50),Z4122⟩,⟨(R u18 Z985 18),(R u55 Z1970 55),(R Z3016 u114 114),(R u18 Z985 18)⟩⟩,⟨⟨Z174,Z1262,Z2240,Z3759⟩,⟨Z455,(R (R Z1473 u31 31) u61 61),(R u128 Z2481 128),(R (R Z3966 u15 15) u79 79)⟩,⟨Z717,(R Z1798 u97 97),(R u63 (R u55 Z2817 55) 63),Z4155⟩,⟨Z1052,Z2042,(R (R Z3200 u61 61) u64 64),Z1052⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1316 82),Z2275,Z3854⟩,⟨Z554,Z1528,(R (R Z2641 u119 119) u123 123),Z4044⟩,⟨Z797,Z1880,(R u128 Z2899 128),Z797⟩,⟨(R u18 Z1094 18),Z2076,(R u128 (R u127 Z3300 127) 128),(R u18 Z1094 18)⟩⟩,⟨⟨Z333,Z1381,(R (R Z2328 u111 111) u125 125),Z3906⟩,⟨Z606,Z1551,(R Z2699 u114 114),Z4074⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1916 34),(R (R Z2959 u123 123) u125 125),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1176 u95 95),(R u34 Z2134 34),Z3578,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1222,Z2211,Z3716⟩,⟨(R u1 Z421 1),Z1428,Z2375,Z3946⟩,⟨(R Z665 u79 79),Z1778,Z2787,Z4129⟩,⟨(R u82 Z1000 82),(R (R Z2005 u111 111) u119 119),(R (R Z3093 u59 59) u64 64),(R u82 Z1000 82)⟩⟩,⟨⟨Z185,Z1268,Z2253,Z3764⟩,⟨Z497,(R (R Z1495 u95 95) u125 125),Z2525,(R (R Z3972 u15 15) u79 79)⟩,⟨Z721,(R u98 Z1828 98),(R u63 (R u55 Z2824 55) 63),Z4159⟩,⟨Z1059,Z2046,Z3220,Z1059⟩⟩,⟨⟨Z275,(R u82 Z1325 82),(R (R Z2299 u47 47) u61 61),Z3861⟩,⟨(R Z561 u79 79),Z1534,Z2647,Z4053⟩,⟨Z817,Z1887,(R u128 Z2903 128),Z817⟩,⟨(R u82 Z1109 82),Z2094,Z3328,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z347 u79 79),(R Z1391 u123 123),Z2339,Z3915⟩,⟨Z613,(R (R Z1630 u31 31) u64 64),(R u55 Z2712 55),Z4078⟩,⟨Z949,(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125),Z949⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2152 98),Z3593,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1230,(R (R Z2222 u111 111) u123 123),Z3724⟩,⟨(R u65 Z440 65),Z1437,Z2435,Z3955⟩,⟨(R Z670 u79 79),Z1782,(R Z2800 u114 114),Z4135⟩,⟨(R u82 Z1010 82),(R (R Z2010 u111 111) u119 119),Z3111,(R u82 Z1010 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1277,Z2257,Z3813⟩,⟨Z512,Z1500,Z2594,(R (R Z3978 u15 15) u79 79)⟩,⟨Z789,(R u98 Z1838 98),(R u55 Z2862 55),Z4163⟩,⟨Z1069,Z2055,(R u128 (R u127 Z3292 127) 128),Z1069⟩⟩,⟨⟨Z282,(R u82 Z1332 82),Z2309,Z3874⟩,⟨Z593,Z1540,Z2680,Z4060⟩,⟨Z822,Z1894,Z2912,Z822⟩,⟨(R u82 Z1119 82),Z2102,Z3488,(R u82 Z1119 82)⟩⟩,⟨⟨Z391,Z1398,Z2358,Z3924⟩,⟨Z617,(R u128 Z1650 128),Z2745,Z4110⟩,⟨Z953,(R u98 Z1944 98),Z2992,Z953⟩,⟨Z1190,(R u98 Z2161 98),Z3614,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1235,Z2230,Z3739⟩,⟨(R u65 Z447 65),Z1447,(R (R Z2459 u47 47) u64 64),Z3960⟩,⟨Z713,Z1792,(R u63 (R u55 Z2808 55) 63),Z4139⟩,⟨Z1023,Z2031,(R Z3121 u123 123),Z1023⟩⟩,⟨⟨(R u65 Z227 65),(R Z1286 u81 81),Z2265,Z3835⟩,⟨Z542,Z1513,Z2623,Z4028⟩,⟨Z793,Z1850,(R u55 Z2869 55),Z4167⟩,⟨(R Z1074 u81 81),Z2061,(R u128 (R u127 Z3296 127) 128),(R Z1074 u81 81)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1363 u31 31) u59 59),(R Z2324 u111 111),Z3881⟩,⟨Z599,Z1546,(R Z2694 u114 114),Z4064⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1901 u97 97),(R (R Z2938 u59 59) u61 61),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1129,(R Z2112 u97 97),Z3553,Z1129⟩⟩,⟨⟨Z400,Z1407,Z2363,Z3934⟩,⟨Z638,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2750 u119 119) u125 125),Z4115⟩,⟨Z963,Z1955,Z2998,Z963⟩,⟨Z1211,Z2174,Z3619,Z1211⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
