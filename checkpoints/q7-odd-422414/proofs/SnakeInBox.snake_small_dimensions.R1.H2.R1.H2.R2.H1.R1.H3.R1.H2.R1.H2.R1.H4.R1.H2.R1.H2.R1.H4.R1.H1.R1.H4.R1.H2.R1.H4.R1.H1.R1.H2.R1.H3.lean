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
private def s2570377 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 96218744414351) (lf 120410953375891) (lf 3309861)) (node (lf 927820697673220230) (lf 3691405351) (lf 68725987057755) (lf 3187075)) (node (lf 7969822190145161576584) (lf 103916399599773) (lf 132506789404873) (lf 136351119769646)) (node (lf 100616656707719) (lf 129206509461643) (lf 991335) (lf 131957099724906))) (node (node (lf 13356032135) (lf 62126769446929) (lf 9003002018649834406036) (lf 3350935)) (node (lf 7674566190327676371080) (lf 66524816023577) (lf 121510733389981) (lf 126453501706256)) (node (lf 981886983818403986) (lf 1441187618644951072) (lf 129758144315562) (lf 119859250413626)) (node (lf 11342766217) (lf 14832738445) (lf 66528306077785) (lf 11342766217))) (node (node (lf 9597722763) (lf 8855301943827363070096) (lf 123709622509781) (lf 3490127)) (node (lf 14161436819) (lf 9150449853405299277976) (lf 1585320401323098192) (lf 131951596797976)) (node (lf 8117414155484147122316) (lf 127008023109831) (lf 1657386792527724592) (lf 138551351017536)) (node (lf 129205167038635) (lf 62128917192783) (lf 1711436585126035516) (lf 129205167038635))) (node (node (lf 112710479126669) (lf 3825639475) (lf 1794139) (lf 3342697)) (node (lf 118209782145159) (lf 102816283967642) (lf 6913024071) (lf 1523770)) (node (lf 123705863938193) (lf 14027399305) (lf 133605831098546) (lf 123159932829786)) (node (lf 11611234445) (lf 132505178579089) (lf 1974497) (lf 11611234445)))) (node (node (node (lf 9799024774) (lf 96768768655502) (lf 1089988771796639890) (lf 3326251)) (node (lf 1187857) (lf 100617327796375) (lf 68725987057749) (lf 3416479)) (node (lf 50031738707987) (lf 106115557073053) (lf 136904835670185) (lf 117659958689846)) (node (lf 127005875364007) (lf 1053955576194228362) (lf 942167) (lf 133057014022256))) (node (node (lf 110510650499207) (lf 106114751783081) (lf 119311441649815) (lf 3473729)) (node (lf 7674638256168252833928) (lf 106115288719529) (lf 139103322218701) (lf 138548129792016)) (node (lf 121506840682651) (lf 1679561) (lf 68727060930637) (lf 131953878499386)) (node (lf 15637815465) (lf 1504246261309063238) (lf 136905641238745) (lf 15637815465))) (node (node (lf 10403045515) (lf 100617462112403) (lf 136904298930391) (lf 3473755)) (node (lf 117108257235091) (lf 1414163272303001626) (lf 15101305049) (lf 102265050841116)) (node (lf 53328528777241) (lf 963883583378350214) (lf 16175145169) (lf 128656685744206)) (node (lf 129204361715851) (lf 62128917192777) (lf 16980484317) (lf 129204361715851))) (node (node (lf 1171471) (lf 12685058227) (lf 1558296054712582170) (lf 3506539)) (node (lf 1253401) (lf 68723839311931) (lf 127008828350631) (lf 1785946)) (node (lf 1008911880453062800) (lf 1663051) (lf 68727597867061) (lf 136354072559706)) (node (lf 15906250925) (lf 8855446076609906966728) (lf 3195139) (lf 15906250925)))) (node (node (node (lf 10134560903) (lf 62125695688749) (lf 14832804051) (lf 3506479)) (node (lf 97316511015049) (lf 828762948696850582) (lf 68725987057693) (lf 3383707)) (node (lf 120407060603027) (lf 9298023808194401697948) (lf 1630362445917470794) (lf 128655075131446)) (node (lf 1035923583082487942) (lf 14027432139) (lf 712759) (lf 138555109113976))) (node (node (lf 110511187435657) (lf 132503030849681) (lf 118761685827734) (lf 3293509)) (node (lf 10403094675) (lf 136901614297257) (lf 139103053652125) (lf 102264782405656)) (node (lf 121508719763613) (lf 1630279) (lf 139104127639725) (lf 117660629778496)) (node (lf 8560118009301034123400) (lf 113813078204559) (lf 16712016057) (lf 8560118009301034123400))) (node (node (lf 13624369291) (lf 133602810945683) (lf 136903762043033) (lf 3375457)) (node (lf 954862087250813074) (lf 103916399648923) (lf 1013430876934635680) (lf 123155772080156)) (node (lf 35736342700049) (lf 7047094345) (lf 7718330451) (lf 119861129461846)) (node (lf 1053937981860438154) (lf 114912858316945) (lf 1139544861982818492) (lf 1053937981860438154))) (node (node (lf 96216999387275) (lf 12416622741) (lf 121510733373595) (lf 3441009)) (node (lf 101715094462601) (lf 68723839311925) (lf 127558852591782) (lf 1966192)) (node (lf 1482921) (lf 120410416455883) (lf 136905641320629) (lf 131956428636256)) (node (lf 8707709976289488486540) (lf 8855446076609772716176) (lf 3449251) (lf 8707709976289488486540)))) (node (node (node (lf 11208351879) (lf 62126769446959) (lf 16443449557) (lf 3391803)) (node (lf 114910844559501) (lf 35737953558553) (lf 123709890977949) (lf 102264245534736)) (node (lf 120409073868947) (lf 35738221944865) (lf 130307900137643) (lf 138550679928886)) (node (lf 3825606697) (lf 14832771277) (lf 8121131065) (lf 3825606697))) (node (node (lf 900812294652502150) (lf 132503030800529) (lf 53332287348761) (lf 3162443)) (node (lf 12013723795) (lf 106115288604825) (lf 9298167940976811278492) (lf 119856968712216)) (node (lf 6936696433977169445004) (lf 113812943986823) (lf 1135039063399170220) (lf 128655746220096)) (node (lf 102816082665643) (lf 114363102445710) (lf 2072701) (lf 102816082665643))) (node (node (lf 95117487743115) (lf 133603213598867) (lf 136904298930329) (lf 3514795)) (node (lf 100615582834823) (lf 103366643826858) (lf 15705358563) (lf 136349911810076)) (node (lf 88521223381137) (lf 15638012103) (lf 133605898215603) (lf 131955757547606)) (node (lf 7315267629) (lf 132506252353743) (lf 2072769) (lf 7315267629))) (node (node (lf 113811198713999) (lf 9002857885867424759956) (lf 120960977617050) (lf 3539313)) (node (lf 6789122479188201341064) (lf 106115557187757) (lf 66528037642313) (lf 105564793733166)) (node (lf 10847144912192706764806) (lf 120410282221707) (lf 1117027414004367540) (lf 131956831289446)) (node (lf 1360113478899384334) (lf 118211795902611) (lf 3383707) (lf 1360113478899384334))))) (node (node (node (node (lf 1138823) (lf 96768768688294) (lf 133605092909203) (lf 3326245)) (node (lf 927837190414786698) (lf 101717107957927) (lf 53332555816989) (lf 3219847)) (node (lf 7969822190145161560200) (lf 139100906021037) (lf 132506789404841) (lf 102266795671606)) (node (lf 127005875314855) (lf 129207314768011) (lf 991319) (lf 133056611369066))) (node (node (lf 7305658333200028598407) (lf 106114751783085) (lf 1761367) (lf 3375425)) (node (lf 7674638247921714299016) (lf 106115288719541) (lf 139103053766813) (lf 128652524994576)) (node (lf 981886983818403978) (lf 12953526449) (lf 129207784521898) (lf 123157785346106)) (node (lf 15637749927) (lf 15906480269) (lf 13872496542763149099064) (lf 15637749927))) (node (node (lf 10403029131) (lf 1466419) (lf 136903762043093) (lf 3539279)) (node (lf 7748434236364146507923) (lf 1531963) (lf 1585320401323098144) (lf 136349643374616)) (node (lf 8117414157133615890572) (lf 118211393151111) (lf 1657386792259289136) (lf 119860592590926)) (node (lf 129204227498123) (lf 53331750412305) (lf 16980549869) (lf 129204227498123))) (node (node (lf 112711552868493) (lf 4094107701) (lf 51133398278171) (lf 3359083)) (node (lf 819738705199775878) (lf 1548349) (lf 128108608643271) (lf 1572928)) (node (lf 106113677861009) (lf 15638143177) (lf 2007157) (lf 126458467762266)) (node (lf 15906218155) (lf 123709085524113) (lf 1974465) (lf 15906218155)))) (node (node (node (lf 2617368583) (lf 96218677297294) (lf 1089990970819895442) (lf 3359023)) (node (lf 97316511015053) (lf 828762948696850582) (lf 53332555767837) (lf 3473789)) (node (lf 50031738707979) (lf 139100905971869) (lf 1080992019110232232) (lf 119858981978166)) (node (lf 127005338427527) (lf 1053962173263995018) (lf 942135) (lf 136355548954736))) (node (node (lf 92919001325703) (lf 97318524493969) (lf 118211661586583) (lf 3506497)) (node (lf 3422773267) (lf 106115288719513) (lf 123709890863261) (lf 85772107743256)) (node (lf 121506572230805) (lf 1745097) (lf 132507057873101) (lf 136351925076026)) (node (lf 12416524425) (lf 1504246261309063182) (lf 136905641238713) (lf 12416524425))) (node (node (lf 11476787339) (lf 133602945179827) (lf 123709622509721) (lf 3490139)) (node (lf 117108525670547) (lf 1414163272302936090) (lf 15101305041) (lf 105563585773596)) (node (lf 35736342732817) (lf 1035941177416278150) (lf 16175145137) (lf 131955220676686)) (node (lf 129205167022219) (lf 62128917192721) (lf 16980484285) (lf 129205167022219))) (node (node (lf 43431850270727) (lf 12148170901) (lf 1558295504352788506) (lf 3539307)) (node (lf 84122774184073) (lf 68723570860085) (lf 127558852821190) (lf 1835104)) (node (lf 1008911880453030032) (lf 58829979639883) (lf 13724918087124272185396) (lf 138553095848026)) (node (lf 12684992653) (lf 8855378520966094717072) (lf 3227907) (lf 12684992653)))) (node (node (node (lf 11208302727) (lf 35737416622121) (lf 16443416787) (lf 3522863)) (node (lf 114908697059465) (lf 101167352037526) (lf 123709890978005) (lf 1179664)) (node (lf 102814874558603) (lf 9298023808194401632412) (lf 1630362445917470762) (lf 131953610063926)) (node (lf 1035927981128999046) (lf 14832738507) (lf 2039929) (lf 1035927981128999046))) (node (node (lf 110512261243017) (lf 106114751766673) (lf 118211594469526) (lf 3342661)) (node (lf 12013707411) (lf 136901614297241) (lf 9298167940976811344076) (lf 105563317338136)) (node (lf 121506572181645) (lf 12027736550504451858438) (lf 130307900154029) (lf 119859653066816)) (node (lf 1400875) (lf 114363102478534) (lf 16711884985) (lf 1400875))) (node (node (lf 13624500363) (lf 102816619585683) (lf 123709622493337) (lf 3408225)) (node (lf 954862087519248530) (lf 103916399583387) (lf 1859683) (lf 126454307012636)) (node (lf 53328528744465) (lf 7047159881) (lf 134706483716307) (lf 123159664394326)) (node (lf 1053944578930204810) (lf 123709085573321) (lf 2072825) (lf 1053944578930204810))) (node (node (lf 113809185431691) (lf 16443187381) (lf 120410684874907) (lf 3457393)) (node (lf 119307280490633) (lf 68723839311917) (lf 127008761233574) (lf 1982578)) (node (lf 1482925) (lf 129206509478091) (lf 139104664576213) (lf 136354475212896)) (node (lf 1433647) (lf 1728595) (lf 3482023) (lf 1433647)))) (node (node (node (lf 13355835527) (lf 62125695688721) (lf 16443482325) (lf 3473723)) (node (lf 114910844559497) (lf 66524816023607) (lf 139103053766869) (lf 105562780467216)) (node (lf 120409073868939) (lf 1441187618913452080) (lf 129207851638955) (lf 105565599039546)) (node (lf 7046832169) (lf 15906513101) (lf 8121032793) (lf 7046832169))) (node (node (lf 1138699) (lf 8855301943827497320616) (lf 66526426882073) (lf 3359055)) (node (lf 14161207443) (lf 136901614182553) (lf 9298154428528259072156) (lf 123155503644696)) (node (lf 8117288054694580748428) (lf 127008023060679) (lf 62129454063665) (lf 131954281152576)) (node (lf 96218878664843) (lf 113813011087502) (lf 1711436585663037532) (lf 96218878664843))) (node (node (lf 112709673787531) (lf 837769598330101906) (lf 136903761928345) (lf 3539297)) (node (lf 118207768879239) (lf 103366643826842) (lf 16242229475) (lf 138548935098396)) (node (lf 106113677893785) (lf 13490512009) (lf 134156727894226) (lf 133055269191766)) (node (lf 7315365933) (lf 123709085573265) (lf 2040049) (lf 7315365933))) (node (node (lf 113811198697611) (lf 1499191) (lf 120960977551514) (lf 3309941)) (node (lf 7969714099905612644488) (lf 106115557187741) (lf 66528037642281) (lf 119858445107246)) (node (lf 100617059377319) (lf 129206375243915) (lf 1135041812513849524) (lf 133056342933606)) (node (lf 1360112928808026126) (lf 133605361361107) (lf 3244303) (lf 1360112928808026126))))) (node (node (node (node (lf 1204359) (lf 792729753094504590) (lf 133605361344659) (lf 3162407)) (node (lf 927837190414786694) (lf 101717107957911) (lf 68725718605909) (lf 3375485)) (node (lf 1269787) (lf 139100906021021) (lf 136904835915977) (lf 105565330604086)) (node (lf 127004935774343) (lf 1053962173398221003) (lf 991287) (lf 136355146301546))) (node (node (lf 84122371432583) (lf 97318524526737) (lf 119311441748167) (lf 3408193)) (node (lf 7674638256168252850316) (lf 101717107974297) (lf 139103322218709) (lf 131951059927056)) (node (lf 981886983751221386) (lf 869298094524989600) (lf 1941613) (lf 126456320278586)) (node (lf 12416589993) (lf 8707854109071898132620) (lf 16712114393) (lf 12416589993))) (node (node (lf 11476770955) (lf 11289920813158069854226) (lf 119311441764505) (lf 3359067)) (node (lf 86321931657363) (lf 33539064422427) (lf 1585320401323032608) (lf 1277980)) (node (lf 1318945) (lf 127007486173319) (lf 16175177961) (lf 123159127523406)) (node (lf 102816082649227) (lf 62127843434513) (lf 16980549853) (lf 102816082649227))) (node (node (lf 774704907479523466) (lf 7852204085) (lf 1558296054712647754) (lf 3391851)) (node (lf 963853893275631750) (lf 35738222026805) (lf 128108608643239) (lf 1687630)) (node (lf 123705863905425) (lf 15638012041) (lf 68727597867123) (lf 128657491050586)) (node (lf 12685025453) (lf 132505178546321) (lf 1843393) (lf 12685025453)))) (node (node (node (lf 4764852231) (lf 1450033) (lf 1089990970954113170) (lf 3408175)) (node (lf 114908697059469) (lf 101167352135846) (lf 68725987057741) (lf 3506557)) (node (lf 10404224881745549475850) (lf 139100905906333) (lf 1117024664621220008) (lf 123157516910646)) (node (lf 127005875298439) (lf 1053962173398212746) (lf 843863) (lf 138554572243056))) (node (node (lf 110511187370119) (lf 132503030849705) (lf 118761685926086) (lf 3522881)) (node (lf 5570256915) (lf 136902151184567) (lf 139103322218653) (lf 1245208)) (node (lf 121506572230797) (lf 1745101) (lf 132507057873069) (lf 138550948364346)) (node (lf 15637881001) (lf 1504246261309030414) (lf 136905641107641) (lf 15637881001))) (node (node (lf 13624270987) (lf 102816485367955) (lf 136903762043081) (lf 3539291)) (node (lf 99516339658901) (lf 1414162721943142426) (lf 15101304993) (lf 117658213859356)) (node (lf 53328528777233) (lf 1035945575462789254) (lf 16174948529) (lf 136353267253326)) (node (lf 837765199746654346) (lf 123709085573325) (lf 16980353213) (lf 837765199746654346))) (node (node (lf 43433863553039) (lf 16443154611) (lf 121510733439179) (lf 3375473)) (node (lf 119307280507029) (lf 68723570860077) (lf 127558852821158) (lf 1884262)) (node (lf 160532187676712) (lf 58829979607051) (lf 139104933028083) (lf 126458870415456)) (node (lf 15906349229) (lf 8855446076609906966672) (lf 3326211) (lf 15906349229)))) (node (node (node (lf 13355786375) (lf 62125695688745) (lf 14295916693) (lf 3162419)) (node (lf 97317584773263) (lf 100617260679318) (lf 123709890977997) (lf 95667175669776)) (node (lf 120407060603019) (lf 9298023808193998979228) (lf 1630362445917274154) (lf 133053121708086)) (node (lf 1384489) (lf 15906480331) (lf 8121131113) (lf 1384489))) (node (node (lf 900803498022609030) (lf 132503030833297) (lf 1777753) (lf 3211591)) (node (lf 14161191059) (lf 106115288703129) (lf 8265136760400524181660) (lf 113259898847256)) (node (lf 121508719730837) (lf 118211393167559) (lf 1135039063399416012) (lf 123158187999296)) (node (lf 58827831894059) (lf 936862535504150670) (lf 136904835801273) (lf 58827831894059))) (node (node (lf 7453250302387237781643) (lf 133603213631667) (lf 136903762026649) (lf 3473761)) (node (lf 100615582834835) (lf 102816351084699) (lf 194621209362531) (lf 128653330300956)) (node (lf 53330676293657) (lf 14027399367) (lf 134706483716275) (lf 126458199326806)) (node (lf 1417261) (lf 132505178595529) (lf 2072817) (lf 1417261))) (node (node (lf 96216999387271) (lf 12685058197) (lf 120960977617098) (lf 3482023)) (node (lf 119309428007061) (lf 68723839311901) (lf 1908841) (lf 2031736)) (node (lf 12081004712) (lf 113813212455051) (lf 139104664576181) (lf 138553498501216)) (node (lf 1360113478899417126) (lf 120410953392339) (lf 3514795) (lf 1360113478899417126)))) (node (node (node (lf 11208417415) (lf 62126769446957) (lf 14832803989) (lf 3506491)) (node (lf 114910844690577) (lf 66524279136281) (lf 121510733455517) (lf 113259361976336)) (node (lf 837755303000948874) (lf 1441187618913452064) (lf 129758144512202) (lf 113262180548666)) (node (lf 11879653543) (lf 14027432077) (lf 8121032761) (lf 11879653543))) (node (node (lf 1812062219) (lf 8855301943827497320592) (lf 66526963769417) (lf 3408207)) (node (lf 12013756563) (lf 9150449853405433594024) (lf 9298167940976408625308) (lf 126454038577176)) (node (lf 8117414157133615939732) (lf 118210990497927) (lf 1657386792527921232) (lf 133053792796736)) (node (lf 129204361732267) (lf 1712209) (lf 1711436585663037500) (lf 129204361732267))) (node (node (lf 112710479093899) (lf 1089971177462849682) (lf 9150593986187843240136) (lf 3162467)) (node (lf 118209782161559) (lf 103366643761306) (lf 16242262243) (lf 1425454)) (node (lf 123705863938201) (lf 14564335817) (lf 134156727894194) (lf 136353804124246)) (node (lf 11879686315) (lf 132505178595473) (lf 2040033) (lf 11879686315))) (node (node (lf 113811198697607) (lf 3825655859) (lf 120410617757850) (lf 3252619)) (node (lf 7969822190145161576596) (lf 103916399665309) (lf 13282196222757367775272) (lf 126455514972206)) (node (lf 96218610196615) (lf 129207314800843) (lf 1135043461982617780) (lf 136354877866086)) (node (lf 97318524510375) (lf 133604958691475) (lf 3244315) (lf 97318524510375))))) (node (node (node (node (lf 1204363) (lf 96768768688270) (lf 981902380739747986) (lf 3162411)) (node (lf 927837190347636870) (lf 101717107859607) (lf 68725718605853) (lf 3391869)) (node (lf 50031738724379) (lf 106115557138589) (lf 136904835915945) (lf 113261912113206)) (node (lf 100617059360903) (lf 981897982156300426) (lf 942183) (lf 138554169589866))) (node (node (lf 92918464454791) (lf 132503030849709) (lf 119311441748119) (lf 3440961)) (node (lf 7674638256168252850312) (lf 136901614297269) (lf 123709890928797) (lf 136349106503696)) (node (lf 1286173) (lf 178126521466952) (lf 68727060930667) (lf 128655343566906)) (node (lf 11879653513) (lf 1695823) (lf 16712114361) (lf 11879653513))) (node (node (lf 13624254603) (lf 102816619602099) (lf 123709622509769) (lf 3391835)) (node (lf 99516071190675) (lf 1414163272303001642) (lf 1585320401054597152) (lf 100066027552796)) (node (lf 35736342732825) (lf 127008023044231) (lf 16175177937) (lf 126457662455886)) (node (lf 129205167055019) (lf 62128917192781) (lf 16980549821) (lf 129205167055019))) (node (node (lf 918828892453707914) (lf 12416622771) (lf 1558296054712647706) (lf 3457387)) (node (lf 963870385950048390) (lf 35738222026781) (lf 128108608413863) (lf 1753174)) (node (lf 1008911880453062808) (lf 8560262142083443769480) (lf 68727597867093) (lf 131956025983066)) (node (lf 11879686285) (lf 132506252353681) (lf 1135043461647171776) (lf 11879686285)))) (node (node (node (lf 9597689991) (lf 35737416622125) (lf 14564368595) (lf 3457327)) (node (lf 88520417992841) (lf 101167352135830) (lf 53332555702301) (lf 3539325)) (node (lf 102814874558611) (lf 9298023808194401697964) (lf 1925227) (lf 126456051843126)) (node (lf 819750800968704134) (lf 6241755211) (lf 843831) (lf 136355683172466))) (node (node (lf 92919001391241) (lf 106114751783057) (lf 118761685926038) (lf 3178821)) (node (lf 10134659219) (lf 101717107875993) (lf 139103053717661) (lf 100065759117336)) (node (lf 121508719730843) (lf 14228750536) (lf 139104127639757) (lf 113262583201856)) (node (lf 15637749897) (lf 1504245711217672206) (lf 16712016089) (lf 15637749897))) (node (node (lf 11476885643) (lf 133603213615283) (lf 119311441666201) (lf 3318163)) (node (lf 117108525703317) (lf 103916399648939) (lf 15101272273) (lf 119857237147676)) (node (lf 53330676293661) (lf 1646665) (lf 1990771) (lf 138552290541646)) (node (lf 1053944579064430763) (lf 132505178595533) (lf 139104664395965) (lf 1053944579064430763))) (node (node (lf 9961593089371192508422) (lf 12685090997) (lf 121510733439131) (lf 3408241)) (node (lf 88520954929289) (lf 68723570860061) (lf 1044962122311188646) (lf 1917034)) (node (lf 1417385) (lf 12175256455500821782538) (lf 136905641320661) (lf 128657893703776)) (node (lf 15906218125) (lf 8855446076609906933904) (lf 3350935) (lf 15906218125)))) (node (node (node (lf 10134610055) (lf 35737416622097) (lf 14832836821) (lf 3359035)) (node (lf 114909770817679) (lf 1515577) (lf 139103322218715) (lf 100065222246416)) (node (lf 120409073885339) (lf 1581121) (lf 1630361895557480490) (lf 136351656640566)) (node (lf 3825541159) (lf 13758980237) (lf 8121131097) (lf 3825541159))) (node (node (lf 900812294115631238) (lf 106114751733905) (lf 66526963769431) (lf 3342663)) (node (lf 10403111059) (lf 136901614280857) (lf 9298167940976811344028) (lf 117657945423896)) (node (lf 121508719730829) (lf 127007486189767) (lf 1135039063399415980) (lf 126456722931776)) (node (lf 10994520702001000833034) (lf 114363102478478) (lf 1121530463204868280) (lf 10994520702001000833034))) (node (node (lf 86321394720907) (lf 133602945163411) (lf 123709622395033) (lf 3490145)) (node (lf 118207768879251) (lf 846779546229620890) (lf 133606435250403) (lf 131951865233436)) (node (lf 53330676293649) (lf 14564270279) (lf 134706483585203) (lf 128657222615126)) (node (lf 4094009387) (lf 114912858284177) (lf 2072801) (lf 4094009387))) (node (node (lf 113809185431687) (lf 16443220149) (lf 990912328639266970) (lf 3506545)) (node (lf 119309428007049) (lf 106115557187765) (lf 66528037642343) (lf 2064508)) (node (lf 1368103) (lf 129207314784459) (lf 134706483601589) (lf 128658296356966)) (node (lf 1360113478899417102) (lf 133605092925651) (lf 3547567) (lf 1360113478899417102)))) (node (node (node (lf 13355901063) (lf 62126769446953) (lf 16443416725) (lf 3522875)) (node (lf 6493974569610265067656) (lf 66524816023605) (lf 139103053766861) (lf 123154966773776)) (node (lf 981870491076804746) (lf 1441187618913386528) (lf 129758144512170) (lf 117660227125306)) (node (lf 12416524455) (lf 15906611405) (lf 8120901689) (lf 12416524455))) (node (node (lf 2885902347) (lf 8855301943827497287824) (lf 66526963769369) (lf 3457359)) (node (lf 14161240211) (lf 9150418326558640242840) (lf 1843297) (lf 128653061865496)) (node (lf 8117414157133615939724) (lf 127007083520135) (lf 1657386792527921200) (lf 136352327729216)) (node (lf 102815948431499) (lf 53331750412361) (lf 1711436585662906428) (lf 102815948431499))) (node (node (lf 95118293082253) (lf 1089973376486105234) (lf 9150593986187708924056) (lf 3342691)) (node (lf 118209782145171) (lf 846779546229620890) (lf 1892455) (lf 1490998)) (node (lf 106113677893777) (lf 15638077641) (lf 134156727763122) (lf 138552827412566)) (node (lf 12684992683) (lf 123709085556881) (lf 2040001) (lf 12684992683))) (node (node (lf 783705509597364358) (lf 3825655847) (lf 1810525) (lf 3424633)) (node (lf 7969822186296669536392) (lf 139100906021045) (lf 136905372803303) (lf 131953073193006)) (node (lf 127005338443943) (lf 120410416439435) (lf 991347) (lf 138553901154406)) (node (lf 97318524510351) (lf 133605361377491) (lf 3178789) (lf 97318524510351))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1be23c9c3ff0859 0x1a6a37cc21b0442 0x1a5637c86950432 0x10ba37cc3c10751) (w 0xcba3cac28f0aae 0xee41b9879786ba 0xd541db47998776 0x16343ae479b8776)) (q (w 0x100c06d80088f3b 0xcbc19a842d0862 0x1c5a3cfc38106e6 0x1bb23d0c77d0b1e) (w 0x1e863d087a38b02 0xd0406e87a58ba6 0xdcc28e8553085e 0x170c2b98335065e))) (q (q (w 0x1c07147a7886a 0x1eae34886228f53 0x1e2c3b8843f0d81 0x10fc2c086bc8d83) (w 0x16043b946bd8dea 0x1af635e87ad8eda 0xb6a3d7c5d30bae 0xf441db47b1816e)) (q (w 0x18b23dac0790f67 0x10fc356462d8bee 0x1e9c3d747b78dea 0x13cc35e47a78682) (w 0xe043cf8009003a 0x10c420185530a3a 0x174c21a87a7085a 0x1af62b985c30bae)))) (q (q (q (w 0x154c216835d08bd 0x175c2e9851d0766 0x13aa3d3c5730b86 0x100c00447af89ae) (w 0x10b421880170f73 0x1eee1af83630772 0x14823dec5d70dd5 0xcbc00483730096)) (q (w 0x113c3cc80d701b6 0xcba3dfc42d0866 0xdcc3cf87c1889e 0x170c3df85530a3a) (w 0x1a44305479f8ae6 0x168c27b86fc8f7f 0x17c4305867f03ee 0xc8431186270bf2))) (q (q (w 0x1bd435681550542 0x1f403b86f10d2a 0x189e2b1879900d2 0x1a4c27b82210a85) (w 0x168a338c6710dda 0x1bb435684f70542 0x1bd433885f10cfe 0xd9c1de83d70de2)) (q (w 0x2431384310022 0x17542e985630806 0x13ac3de86bd0bb2 0x15cc1b9832f0f76) (w 0x6cc3cf87a70702 0x222d1c5c30a3e 0x1e6405c85f1802e 0x168c21684330ac2))))) (q (q (q (q (w 0x1e7c3d383810ae6 0x189e2c086f48b47 0x168c26b86718dda 0x1a4430b45a38ba6) (w 0x1de41e586a08c2f 0x1bc41e586928cff 0x18c432786008d43 0x19c235ec32702da)) (q (w 0x168c1a086fd8ba6 0x1e6612b80088b47 0x1b9a305c7ab0c15 0xdf423a45a38b46) (w 0x1e9e14b828e8f3f 0x14323ddc35f0a19 0x168c37747c38346 0x1f1600b83b88b47))) (q (q (w 0xee43e3c3910f2d 0x1f2e348866c8f93 0x1f361e883d7065d 0xa3a3e7c3a5065d) (w 0xa523e8c0d504ae 0x1f4e12b856109d2 0xd323eac375065d 0x1bd23ebc3bb0f36)) (q (w 0x1f6e2e987d98b06 0x82a3eec5d30de9 0x95414747df838e 0x1f8e3df866c8fc3) (w 0x168a3f2c25505b1 0x86419045a38fb6 0x1f9e17386d68fb7 0x1fa636e81c70dc1)))) (q (q (q (w 0x168e2ec85a30dc5 0x1d523f5c0db0861 0x1df23f6c5810b06 0x1c5a3cec7ed0f3a) (w 0x1c223f6c5830b22 0x1fb63f6875d0b0a 0xa323e4c7c90775 0x1fbe0c184f1035a)) (q (w 0x1b843f8c1b503ed 0x62c27847f38dba 0x1fde12c80088feb 0x9142ff86810c29) (w 0xba418d424582da 0x1fe6139857c8c2b 0x8640fa860b0c29 0x15a417585bc8ff7))) (q (q (w 0x85427d853e8ffb 0x1ffe0098038842b 0x20061aa835d0861 0x188a401c26704b5) (w 0x103c3e348058c2e 0x201e0c484ec8f8f 0x202634386890ca5 0x195a405c2af01f1)) (q (w 0x203e315880d8cb2 0x19d431f4811898a 0x184432c86408c7f 0x1a1c34486248c83) (w 0x44408a80089027 0x43c0898008902b 0x20663488644902f 0x17d430e481b8ca2)))))) (q (q (q (q (q (w 0x206434245f58c96 0x207e408831e903b 0xeca410c3d3065d 0x125441048238682) (w 0x12a4252832e9043 0x20960da86ee894b 0x209e24f837108f5 0x223e0c4450f81)) (q (w 0x20ae1c18829880a 0x18a40fc85f30c1d 0x48c00381208c1f 0x48e1e6832e8243) (w 0x20b62a185f70cf1 0x20be3a685850e0d 0x1cc639885910e09 0x20c636f85910dcd))) (q (q (w 0x81a419c5f70c25 0x164438c48358376 0x20e60c48294906f 0x1a1a41dc49f065d) (w 0xa6c3b946878d12 0x1dca41ec70d0e6a 0x5d241fc7530b06 0x160c39548418446)) (q (w 0x1f64373471f8e3e 0x112c22c87ec9087 0x211e2c286f4908b 0x17bc30148498dbe) (w 0x8a442045ef82da 0xb6c02782d88c07 0x7e43df86509083 0x2136407831e9097)))) (q (q (q (w 0x10ba427c1c50011 0x71c29048518802 0x1c142c2873e90a7 0x1c342c2877290ab) (w 0x21661bf800890af 0x2242dc56d0ab9 0x135c28f485d809e 0x2186307831e90bf)) (q (w 0x1944431c6910c75 0x191a433c3ad10cb 0x135c2b046478d12 0x21ae19a83b890d3) (w 0x21b60bf850309e1 0x9d420e813501a5 0xecc026807e90df 0xdfc23a48718772))) (q (q (w 0x21d60c484f090e7 0x14c43bc1890415 0x1ec1dc83b7069a 0xba417386da90f3) (w 0x21f613580d290f7 0x81a43fc4a10275 0x220e03d8881838a 0x1114442c3f9085d)) (q (w 0x16342c3875a910f 0x354129828e9113 0x22362f986729117 0x223e028852109b9) (w 0x1b443ba84870ec1 0x77c0f685209123 0x22561cd85389127 0x225e195832d07e1))))) (q (q (q (q (w 0xee2348c6910cc5 0x6d41654899868a 0x85c190489b85de 0x227e3f1853e913b) (w 0x2286022804b013d 0xaf2331c7ab0cc5 0xc723d5c16f02e6 0x1cc00448a39026)) (q (w 0x1a12453c077114b 0x6b41b348a98d22 0x99c13782da9157 0x22be0ee8174915b) (w 0x22c618e88050591 0x742459c1a502e9 0x22d616d82e103be 0x22de37b85650de9))) (q (q (w 0x22e60fb860b063d 0xee245dc6870cdd 0x7740e948bd803e 0x2306344860c917f) (w 0x22fc10446198c32 0x104425e48bf8416 0xa6414d86c29187 0x201640282ca918b)) (q (w 0x1c0639581b50e01 0x1bc2463c20b0db9 0xf5419748c98a4e 0x233605b80089197) (w 0x1a122fbc5f70c3d 0x144291461f8c2e 0xdf41dd48cf809e 0x12c026852291a3)))) (q (q (q (w 0x18ee3e5863a91a7 0x17ce33985f30c51 0x11d4339c49b1075 0x20ee08c84788f97) (w 0x186c46ac6750ccd 0x81a46cc51711af 0x81a46dc1df03ca 0x6d428a48dd833a)) (q (w 0x145446b82ca91bf 0x1a26344866491af 0x1992470c7e303ed 0x1a0431c46659182) (w 0xdbe193836f0c5e 0x6c2317c4931041 0x1a9231cc35b06b2 0x86437fc6ff042e))) (q (q (w 0x1a5437f482183e6 0x230629385c08dff 0xcba471c29d0e7d 0x10cc21783350882) (w 0x111c19a843091cb 0x23a613982c091cf 0x1502475c3ff08f9 0x227c0fc48ed8a4e)) (q (w 0x23be1a083ba913f 0xcba478c335065d 0xbbc36548f3892a 0x74010843291eb) (w 0x23e620b832e91ef 0x23ee1cc8801085e 0x90247ec3350765 0x1f1c21848ff82e6))))))) (q (q (q (q (q (q (w 0x1104223832e8f8f 0x240e1a184329203 0xcba482c16f0581 0x124c47949078822) (w 0x8fc0b7823c9213 0x48e1e98122847b 0x64211fc82d0c25 0x20b61478613833e)) (q (w 0x1a142e0490b852a 0x9dc2be45f98bf2 0xa52487c5cf121b 0x954170491184aa) (w 0x24561ab83489227 0x12e2426c84d0985 0x131a25bc4b7065a 0x196433b44b98796))) (q (q (w 0x245e1ff842e8cef 0x156a3f5c7c10fd5 0xdf41d949198836 0xe641d080a29237) (w 0x37c0708008923b 0x248620c857c923f 0x248e23e839308f1 0x136a492c2550ac1)) (q (w 0x924147492789d2 0xd7c1aa84f09253 0x11d402883889257 0xbd418e492d88f2) (w 0x11942fc8644925f 0x10ac21484208bf3 0xeac43284c08c8b 0x149c28849318782)))) (q (q (q (w 0x541ad80389267 0x115c229832e926b 0x199c33a864888a7 0x115e1b5851708ca) (w 0x5fc00481bb02e9 0x9dc16c46678316 0x174c3b9467584da 0x3c01c49378eea)) (q (w 0x10ca49cc0a9014a 0x1204234493b8682 0x237646e820a927b 0x24fe2f285d70629) (w 0x25061dc801910e1 0x250e0288049076d 0x2516233881b0985 0x14fa32bc6770cad))) (q (q (w 0x9542ae4677843e 0x13ee27d8676928f 0x19de0ba85310af9 0x244a4a4c05700a9) (w 0x140c276494b8396 0xefe1df84c6929b 0xa4a4a7c1e30399 0xc9a4a8c181055e)) (q (w 0x9407c46338c66 0x14e40c2894c92a7 0x204c2e0494d82ea 0x14e40f1852292ab) (w 0x25660e587f692af 0x224adc61f0b81 0x18b4497495d8702 0x7c217492f8cb6))))) (q (q (q (q (w 0x6c1d9495f885a 0xbbc1644961876e 0x14f432b84c092c7 0x257c1a5842c92cb) (w 0xecc4b0834c92cf 0x25ae1e0854092d3 0x6424b6c9590399 0xa34147896f803a)) (q (w 0xa3c0b8896e92e3 0x256c163496f851a 0xac40ba495b85d2 0x25d6154828c92e7) (w 0x13b24bbc0bb051d 0x25ee28389798306 0x25f62b8824b0ab9 0x25fe29e88bb0b75))) (q (q (w 0x13ac27680210691 0x260e1a284f29303 0x1f0e27587c309e5 0xee24c2c4f50a79) (w 0x16b414749878032 0xddc24a84748b5b 0x262e0d1850a9313 0x26362b8824b0abd)) (q (w 0x15f2193c631064d 0x18c62ad856104da 0x25be3fc896f0af9 0x192a433c867098d) (w 0x46c23e464b8cb2 0x108606784208cb3 0x130a4c7c44112cd 0x14c1c3492f925e)))) (q (q (q (w 0xeea4c8c51f0a3a 0x2e400449938a36 0x265e1a0842c932b 0xe1a4ccc2990641) (w 0x6843ff499b80a2 0x21f6059887c8fff 0x243a37fc3170dfd 0x35c443490f8836)) (q (w 0x254606c8950910f 0x22f6c5ed0001 0x17ac00045e98bd2 0x17ae2ff816c8003) (w 0x19720b6c60102d9 0x1a0430245ff8d02 0x181634086068c03 0x22f4c6830bd1))) (q (q (w 0x193c19340018cfa 0x181e3108608864f 0x21e22f6c6210bd9 0x13c44746098006) (w 0x193e13c81748c43 0x258a32ec18d04b5 0xa14401467d820e 0x1a0e00c82948d03)) (q (w 0xc72401c1e502e9 0x13c0e8487985ce 0x1405d890a911f 0x1c05f88b492c7) (w 0xb161628514933b 0x11ea4cfc5f30a81 0x104448c49a186f2 0x157420985609233)))))) (q (q (q (q (q (w 0xecc026838a9347 0x207423449a58772 0xbbc24381070b82 0xba42f9831e934f) (w 0x26ae05d84069353 0x7424d6c1ad0a19 0x267c18f49af8096 0x26c61f9855e933f)) (q (w 0x223d3c2430f4d 0x100c21949b3831a 0x26de1a38432936b 0x17e24dcc62d0639) (w 0x14e24ddc52706d6 0x6400449bd83c6 0xc1e1838174937f 0x19f24e0c5270a79))) (q (q (w 0x17cc2a1467d8bee 0x3044b149c38642 0x4fc05880d092c7 0x6c21949c58286) (w 0x27260a7884c938f 0xcca4e5c36b08c9 0x20342604333801a 0x342f68636939b)) (q (w 0x12bc258832e8bdb 0x15cc1fb84208c6f 0x8e411a81748843 0x274629385ba939f) (w 0x119419883f30859 0x2ec20549d38df2 0x13aa4eac431085a 0xccc1d449d78676)))) (q (q (q (w 0x159c2dd43338756 0x276e26b851c93b3 0x27762b983f70ab5 0x15724efc0dd0861) (w 0xc2c0ba49e18aea 0x27961cb80a093c7 0x19824dbc0e1136d 0xcec21646618bde)) (q (w 0x27a640484c293cf 0x203c26149eb8b7e 0x18c24f7c31d13db 0xe0c23d49f19232) (w 0xbc0d849f38236 0x13cc1ac84ec93eb 0x272617389c893ef 0x135c4ed83931321))) (q (q (w 0x27ee1a3843093f3 0xb8416e826904b9 0x27f608982dc84bb 0x35c00449ff8396) (w 0x3140614a0181b6 0xe1c00384069407 0x2676060899c940b 0x2752294c5290a79)) (q (w 0xa32503c32b0676 0x12741974a0984aa 0xe7c4de4a0b8942 0x10c24dec51d0a46) (w 0x18ec2a04a0d867a 0x131440485c0941f 0x63a404c49105de 0x284627684eb0042))))) (q (q (q (q (w 0xa54149826704bd 0xcec22684309427 0x285e295851c942b 0x28662268443065d) (w 0x275a50dc50509d5 0x3844fd49d78a0a 0x116c22a832e943b 0x105c1cc8796943f)) (q (w 0x28860f288b28f2f 0xcba511c2bb02e9 0xba418e4a258a5e 0x28a60888478944f) (w 0x6da515c2e9063d 0x13aa302c5eb0c0a 0x94c14a4a2d89ea 0x28c613b857a945f))) (q (q (w 0x150a519c02f0201 0xc340ba49a99352 0xba4426430b8616 0x28de1238174946b) (w 0x16fa2d6c5ad0ab9 0x10142b048a39146 0xf0429389649473 0x218c40c89d292cb)) (q (w 0x26e617189b893a7 0x28ee1cf839508e9 0xcba183c309060d 0x95416d4a3d8732) (w 0x29061e089c0947f 0x290e2b8824f0abd 0x25c2522c05f013d 0x17fc2f54a4784aa)))) (q (q (q (w 0x292e1a084ea9493 0xcba3cfc40f0f3d 0x1f142184a4d86e6 0x9dc16d47c58686) (w 0x288e15b8a22949f 0x2752528ca0b08f5 0xeda529c32b066a 0x29561c085230096)) (q (w 0x285a3cfc4170f3d 0x3240614a1786e6 0x295e19584b48193 0x296610e821f0bdd) (w 0x16da122c2610489 0xff41974261884e 0xc9c33d856a94b7 0x19ee1c988f88ad7))) (q (q (w 0x10ba52ec381076d 0x156a52fc40301be 0x298e1fb8a618ade 0x2996202811908f9) (w 0xeca3d9c3730f65 0xf3c4654a6786e6 0xf561ea88fc879f 0x241a465c25905c1)) (q (w 0x195c26348fd8726 0x29a627f8a4a920f 0x260a535c3450775 0x10145144a6d831a) (w 0x29c61a284f094df 0x103c2054a73831a 0x10c405d899694eb 0x2dc49d4a778682)))))))) (q (q (q (q (q (q (q (w 0xd8c3e14a79817e 0xcdc50d4a7b89d6 0x29f632b85429437 0xb6a25cc3cb0972) (w 0x17d41654a7f8fee 0x2a0619a842c8beb 0x90c1464a8387fe 0x2a1e17b8174950b)) (q (w 0x2a261b181a90a19 0x22545c4d70f85 0x10c2546c01d0176 0x120451a4a8f8686) (w 0x1fb41a087a0946b 0x2a4e0e282dc9523 0x24ba54ac44b0861 0x1244426492f8922))) (q (q (w 0xa8438b4a9785ea 0x10d419888669533 0xb82433c42f0866 0x20445154a9b838e) (w 0x135c2914a9d8902 0x2a8617a8718953f 0x2a8e1dd83d10715 0xd0c218840f0f91)) (q (w 0x25545154aa59206 0x2a9e2f988ec92ab 0x27ba554c07b076d 0x5d2555c43f0542) (w 0x2abe1808aad85fa 0xbc418e82650b7d 0x83c10985ea9563 0xba44028a2a9567)))) (q (q (q (w 0x12ac253832e956b 0x1ed61b987b4956f 0x2ae616e826905c1 0x12ac2548aa10d8d) (w 0x2a8608b82dc8953 0x156a516c4d31459 0x82255dc419081e 0x71c16e4abd80ea)) (q (w 0x2b0603d83ba957f 0x82a561c40f080d 0x82a562c8dd0326 0x105c4794ac78042) (w 0x11ec05f847491e7 0x2b2e0bf84ec9593 0xe2a4d5c40f1355 0x206c2324acd8722))) (q (q (w 0xe541c34acf8986 0xeaa568c5230a3e 0x96416d4ad390ca 0x2940d3893495ab) (w 0x2c40a14ad78142 0x135c4ab4ad9827e 0x15c42ae495793b6 0x16842dd4adb849e)) (q (w 0x2b760bf82028b43 0xb62543c2f9150d 0xcba56fc2dd017a 0x1240044ae1866e) (w 0x114435d4ae3816e 0x1b7241ec299107a 0x17543784ae5917e 0x2ba618f86e295cf))))) (q (q (q (q (w 0x23020a6c14d0d89 0x226e177889b0c3e 0x2bae1a180770769 0x2bb61a180770771) (w 0x11e2577c67308f1 0x1bca578c32f082e 0x12423b4af38ac2 0xdfc1d983bb0f2e)) (q (w 0x2bde17a88a295eb 0x2257cc2090db9 0x295257dc07b00fa 0x23342174afd8736) (w 0x10b45468430919b 0x7e611f81f895ff 0x8fe47681b511c1 0xc52402c805063d))) (q (q (w 0x2c060f288e184d2 0x28f253aca750861 0x28f623e847b0822 0x15842ad826d04b5) (w 0x2b3656683b89607 0xd2a3e3c7c70771 0x2c16219842f06ae 0x1582583c3ff0ac1)) (q (w 0x2c261ff855b04da 0xffc584825b0ac1 0x2bc64918af09617 0x2a9e1108aa71455) (w 0x2b12586c1890525 0xee41db834100a6 0x13cc0d1818e961f 0x55435c4b1189d6)))) (q (q (q (w 0x20f641e870c9627 0xd0c481840f0861 0x2c5e1cf8538962b 0x147230cc619058d) (w 0x14524a7c523129e 0xd8c27846658cca 0x2c6e1a084f29633 0xeec1db83551479)) (q (w 0x2c7e19d832e963b 0xa3a590c3411621 0x6440b8819f04be 0xe641f84b239426) (w 0x266610c8998964b 0xd0447787c71275 0x182e30581f48f8f 0x16da2e7c5cf1461))) (q (q (w 0xc74371450b8a16 0x2c9e0f685389463 0x13ca594c61903f5 0x2bc2595c0190036) (w 0x2bc6219842f0676 0x22e2596c33b0861 0x7c2794b2f85c6 0x1024208847a9663)) (q (w 0x5dc5424b338cb2 0x20cc2fb81f5058e 0x10262088408950b 0x2bba59ac0bb0abd) (w 0xd3259bc32f07f6 0x15b44a34b3986ae 0x147c1ca85229677 0x2cf60368692872b)))))) (q (q (q (q (q (w 0x8643714b3f8dca 0x2d0e1e285429683 0x2b4e1e08ad3098d 0x2d1637484810ded) (w 0x1d425a3c52d0a3d 0xeaa3a8c70b0b22 0x53c3624b498782 0x266a5a6c6e31697)) (q (w 0xb541ca852308e6 0x147c59382dc9337 0x156c4cd8b27872a 0x1be24cdc5d30aba) (w 0x147c1b48525141e 0x26fa507c3c10a46 0x26fe10382030092 0x6e45a7c2dd15be))) (q (q (w 0x102a5a9c17516a3 0x5d25aac46f0822 0x36414a4b578372 0x268c3fc4b59830e) (w 0x27dc1a44b5b8aba 0xd941ad84f096bb 0x2d8626b84f296bf 0xb625b1c4d709d9)) (q (w 0x67c1014b6584de 0x10442034b67834a 0xb601680fa96d3 0xb725b5c5310a3d) (w 0x2d925b6c1b911b6 0xf2c3a54b6584ce 0x120c36d4b6f8786 0x218c1d546db8902)))) (q (q (q (w 0x17bc32f84d496e3 0xea61b583a896e7 0xe22582c4031609 0xa525bac47d1246) (w 0xa8c0ba4b77830e 0x12443b54b798552 0x19a36dc6db0d9e 0x2dee04f80a7073a)) (q (w 0x2b425bec04d11d5 0x71c2914ad1838e 0x26c62b189b096ff 0x12ea5c0cb6702e9) (w 0x22425c1c3290656 0x30416d46db8db6 0x2e1608c847d1123 0x157a5c3c4d30a25))) (q (q (w 0x38a5c4cad5017e 0x2af25c5c42f12be 0x240ba817d82fa 0x225c6c1b9038a) (w 0x81c5c7c07500e2 0xf8c1974b8d971a 0x741044b9187be 0x78c0ba4b93802e)) (q (w 0x2e5e1138174972b 0x7a45a84b99845a 0x45423d4b9b83da 0x1b145cfc383173b) (w 0x11fc24084910dd2 0x147c029851c9743 0xfb419483ee9747 0xfbe15986de87db))))) (q (q (q (q (w 0x2e9637388430b22 0x74a5d3c3c10989 0x2d9c5d4c2090096 0x2eae0d2819f02de) (w 0x2a825d6c03101f5 0x14408e4aa1860a 0x2ebe2ad86f2823b 0x11a25d8c36b0dd1)) (q (w 0xf941974bb386d6 0x2ed627f86ec87cb 0xd2a5dbc11708f1 0x2ee620589d5000a) (w 0x6b45ddc3630a19 0xf41654bbd8b6a 0x6d43df861703ee 0x2f060da8512977f))) (q (q (w 0x2f0e1b183570f5d 0x5fc12d8007129d 0x25640ba8bc58306 0x135c2ad85610ae2) (w 0x8640a28b2e978f 0x1b7405480bf15aa 0x1a403f8009129e 0x1b8c0ce817f0342)) (q (w 0xe6c1d183b714aa 0x1bc44ed85df09da 0x5d450b83730a0e 0x135c2b78571065e) (w 0x276c26b8afc942f 0x25ec0ba4a558702 0x29542e9895695fb 0x176c06080090702)))) (q (q (q (w 0xd1426b8a170aba 0x296a50bc1b3066e 0x70c4ed800906e6 0xcdc1a28a1703c6) (w 0xcbc1fe8008942f 0x285c29183950702 0x285e19b834509ae 0x5d452ac50709d9)) (q (w 0xdcc4ed8533178e 0x15bc2b8832f072a 0xd1426b8a170ab6 0x2f142764a17866e) (w 0x78c4ac81750a06 0x135c4ed852312ae 0x7b40a086c494b7 0x149429c89a703de))) (q (q (w 0x285c4214bc58dee 0x95c4244a178682 0x2f2e0d682929793 0x2f2400483471085) (w 0x142034bc980a6 0xd1c3dc4bcd8692 0xcbc1bb8bcc8f73 0xcfc4148990979b)) (q (w 0x268c3dc8bcd0652 0x14640298bc90ac2 0x2812414ca1709ae 0x864507482b9056) (w 0x18c2502c6eb0dc6 0xcfc415855b0b86 0x147c50b832b0676 0x170e26b8829072a))))))) (q (q (q (q (q (q (w 0x2f405c8af10691 0x2d1c2864a0f800a 0xd1c4a6898102de 0x15dc2b98a0f0012) (w 0x285c1c183fb0ab6 0x170c19789a30a3e 0x15ce26b8829072a 0x1b845cd82551421)) (q (w 0x5d45a3850d178a 0xcbc4d189190a3e 0x21224a6c4d7072a 0x14e428184ed0306) (w 0x15dc20f894d02de 0xd241fb89dd0ab6 0x1ba41c3800300a2 0xe542e1832f0ae6))) (q (q (w 0x135c1b488290a3e 0x15dc52d4573942e 0x268c1fb89dd0ab6 0x1e522e1c4d7065a) (w 0x2844125855d16b6 0x13b23cac1710a1a 0x157412d81831796 0x10943ca857d02ea)) (q (w 0x14ac29786310856 0x72c1a485c3065e 0x285c00180070392 0x15cc29189db03c6) (w 0x2894318479589ae 0x135c1a387b90b86 0x1e54421857313b6 0x2cfc10680a28ae7)))) (q (q (q (w 0x1baa0fdc1fb03ea 0xf0c37885c38bc2 0x1a4c59e83ad078a 0xcec42147958146) (w 0x176c4ab45738ae6 0x285c194833f1056 0x2e52414c5730ade 0x26041ca89db0a0e)) (q (w 0x1ee4414832f179a 0x15c42b78a1709ae 0x845e348298ae6 0x78c0ba850709da) (w 0x25362b984d713b6 0x13b4010817f12d9 0x15cc26b81750a0e 0x2844010879892db))) (q (q (w 0x19f4321479989da 0x1bac0a086f90d8a 0x242ee80bd0166 0x19f612186e50662) (w 0x1400f829304b5 0x1e6427385ab0cfa 0x77c0e081bd0dc2 0x176c378896d02de)) (q (w 0xddc1c983970dd2 0xcbc1ca894d06d2 0x15cc2b8856f142e 0x1b7a33ec4d70ac2) (w 0x2412b87998b22 0x19f419d833f0dce 0x1bdc26b88290ac2 0x157412587988cfb))))) (q (q (q (q (w 0x16c4149482989ae 0x1574060825b129b 0x25b626b89810ab6 0x5d44b681c11335) (w 0x260428384ff1052 0x2419f8021003e 0x15743dc80c10dce 0x285c26b867d0ab6)) (q (w 0x177c502467d8ae6 0xcc410386dd0bba 0x147c0f488d30dca 0x19f40e18b470de2) (w 0x285c26b85730ba6 0x25644ad86e08f73 0x14941ca8ba10366 0x2e8c29c86eb0dc6))) (q (q (w 0x1ee42ed85dd0bbe 0xc37b84d70486 0x1ee62b985d30cfa 0x6843ca864103f5) (w 0x5d444a86dd033a 0x6cc0f181c9008a 0x20aa0fdc1770dca 0x148c1ca832f0676)) (q (w 0x174c33e8003142e 0x1ee44d185610ae6 0xcc40fd479589ae 0x14c4ed88d3142e) (w 0x70c0ba850709da 0x15c42e9867d0f2a 0x135c2b987b90aba 0xcba0fdc5730bb6)))) (q (q (q (w 0x255a280c52b0a02 0x15d4280850d0652 0x15744d185710a57 0x276c58881750496) (w 0xc02981c90386 0x1ebc26b84f30346 0x62c004457383f6 0x156c2ae81cd0182)) (q (w 0x73233ec57115b6 0x30412780090316 0x14aa0e6c55b0aba 0x5d433e81cd0aee) (w 0x13cc0d181e30a32 0x15cc0fd87af09ae 0x2a3414788488a33 0x9b413985750c62))) (q (q (w 0x5cc33e81cd0aee 0x15cc0fd84d709e6 0x16ac1478b10839b 0x155c203857d000a) (w 0x7340ba81bd0826 0x13cc54687af0346 0x14ae2b984d703f6 0x3042d5c65d0011)) (q (w 0xddc57f852a8cbb 0x15f428285a9065e 0x15cc32e855d1346 0x16e40e0851913b6) (w 0x13cc0d181cd02ea 0x14ae0fd87af09ae 0x16ac00282571621 0x168c4c845a989e6)))))) (q (q (q (q (q (w 0x1464287850d0652 0x157429586f70ada 0x6f42d48561080a 0x7340ba81c10ae6) (w 0x1ebc26b84f30346 0xf2c3de451983f6 0x7d43df866d0a86 0x2cac05186930436)) (q (w 0x14641af83650012 0x15b42ea86f10a1a 0x15742b0852b0dee 0x6f40e086dd0b52) (w 0x7340ba81dd03c2 0x5dc27a81b30ae6 0x1ebc26b84f30346 0x92c42441cd83f6))) (q (q (w 0x14c40ba85750aba 0x1ebc27981a30ba6 0x135c0e6851f03f6 0x6245cd825a83c3) (w 0x86c44f425b82e6 0xe040518693167e 0x1ebc27a85a911a6 0x148c0fd84f302ee)) (q (w 0x135c0e6851f0a4a 0x95442445198dba 0x157412d85190a57 0xcac1af83650afa) (w 0x1ebc27981a30a1a 0x7a40b986f103f6 0x7841ca853903de 0xd9626b81cd0a3e)))) (q (q (q (w 0x14141978a631061 0x7341ca81fb0f5e 0x1445e2451989ae 0x146412a86e10b52) (w 0x96c1fd84150dd2 0x15bc48c89a30ab6 0x5cc1b28505065e 0x7ec27987af0a72)) (q (w 0x148c1b483950a3e 0x15140f084d7039a 0x73428f81fb0f5e 0x9444d141e189ae) (w 0x68c5a3850102ea 0x147c0fd87af09e6 0x96e0f084d7039a 0xd96195856f1515))) (q (q (w 0xd943188505065d 0x9442ad81750a62 0x1ebc27981a30182 0x7341ca851f03f6) (w 0x78612d81e109ae 0x19dc0b985750a71 0x15744d1832f0a0a 0x147c1ca825b03c2)) (q (w 0x1ebc27981a3039a 0x4920e6c4d703f6 0xdf41db41e180a2 0xf6c03c83b683f7) (w 0xc440b9831284b7 0x10dc21d86ba8623 0x1b0c21c87728627 0x10fc35b43138626))))) (q (q (q (q (w 0xcb41f543658ea6 0xd943ae45018656 0x37c00443138626 0x146626c856086cb) (w 0x97a298c04b0405 0x1516149828d0172 0x2c3a2b6c361006d 0x14c4104457380f6)) (q (w 0x21242c78bb48a63 0x73437945a98dbe 0x15fc32ec6ed0b57 0x68c10446778b02) (w 0xe2c3cd467d8352 0x5fc0ba46b78652 0xd6c01b46bb89b2 0x1a4c0ab86ea8ea7))) (q (q (w 0x1c4c1e087068f2b 0x1ee602380668f5f 0x207e173814f103d 0x26aa414c44711e5) (w 0x106c2e7482b884e 0x227e05f8b548b9f 0x2dda479c7950dc5 0x1114210495981c2)) (q (w 0x20f618b883c8843 0x2a5a2b9c0030ae5 0xc042495b829e 0x12bc21040838106) (w 0x10862268a52810b 0x2aaa4b6c2591711 0x11c41c5498182aa 0x15f42ae499b80a2)))) (q (q (q (w 0x5c4e349ab9346 0x28160c38a12938f 0x130a35ec1db0d79 0xdac4d34a0f901a) (w 0x28461888278934f 0x285e32986871181 0x1432512c04f137d 0x1baa529c4ed13ee)) (q (w 0x19cc4d04a5b8bca 0x156426d49a1966e 0x2a5e1b586ee9517 0x1d1227ec66109f9) (w 0x22330c69f078a 0x924146469f80f6 0x2bc62ef86f49557 0x14e2587c24b09b9))) (q (q (w 0x13ca1cac51f072a 0xe043eb4b3796ba 0xdac28b4b3d8006 0x2d560e38b4e8a2f) (w 0xa3a5aec0b7023d 0x9545ad4b7781ba 0x26ac0c184d89713 0x2e8e12a8a091743)) (q (w 0x28225dac4ab1201 0x15ea5e2ca47033a 0x224441d4bc78826 0x14408f48918232) (w 0x29aa5e4cadf05ba 0x214c3884a6b80fa 0x1bca5e5c5250a4e 0x62c26d4bcd849e))))))))) (q (q (q (q (q (q (q (q (w 0x2f461ff855a979f 0x2e9a5e9c3ff12bd 0x45c23d4a17942e 0x2f5e4a182e097ab) (w 0x14825ecc55f0de5 0x22ec4764bdb962e 0xc0451b48bb9182 0x82a5eec2e105ba)) (q (w 0x1f943794bdf80ea 0x2f8e05b82e097c3 0xa3a5f2cb890de5 0x2f9e12a8a09003a) (w 0x740c08a37051d 0x2fa632b88ec946f 0x1bda5f5c5db0de1 0x1d40044bed8ba6))) (q (q (w 0x2b8e00b8ae297df 0x10bc219835711f1 0x2fc640b86c491f3 0x13c21b2c95906c9) (w 0x2fd626c8bf3868e 0xa4a238c4711791 0x15ea5e4c019002e 0x236a2bdc255048e)) (q (w 0x2fde16c82e10092 0x1ab25fcc18302e9 0x7a428f4bfb81ba 0x86c3494bfd872a) (w 0x2412982da97ff 0x300e06f828e9803 0xeda602c1890519 0x189a603c04b00a6)))) (q (q (q (w 0x302637686278bbe 0xbe417b81750306 0x119c4d885be9817 0xaa4605828c9363) (w 0xbde17c82f702ea 0x177c605c57f0de9 0xbdc12a8c0d8de6 0x303e08c89be85ef)) (q (w 0x1b7c608c58f0dd9 0x1bcc0e686ee9827 0x305e2ef8848982b 0x2d945c042f785ee) (w 0x25ce15389729703 0x23aa527ca4f128d 0x157a60cc04f00a6 0x6e456f499d933a))) (q (q (w 0x6d433287f09837 0x1fc60da88d68ccb 0x235e3a2836b0ec1 0x307600481930a61) (w 0x1b1260fc5310011 0x19041d54c21820e 0x20940fa4c2383ee 0x248c47c8478904b)) (q (w 0xd8c3c94c2587fe 0xd743c94c2786b2 0x85c18f4c2986aa 0x148c54582e09857) (w 0x2a2e32c811b0396 0x22ca616c24f13c1 0x7045b54c2f8372 0xb8428d892496d7))))) (q (q (q (q (w 0x30c608c8a65080a 0x30ce5c485a7128d 0x1f7a61ac1c10fc9 0x30de1ff89c711ee) (w 0xa3a61cc219063d 0x2cd261dc257166a 0xe8c29c4b35932a 0x4e403084b28747)) (q (w 0x24c01b4c3d827a 0x1a5439d409386c2 0x69411d48219042 0x31062938bc0987f) (w 0x29405081a70475 0xbe40df87e49887 0x311e12a855e988b 0x2412624c0b9085d))) (q (q (w 0x17d4234490582e6 0x7bc0f480a488d3 0x312e23f813e8beb 0x1af2626c489064d) (w 0x1af62a1853f078e 0x28e21e3c3c70a51 0x13c33a452984b2 0x8941158174989f)) (q (w 0x2a340e5867498a3 0x24943f08a091356 0x19d65c4894704aa 0x31321dfc43d077d) (w 0x18640fa443d891a 0x313606c82928c33 0x153c2a24c53831a 0x15942b48b7298ab)))) (q (q (q (w 0x15a60c589828acb 0x2c340c48b93183d 0x7dc00581789307 0x93416d417983ea) (w 0xd4c2634b73821e 0xa3262bc3c90a7a 0x260e4c18b0d0172 0x62452981a9035a)) (q (w 0x16842604c59900e 0xdba62dc43d0b43 0x120424684890782 0x12260e28bf686df) (w 0x23044768c5706dd 0x18ac343888d101a 0x149c18f86250c52 0x1236087800886df))) (q (q (w 0x5e25fbc7f705b6 0x5d20bcc5eb0c02 0x101441d45eb855e 0x20ee03b88988c03) (w 0x220262bc1c9040d 0x1c441a488180e2 0x317624084c4906b 0x276262fc07b040d)) (q (w 0xf1c1e48327087a 0xc9e342866d0a7a 0xc9c29d84f918b5 0x1ff40b643278d0a) (w 0x1a444068685064e 0x8442938c410cd2 0xc9e1c18a8a82db 0x8221e3c07d117d)))))) (q (q (q (q (q (w 0x2a3221ecbc9030e 0x2d1c0ba44f986fe 0x1a342cf8a0e8a77 0x27ba29ec5bf1146) (w 0x14f629e85990b2e 0x101a2ccc17f14a9 0x26c24ecc5611346 0x31724d8c6870c8e)) (q (w 0x2c941db49ef8796 0xa041634a0f8f36 0xa063df861703ea 0x185413e827f0c31) (w 0xa0617482810c46 0x2cda30acb5b051d 0x13c58e461989ae 0x1482469c52311a6))) (q (q (w 0x145252ac1dd03d2 0x6d42938bbf06de 0x86418f86230d22 0xf841f2436f85d2) (w 0x2a2e0da82c687cb 0xb2c16380ab0489 0x91602f80a48157 0x1d6a4c1c1891305)) (q (w 0x354004475b8afe 0x25e60d68978964b 0x1ba5a3c59d0a7d 0xa32037c0010bf6) (w 0x28e22fdc26904de 0xdac46f4a3984ae 0x2efe0bd854491bf 0x1e3a62dc36101f5)))) (q (q (q (w 0x27f262ec5830b12 0x77c18a49fd838a 0xb82630c2db05c2 0x1f41044c63909e) (w 0x319e10b88b898cb 0x16fa634c9bf0db9 0x14cc2904c6b8902 0x2f7e0e38bde8a67)) (q (w 0x14ca636c5890de5 0x1f410545338382 0x1a741e086a498df 0x141c278469d96de) (w 0x31c620d857a96df 0x31ce2c8858d0e1d 0x81a63ac509065d 0x31e60dc8c77844a))) (q (q (w 0x1abe4628a990d5d 0x1ace46288e30d65 0x2316115817b0411 0x2c92471ca4d0a39) (w 0x1b445c4a4d81b2 0x8644b54a99842e 0x25ac32b8ba692d7 0xf0453e8ba6964b)) (q (w 0x31f640787da98f7 0x122c3194c7f974e 0x1512245c5ef091e 0x161436c448f8306) (w 0x90c5bb45458d8e 0x91611a82448bdf 0x47a319c05f027d 0x492640c003000a))))) (q (q (q (q (w 0x4ea641c003000a 0xc343194c8580c2 0x321e50f81028c67 0x7861d28ad903c1) (w 0x1274644c0cf0275 0x323606680f89917 0x1e12647c1a10525 0xabc51947018e02)) (q (w 0xa941258b769467 0xd461a8856a9923 0x7c22b5c0570141 0x14b602f81c10a5a) (w 0x4fa649c19f09d9 0x17f408641e183c2 0x1bca000c0ad0002 0x1d6c3ae40ad84aa))) (q (q (w 0x26cc26c410d98ba 0x16a452086f08bfb 0x162c32e45a989ea 0x149c3a5465d8b1e) (w 0x20dc3af475b8e92 0x1d542c787088ebb 0x16243bd470998e6 0x3f23aac8890eaa)) (q (w 0x15aa3afc455019e 0x12043b248378062 0x7ac09d48898f0e 0x268c37949b3861e) (w 0x31ce647810098bb 0x14bc4714c8f855e 0x162c36f452f865e 0x1c3a64ac6f311c7)))) (q (q (q (w 0x1c2a387c58b0b0e 0x13b264bc7690b0a 0x1bc264cc1a9033a 0x1fcc3774bff97fe) (w 0x1ca40da87808fe7 0x1c642c287909937 0x1bbc2d486f6993b 0x327e07781b08b53)) (q (w 0x1bc20a6c14d0d25 0x8fe37086f7047e 0x1dda594c1b51651 0xf043784ca18b0e) (w 0x329632e86de9947 0x1a5e34b85850d4d 0x1c0e38185850e55 0x1e2a653c1550d59))) (q (q (w 0x1b12654c7130b0a 0x1d320a4c6ad0292 0x276a655c6b5087e 0x1b620f1ca9f03c6) (w 0x1b024edc7910922 0x130c2628cab0782 0x54c35646c1897e 0x294a655c69302a7)) (q (w 0x1d6c2e042838506 0x10740684cad8e9e 0xc92657c139027e 0x1bba0afc15f0466) (w 0x23262e082339192 0xa340e681771049 0x20960f9824b12e2 0x244233ac4d70ce9))))))) (q (q (q (q (q (q (w 0x15644de4cb1802e 0x18c2659c47b08fa 0x2bd40044cb59576 0x24ec1a0899701be) (w 0xe4c02a4cb7936e 0x57e184815e9973 0x13ca184c4e90865 0x265a65dc5590856)) (q (w 0xcbc1fb855f0832 0x23bc1dc839107ae 0x32f61a0800900e6 0x32ec2788bbb132d) (w 0x3841a08cbd0512 0x29ec2184bbb81be 0x1c942c0872a9977 0x32fe03b8aa4997b))) (q (q (w 0x25d2660c32d08bd 0x1dea4bac1711742 0x1e3a3bdc57f0b02 0x45423b4ba18b0e) (w 0x32ee1a08cba9987 0x331639681b50f0d 0x265c50384f91045 0x292c53d87c30f76)) (q (w 0x123a27cca530682 0x2e843be448f82e2 0x15fc3c5477b8ef6 0x1f0e2c387788f77) (w 0x225429047898f12 0x19441e18b709743 0x331e1a0843096e3 0x1dfa3c1cca10f05)))) (q (q (q (w 0x72c2914cc98b0e 0x10cc1ab845e9997 0xd043e44ccd885e 0x13541088a48999f) (w 0x310447687fd042a 0x15fc33b86ef0a4e 0x1a1c2ef86f50b02 0x19543298691111a)) (q (w 0x1bc41e084c70ca2 0x1b9437086f70bc6 0x20943f188ec8423 0xc1c0ba8325041a) (w 0x1f8e2ca85bc860f 0x185c44686851482 0x90c1718a8b0c36 0xc1c11b8975064a))) (q (q (w 0x1bdc0e686ef0a4e 0x1bd42f186f10782 0x1604376815f0bbe 0xc1e37085df0dea) (w 0x5b2141c28316b5 0x1a4433688ed042a 0xaa414184d31782 0x7343778527060e)) (q (w 0x1bd42c086ed0782 0x1b842f186f10bbe 0x15fc37942838dee 0x177c37a8283060f) (w 0x5140a481530d26 0x84637280e90422 0x2bc2141c3ff0de5 0x1592108c211087e))))) (q (q (q (q (w 0x85446085bb05da 0x1a4444686871882 0x130c32886550ca6 0xffc65b48258a4e) (w 0x20945a2884312eb 0x1bd437b81cd0dde 0x1bcc3d184df0de2 0x209637a843f1816)) (q (w 0x5b42b385950d79 0x23042dd87fd0792 0x19b434284c1042a 0x2f043348691101a) (w 0x60c5dd416d8a4e 0x5b42698b1b1976 0x1bdc4218975168a 0x73437786f10dea))) (q (q (w 0x1a4c37a843f060e 0x177c2f1882502a6 0x1e8c07486e10422 0x54e2ec85df0dea) (w 0xb6414780b710b9 0x9545f382f705b6 0x8460a9816d981a 0xf045a289750dc9)) (q (w 0x203426384c31086 0x6cc29385130cd2 0x19d43f284d30dde 0x1bc42bf86f31866) (w 0xa8c0ba82f90bc6 0x1bd421f81530552 0x85637b8211055a 0x634488891f1085)))) (q (q (q (w 0x311416d810f0012 0x5242bf86f304aa 0x5d417c80e9042a 0x1bd40a982a90546) (w 0x2e2210ac211055a 0x15fc3798c3509b2 0x5d437a82f9042a 0x84415182ad0552)) (q (w 0x24520a9c5d902a6 0x24a2108c01f0852 0x105443e421581aa 0x3745bb842f01fa) (w 0xbe60108190855b 0x2cfc42180dd0f8d 0x1a4c1e5823f00d2 0xa4a1e4c6f117fe))) (q (q (w 0x210c06e8c9117f2 0x177c2f183c902be 0x73437781530d5a 0x2a2c2f7884282bf) (w 0x1bc4460868f0bee 0x124417785df0bc6 0x734377815f0d8a 0x1b8437b81530d5a)) (q (w 0x1ab20afcc09181a 0x17640a9815f0556 0xbec0ad832482bf 0x1ab4155816c8793) (w 0x1b9a0a9c15f02a6 0x16343ab415f8b12 0x23043b3416d8eee 0x1de42c687588acf)))))) (q (q (q (q (q (w 0x1b4c2c686cc8bdf 0x14d41cd85f48d7b 0x31cc01b45358a6e 0x16043c240378202) (w 0x2941b080388beb 0xe4c4cd46cd813e 0x24e00780928da7 0x20820f7c1ef0745)) (q (w 0xbf45b943a383e6 0x1de611288348eb3 0x293a3d8c0b90f61 0x96461847fd848e) (w 0x20960028b349043 0x2672296c2350a59 0x11c416e483584b2 0x21760b88ba288e3))) (q (q (w 0x156a43ec16f1839 0xc04296455b89ae 0x24a60a7892e8a5b 0x24be4e3801b14e9) (w 0x1dba25cc4f70971 0x10ec35644f78a4e 0x25d663686e68877 0x296a44dc1071135)) (q (w 0x7b41ca499b82a6 0x29261298008933b 0x1b72527c18914a5 0x1ec59e4a759306) (w 0x7fe0ff83b695e3 0x13e259ac171177d 0x292c58d8cbb0346 0x13e61ff84748347)))) (q (q (q (w 0x1b1437484871135 0x1bdc37886e10dde 0x279e4f3832e9137 0x5d25b9cba90405) (w 0x12e43494ba3918a 0x1bd225cc6f50dd6 0x6c40ba443b8876 0x2e9c40d8bb29753)) (q (w 0x1ba240dc1070906 0x94c6014bbb9842 0x266e4cd86dc977f 0x2e861c08ba114b9) (w 0x300a5fcc17b0a61 0x26fc5be4c0984ae 0x315a5becc19040e 0x32440ba4c0d80e2))) (q (q (w 0x30c633b86f4983b 0x260c301824b09ba 0x266c0c48c59051a 0x3332301c6710bc6) (w 0x95c06f855f0832 0x2142622c40314be 0x160c373485181be 0xaac2f28c4518af)) (q (w 0x80c5bc81bd09ba 0x19c452783230312 0x178c30182a91336 0x15644db8c5698b3) (w 0x31640048b93052a 0x2de40de84dd0a62 0x293c19181890406 0x180c154899b0ce2))))) (q (q (q (q (w 0x31144214c598bc6 0x1a744c2887498e7 0x2403a807d0036 0x144c348866d18e6) (w 0x1e443c587850a4e 0x6cc0de84dd18b2 0x82410184d316f2 0x19c40c48a4f0a62)) (q (w 0x266c2f285e30bb2 0x180c15482ab0646 0x1eb62f287ad130b 0x2414a8559136d) (w 0x137441f8c45123e 0x293c2988203037a 0x26140ba87ad0312 0xa8c19182ab0552))) (q (q (w 0x178c2f2899b0c06 0xaa665386e28547 0x7d2155c1a10321 0x55435843239682) (w 0x1ff44d546038e36 0x1ac612a894b09b2 0x1eb612a882d1221 0x20b612980df1215)) (q (w 0x14841db81e91129 0x7241c0807b040e 0x22561be8ac8907f 0x261624089e918d5) (w 0x266e14a80c11425 0x29425a0c0731679 0x12044604b79822a 0xcd4413832e988b)))) (q (q (q (w 0xb6c0d98b2e98b3 0x44c3624b2f85c2 0x182e305831e98e7 0x150a65bc62d0fb5) (w 0x1cc52e4907920e 0x196c2ce8cb69977 0x241e10c84c7120e 0x150c65bc5f30fb5)) (q (w 0x333610c859b0b3e 0x18dc31989e30279 0x3e24f1c02f0062 0x253a668c0c502b2) (w 0x3144f14cd386fa 0x335605f800893c7 0x150a66bc5810e6d 0x4e22cec3210b3a))) (q (q (w 0x128c23c4cd982b2 0x33761828c0099b7 0x28266fc48d1699 0xb9c4c04ce18062) (w 0x1c0638082ca99c7 0x220a0c41f0281 0x354145482d905a 0x33962ea86f68517)) (q (w 0x1204673c2e90a79 0x2fe61168bf899d3 0x916034824502e9 0x8b6116817b0405) (w 0x33ae02980071665 0xb72549ca931801 0x5d2600cc0119d6 0x3044bb4ceb96da)))))))) (q (q (q (q (q (q (q (w 0x258e4b18b2292ef 0x3fe1ab835b01fd 0xeca358c6b10011 0x12443654ced879e) (w 0x1243eb4cef8e82 0x3fc1a64cf180a2 0x2f405f856081ff 0x1bbc5d986e499e7)) (q (w 0x2d340898cde99eb 0x33de1ee8cba99bf 0xcba67cc9190965 0x1e9c1644cfb881e) (w 0x1e9e315861d063a 0x33f61be8a3d1235 0x2f9a67fc5d70ded 0x61c1e34d019712))) (q (q (w 0x824617820a9a07 0x34160108430985f 0x1458a840b1205 0x24be002892e9a0f) (w 0x15642788bbd0521 0x7141704d099636 0x343602683b89a17 0xf3409183f711c9)) (q (w 0x95c201856091cb 0x1c08d8b329a1f 0x34461bc84749667 0x1b72689c41501f5) (w 0x250c23d4d15840e 0x21ec3704d1786fe 0x1f6c10c860e90f7 0x1b7268cc6e30c1f)))) (q (q (q (w 0x29dc0044d1b8312 0x2448f89b494ef 0x344449649b589ba 0x347610c853e9a23) (w 0x347e496838308e9 0x123a690c3f50245 0x71c36e448f92f2 0x233646684789a47)) (q (w 0x1b8a692c37f1665 0x8843494d27954e 0x34ae2f086f09a53 0x1b72696ca9b0db9) (w 0x23f44de4d2f8406 0x24b2698c9190c62 0x19a699c32d07f6 0xbd44604d3583ce))) (q (q (w 0x34e658f87929a6f 0x1c9c3948d370e59 0x7145624d3b8d92 0x34fe1c583ba9a7b) (w 0xb226a0c5f30635 0x9c40694d43820a 0x1c42069c0fb0202 0x1acc3824d458b0a)) (q (w 0x1d3c5d9876a8d67 0xe4c1c247058f0e 0x119c2b387649a8f 0x159e34386470e0a) (w 0x1c1600d80170861 0x1b143788527134d 0x269e37486e50dde 0x1d1e3a685810e8d))))) (q (q (q (q (w 0x26026a4c1510d59 0x1b8c37a86ad05d2 0x32ac3754d4b8dd6 0x353640c8bb29957) (w 0x1afa589cb130e65 0x1a326a7c73902aa 0x1bc41e088c1139a 0x273637786e305d2)) (q (w 0x1e12611c06d1845 0xb145d94d459a8a 0xb16348881906d6 0x135c1cf89190975) (w 0xcac2594d5193f2 0x2dc42624d538652 0x1b7a036c3c300da 0x17dc0554b718b1e))) (q (q (w 0x33e26aac62d144e 0x33e64fc84d7073e 0x33a63758ce90de9 0x307e0c48a1d183d) (w 0xe6431f8245075d 0xcc423284b30c92 0x10c451983f30822 0x212406e8c91085e)) (q (w 0x12dc3778d4b06d6 0x33a437288f3028a 0x9162ed86e308fe 0x17841228cf90ce1) (w 0x27c2122c6e90bb6 0x178c122463f89a6 0xba465642458dee 0xfcc4f349f18e5e)))) (q (q (q (w 0x129c25582e91376 0x269c37886e30dde 0x269e122847f0dca 0x19c266bccd70e7d) (w 0xea24d3c6e9134e 0x10b44318ce98662 0x26ec46083f30d0a 0x166c4bf4d4b8782)) (q (w 0x1bd429383c10b2e 0x27344bfc6ef0de2 0x269c23f86e50dd6 0x355e2f289a7848a) (w 0x13026acc2a3105d 0x1a36346880d12fe 0x16ec2ca859712c9 0x149c37583c10d1a))) (q (q (w 0x1bbc37a8d590de2 0x269c122847f1aae 0x1a3617486e28b2f 0x165e37a86770b2d) (w 0x165a4b2c653174d 0xd4c27e497f8bba 0x23b42608a410336 0xb141e086510cda)) (q (w 0x1cec39c87350a4e 0xba417582ed0e5e 0xb166a586f08337 0x144452083311459) (w 0x218c348888d0752 0x149c1e086850d16 0x1bba175c36b1182 0x66c37586e5058a)))))) (q (q (q (q (q (w 0x11fc26f897f19f2 0x66e2cb8593048a 0x1bb2162c0b90d01 0x1a441d4851109c2) (w 0x149c1e0868510c6 0x1bbc1b586f11182 0xacc5bb42ed8dd6 0x196c10f8d5486a7)) (q (w 0x8741e08ba7153a 0xf041a982a9153a 0x329437886eb0cba 0x148428e81b30ab2) (w 0x1044259839f0726 0x153c23f82ed12ce 0x1b946a9819b0b2e 0x2eca0cdc24512fe))) (q (q (w 0x1b8a10ec8c1103a 0x165c2ef868d0336 0x6cc290419b8dd2 0x66e0cd86f6848b) (w 0x273437542ed8992 0xba429e86ea89c3 0x5dc59486dc89fb 0x2ddc1498b0d0486)) (q (w 0x294054806901ee 0x37464886ef139e 0x13f40a288f30dbe 0x1b8c2c285e705d2) (w 0xe841cc847f0dea 0x105c22f8cf90966 0x13f60cd82ed1aa6 0x1ad44f8815513d1)))) (q (q (q (w 0x1dc22cbc7450e5e 0x13842cb44f789ee 0x33e427e84510bb6 0xbb40cd843508fe) (w 0x272c37744fd8ce2 0x1b942ed84e08b2f 0x13f4176843508fe 0x9f405544e18336)) (q (w 0x6640ec8245058e 0x17dc3438a270b82 0x213432d86530c5a 0xe4c1cf82e90986) (w 0xaa4371847f086a 0x13f422884e10dd6 0x105c17684b30a9e 0xa8c42440ab8336))) (q (q (w 0x237a0cdc0ab0333 0x177c0cd41d98a4e 0xdac49940ab8156 0xb1e37886ef0337) (w 0x1bda176cb0d0db9 0x17d43bb40ab8156 0x13f62eb80aa89c3 0x1dba2fac33d0fd5)) (q (w 0x206c42b46819a9e 0x1dde65485451a8a 0x6d408382e708d1 0x20763b786d111ae) (w 0x1ce4365881b0e75 0x2e9c4e986509037 0x351442b836b11bf 0x2d34375497f9952))))) (q (q (q (q (w 0x272e2ea80aa934f 0x1b543c28ce30d7d 0x1b0432888191766 0xb9c2cf831c8dab) (w 0x19445d386d70f16 0x251432688190c5a 0x37421783f308ce 0x1ddc375881b0daa)) (q (w 0x1ba44d386e51842 0x1b5627e847f1396 0x1b0406e8b2d065d 0x25fc2cb88190ca2) (w 0x279c1f986eb0dca 0x11fc05584b1095e 0x37442444af8ce2 0x18dc19d85978862))) (q (q (w 0x12bc33886eb0552 0x272c36a84fd0156 0x3743d344af8dd2 0x2ecc4c0864b0d5a) (w 0x1bd4377884905ce 0x13f661086c50dc6 0x192e06280d701f5 0x12d2360c4ad0dd5)) (q (w 0x27e426b839f13ba 0x1b561948a56896b 0x28323bbcca30dc9 0x734338478581c2) (w 0x86418d44af895e 0x1e9e15486ea8f17 0x12be05585d3095d 0x2c42166c1b50599)))) (q (q (q (w 0xcec4fb8431003a 0x33d24e6c4d71037 0xcca4eec6511032 0x42c0848b490bda) (w 0x33d42c0836b0752 0x17b61e086f50dde 0x12be05585d9095d 0x130a4f4c4470949)) (q (w 0x207439a49dd93ba 0x18b4106831a903b 0x19340d982970406 0x2ecc2348b0d0312) (w 0xb9c36e80dd0eda 0x117c2c088d7020e 0x1cd4368881d10ae 0x1b543b9876f0e8a))) (q (q (w 0x12bc4f4841708fe 0x269c27e41078156 0x1f9c39d44698dca 0x11fc234810689fb) (w 0x41e25780ab13d2 0x41c234c4b50ce1 0x41e25780ab13d2 0x1c2c06e8b0d0f45)) (q (w 0x18b418e82970536 0x130c10c865b0dba 0x1d9c0a782e71392 0x1da439987610d9e) (w 0x27a436a845f020e 0x105c21a80ab08fe 0x1b04083c9cb095e 0x4242f4414f8156))))))) (q (q (q (q (q (q (w 0x2ecc00686350216 0x218c40c86f90666 0xf0449884c10ca2 0x20bc65484df06d6) (w 0x1b72006c7a11a8a 0xa8443a84c318fa 0x1d2c35a874702aa 0x1bc214dc72f0e9a)) (q (w 0x194443188190bda 0x11fc2118ca70986 0xd5c006829b0dc6 0x108c22f834f06c6) (w 0x1f0420b843508fe 0x12c425689cb095e 0x360a780ab020e 0x105c22f8bc30ce1))) (q (q (w 0x12b4257800d0f82 0x3605581070962 0x1d8c36e8875192d 0x1ae4150858118fe) (w 0x1f041b183571626 0x1ccc3b087670c6e 0x12c400687430ed2 0x11fc4e58107095a)) (q (w 0x1b72006c4af0156 0x1764006410790ea 0x174c055400d8156 0x9544b7400d801a) (w 0x211c25440ab928e 0xa6e2f084b6829f 0x1a4431884d30335 0x34ec4dd868507e6)))) (q (q (q (w 0x1b2438d872905ea 0xcce38e87270e5a 0x35146548d370a89 0xc743128687193a) (w 0x23221a7c8550d5e 0x86418f86250d0e 0xd8e37b86e30de2 0x1b8c35681470d89)) (q (w 0x1b8c0a7834e828f 0x17ec49f414f88fe 0xd3e42081890912 0xb8c1a783630db9) (w 0x287412a80091082 0xccc25d814f14be 0x132423f800d0536 0x313c004434f896e))) (q (q (w 0x340435889471356 0x259c201814f04aa 0x12ec5c1834f09b2 0x11fc006829b0666) (w 0x53e0a384b70992 0x18521a7c4cd096d 0x37414a843109d2 0x12dc225884904aa)) (q (w 0x1e845c482ac86c7 0x112c1a7836309b2 0xa6c0068333029e 0x34da0a7c47f096e) (w 0x1c6c394819b1152 0x1c74393872d0d92 0xccc62388488667 0x104420d891909a6))))) (q (q (q (q (w 0x3423f829b029e 0xa6e00686e0829f 0x1eb2199c411131d 0x1e821a7c9111a0a) (w 0x24fc0b888ad12e2 0x15640e5811f05b6 0x100c4de85210a66 0xa6c42985e112ce)) (q (w 0xccc25d839f0726 0x53c5c184b71aa2 0x179437484b70992 0xf14611414f896e) (w 0x1ce439d869b06d6 0x204c61c43338746 0x12dc2ee814e86c7 0x1b61b5806c829f))) (q (q (w 0x1c9c36e86990e46 0x176c22f43c58e3a 0x2d5a254cd53082e 0x31245c544af849e) (w 0x28044fd87f6896b 0x5ac37089fd05b6 0x13065c989fa82d7 0x307a2a2c9fd14fd)) (q (w 0x13042a2870314be 0x4c4006816b0462 0x5ae0a785e10252 0x93c1a3886d02e9) (w 0xb7416d85450372 0x5ae2ed816a8bd3 0x11fc1e2852b05b5 0x4a40988145001a)))) (q (q (q (w 0x14ae0a785e10bb6 0x1a141908ab11565 0x193440c85ff0c5a 0xdac22b846509aa) (w 0x20bc1f986af1a8a 0x6cc12a84b510aa 0x56437082dd05b6 0x342a7847f0a56)) (q (w 0x4a4098814509be 0x5ac36e814f0bb6 0x1c8451f8c9682d7 0x342ed816b0a57) (w 0x5ae0a781290262 0x4c400685e90dc1 0x215a2f4c14f0252 0x17b6308880d0986))) (q (q (w 0x6cc0fb82170d2d 0x28fc42a85ed05ba 0x176c21a847f078a 0x1b7459f852b0dba) (w 0x176c25481590bd2 0x4c40a2800d02d6 0x1bdc0a785e10252 0xf4035800082d7)) (q (w 0x20641d584651766 0xf0c262865110c6 0x6377869306d6 0xb6a01ec6eb0dca) (w 0xf2035c2dd095e 0x53c2f0812708fe 0x7145c0403d801a 0x37c06e8009120a)))))) (q (q (q (q (q (w 0x6244ac82951412 0x62c55e43c584aa 0x24201855e8953 0x5fc56e8531059e) (w 0xc0417e890f02ea 0x12a42ed88170a8a 0xa6c01e84af8462 0x12bc479452b829e)) (q (w 0x53c2f0829b0a56 0x1b434d44af8dd2 0x22d2036c72f0e72 0x17c0e8452b8fee) (w 0x38448845e980ae 0x13c24645ed831a 0x27a2ffc7e5147e 0x26bc42e82390356))) (q (q (w 0x4dc18082e102ea 0x17b42ff812f05fa 0x5ac0a7884904aa 0x176c14d803d095e) (w 0x6ac450403d8dd2 0x5d442e81a511e6 0xbf418088b505c2 0x9542f685ff025e)) (q (w 0xf40b586e11092 0x340a784af0bc2 0x16b201ec6710bb6 0x176c01e416b9056) (w 0x4375403d8bc6 0x16ec27d8564895f 0x223446a86850336 0x119417986491032)))) (q (q (q (w 0x13ee293836b1376 0x129c2558bb513cd 0x1a142d08a408acb 0x19a4348880d0cda) (w 0x66a2d0c3c10a4e 0x159439185a10c7e 0x1ca439584fb07e6 0x1c74393872d0e36)) (q (w 0x66a27dc4df08fe 0x1194654864911aa 0x20bc64e8d4506d6 0x16b61f9847f09a6) (w 0x2bfc0bf8aaf13f9 0x132455b833b13ee 0xf1426489e70b5a 0xcca1e2c4ab094e))) (q (q (w 0x1a1c3118cad0636 0x2cfc0fb860d0f7e 0x30fc0d588a10746 0x5d40d9885d052e) (w 0xc0409886dd05c2 0x17fc08982e305fa 0x15642d685ed136a 0x11fc55b85650676)) (q (w 0x206c55b4565878a 0xf162b283c5176a 0x17b44a3890f0bfd 0x15121e2c565078a) (w 0x179a246c9fd091a 0x53c01e84fb078a 0xf043c043c5801a 0x2e9c18c88ec89f7))))) (q (q (q (q (w 0x19a4348880d0cda 0x353433643198782 0x29640db88ed007e 0x145426a865f0c0e) (w 0xbcc17883191266 0xdac17585270782 0x1cb438d87290e46 0x7cc26f871d0e4e)) (q (w 0x66c45488c0807f 0x15163ba876f0ee2 0x159654b88df0de1 0x16b615d802f0205) (w 0x15142b288f30552 0x4d4180813102ea 0x290c4af848d05c6 0x159626985dd08fe))) (q (q (w 0x6e42d885070c9d 0xb641a387f50256 0x154c2ac848d05b6 0x141c5fa80088257) (w 0xb840ba81c50cce 0x4ac09782fd0602 0x1b92095c4030ab2 0x177401f812b0aca)) (q (w 0x18122b2c47f0a9e 0x144c179821f06da 0x2ac418e83211266 0x194c31686910d0e) (w 0xa64261865b0ca2 0x1d2c38386b502aa 0x1d3c39787490eb6 0xd1c3fa421f8e8a)))) (q (q (q (w 0x1a434e88668643 0x38c15480550456 0x4bc0ba854515ba 0x241718301059e) (w 0x96410f8321091a 0x16942d783a10abe 0x159421a84511432 0x4ac52184d303e6)) (q (w 0x11fc2a785dd007e 0x6242d38a08843f 0xfc095821f188e 0x4ae23f854f0bba) (w 0x1d3c3a4875b0a25 0xdb60bf8b6e843f 0x15961a3818b09e5 0x1234180859902e9))) (q (q (w 0xfc0958adb0aca 0x351c006854f08fe 0x53c1e285dd007a 0xf0418c88ba807f) (w 0x1c8c36e819b0432 0x1c9c396871b0e52 0x44c3fb412b8e3a 0x2fda18cc2d905ba)) (q (w 0xaec5c545bb837e 0x74442085550b6e 0x10bc52181750f62 0x257c2ff83190b76) (w 0x134c095842d09c6 0xf40a785dd007e 0xc661e2847f001a 0x5542ddc9ed1331)))))))))) (q (q (q (q (q (w 0x1cbc3a587070d6a 0x198c3ed45e38e8a 0x1cd43b8883d0336 0x1afa302c7750ede) (w 0x1ce438887811332 0x194431686910a2e 0x51430284c30cb6 0x44c16e8caf0366)) (q (w 0x184621a84d30012 0x1846308810f15a9 0xebc1d6836b09f5 0x13ee1198b24875f) (w 0x18561d7864103ed 0x17fc36e86110bc5 0x10d452185dd08fe 0x184650c83a108a2))) (q (q (w 0x28447980010c09 0x18d6093847f0252 0x1a44163c2c70ded 0x51430284c30ca2) (w 0x1b742f18635195e 0x17b44e384330022 0xe843088005068e 0x10d42288a190f2e)) (q (w 0x134c0958a430632 0x53c1e285dd007e 0xc6623f800d007a 0x22302c4570ddd) (w 0x23cc25746119082 0x49c23f81290142 0x1c1400886e505b6 0x1a0426144af93f6)))) (q (q (q (w 0x13dc3ba46358ede 0x13dc15484c289ef 0x194431a836b0a22 0x119c324881911aa) (w 0x6cc3024467820a 0x11442f1846705be 0x17b436e84af086a 0x12cc1cc83a10c22)) (q (w 0xfcc20184110ab2 0xfc269812b0632 0xf40a783c50bba 0x22d218cc47f001a) (w 0x119e5c584b5000e 0x1ce41d18b3f1171 0x6cc02584571886 0x2425982e10732))) (q (q (w 0xfcc20184110ab2 0x1b74006812b08ce 0x11fc26985450552 0x2cfc597806c895f) (w 0x155401783a311e6 0x12bc15d85b70206 0x1b942a285070dba 0x11fc269800d0256)) (q (w 0x25cc0c1828c80db 0x4ac03684af84aa 0x1b623f800d09a6 0x158c28b89eb0f0d) (w 0x1a44170855f0366 0xeba288c4c30ca2 0x15421980690662 0x9643fb82cf01c6))))) (q (w 0x194443182e30a22 0x30e43c043af8986 0xfcc567836b0e72 0x130c32d862d075e) (w 0xebe17184d30552 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4746440403305650805158148485414940),(6,8966113035201688485947),(22,65289410570967669760229511),(27,4381495706021814894946548746158214),(30,623995230935757854622996947150),(31,343045005903333780344557064832920304607323),(53,8965964399368870363290),(54,256697495078091925722733419495869219687762900915213353852758475755335389631692789007635931196),(55,2877773149089082458118),(65,113261375783055),(66,9335146994218279608473),(73,114910240563337),(85,5111781311830436557243762615967918),(86,102816619585650),(100,64383048328715367900954771),(105,534854175943384603354314457224),(127,569517102945257196904988704902),(131,1044962120432017454),(134,16644980950),(142,914332989407846546),(144,119859250954395),(145,123709286916303),(149,2810220604971565263307764086478799840909942842),(160,74054823978158554413744268),(163,105563586494497),(164,85772108308513),(166,85771571437601),(167,76171292748756839694975132),(169,106115153797167),(175,1753203),(181,616567590146571190968784445618),(182,128658297241706),(188,6125540256393235927987932551790632),(190,792729753027223687),(204,2031809),(205,109412398870107956041179215),(209,74962330121229603585056975),(230,16309379303),(236,896306371543924372040243961903),(240,39216688545572550453213186462837874828),(241,1094503917571096749),(247,138554573168781),(252,34155991687194967395319822),(253,1058466322915647630),(255,7674777890848593273003),(264,119310837670039),(266,828762948898070675),(270,309519165923766794971609792538),(271,896344759624742151614636867626),(278,1085468127255675049),(281,131957099831405),(286,1080969475564880016),(287,623994322211679260863409545230),(290,129758144315435),(301,1013423729169260689),(302,8929066404872709161106),(304,75264635327071961598066839),(320,37781330205429361757511722),(321,120410953375858),(325,6789226075724599992467),(333,8966113035201688486074),(337,16644579511),(340,105563317608481),(341,1035923583015133318),(342,65289927187904618030137497),(354,102266997989527),(355,109417084915129649931706447),(358,11585037195888675905562),(373,4685546137609459657245335354990652),(374,1040432681274490926),(379,12953559227),(380,1035937327380496551),(387,1982585),(388,8523418197380820164758),(389,139100905865373),(392,1135012671898730652),(393,1117015867252736089),(396,2810224688360110343438798751621561942640394331),(400,1044962121572802695),(401,11142698173774585741350),(403,1058472370967634059),(409,4868357718848538873382422930907178),(423,601708380297284471357550477462),(424,297140974715045566830726447156),(425,1121514516997619865),(433,14056927926662726017056),(434,7932924208295196156042),(438,1121523314097250473),(439,309519165923789298674753200160),(458,9298240006267967209642),(465,1080969473349263407),(468,12322906976431257542726),(471,466928666442426931566162443955246116055272335241486168213391731384915435778072623),(479,12987052816778052313120),(482,343045836853380263012503618826270454317147),(483,70729798237268071574225031),(484,7121285486749087408281),(487,132505379938511),(490,1085485721589465289),(498,132505379938449),(502,1080987069898670224),(503,136901614051382),(516,1089992620221554834),(528,9187568539678377894089),(541,136349643120727),(542,828762948562706567),(553,123709622419609),(555,32342381650910976496230442),(563,4746618702338973442552886929342616),(564,42041866005989561844581970665398714524),(568,8154375214670621786268),(580,842270998598623371),(581,29319882544340230889340957),(582,8965964399368870273158),(583,8929264587446643253417),(594,139103322218696),(596,1040428282691068039),(599,75264598429064819509657769),(602,7969961829223347151000),(603,1135030266232520860),(604,614085964644618292200747696160),(608,8523368657782637453447),(624,136355147202666),(635,9298240005718076661856),(636,1094495670428688586),(637,39881586266913896232825322364620628000),(638,8855301932278463569979),(640,1080981022584717456),(645,616567892894588971334980010152),(652,1094503367748239538),(660,1094498968963342483),(661,73450877460084016599351430),(662,8892389092256384262289),(663,9335110971468507898056),(664,96768768655499),(665,1058458625931436205),(666,76171182140358783877128334),(669,8892389113697330872488),(670,37783396411922745173442592),(674,41875550224953368244822292220655296572),(685,1099011915513651410),(690,1040455773166362759),(691,69291121041790809157195973726378098714),(692,1040455772629491847),(693,62870046285209169762017416),(694,941344690761965702),(697,7933036814229268979851),(701,9298262511619103187123),(715,1117011469273710745),(716,1121523315976298665),(718,911220587444230069240163860512),(720,898782251917670068164460511311),(721,1139545412208287850),(724,111230473617529451810922575),(725,15772475506),(726,75263602025646816876462225),(733,2292152473388800892537029227970585),(737,1974368),(743,134706416558269),(753,39881383643388025501506792008601681967),(756,8633859946850014077069),(757,833266548458487961),(758,8966158069546815512711),(759,131956832125040),(760,83022926962826),(761,3023169),(762,968386083560824967),(763,3547451),(764,37782916774058281973399612),(765,103916131229862),(766,8634098644228005576842),(767,8965964399369407144070),(768,1094495670428459155),(769,7084387477404552478753),(771,3350827),(772,64685206127272410331078795),(773,19647258394225192691089440),(775,34154552733070276633559054),(777,1035929630799093894),(778,39881586197582604276654263620824547342),(779,3383611),(780,73450914551752541345202310),(783,3121467),(784,1090000867430719627),(787,1581159),(790,3547457),(791,1013431426891784399),(792,9298276039463033012434),(793,76472675437228434505547921),(795,139103053611165),(796,7416487435123968778406),(797,3023183),(802,73752592532275843088703636),(803,3416411),(805,65289927079803932852248712),(811,3023201),(812,986403780672577675),(814,1925175),(816,8265069165717538734161),(817,2974017),(818,32644945066125572801159182),(824,2031846),(825,139103053766856),(826,76171477315286115515064503),(827,1925241),(829,121510599155912),(830,128104850071694),(831,8855473062466563088465),(833,824256598411174023),(835,3416445),(836,3416427),(838,105561505374267),(840,3383659),(842,864786795631353905),(846,1080977169931051089),(847,932341339932188806),(848,131951059804241),(855,1116992773347090489),(856,5111781311830436381587432015020166),(857,9150449851754151936057),(859,8634058125027780444298),(861,8634098642579275219111),(862,126458199769116),(870,435805674616520401644369838214),(873,128657693171867),(877,1135030266030686301),(894,2072806),(895,1080959577744744497),(896,6369290704535133481679323430084634),(897,136351925583930),(898,118761685377159),(900,15436791990),(903,15436529779),(911,136353804664890),(920,117660630564928),(931,136354878570574),(936,119861130215514),(937,896308694488260742),(938,16242229462),(940,102816485187731),(942,138552827887740),(943,75263491412736369298186390),(955,131955220553809),(956,96218878451851),(957,16644980966),(961,133056612319338),(962,972895730502393991),(964,133057014972528),(965,11806425149670160793647),(969,1094495120471548102),(970,123154966519841),(971,14832836817),(972,1491031),(973,113813011112078),(974,16644882646),(975,1058466323519676623),(976,16644882614),(977,1884281),(978,16980426934),(979,123158188458017),(980,819738705199718534),(981,1116998273120780461),(982,73450729886136376067539078),(983,8855364996965891448886),(984,103366643605651),(985,1058459725644046478),(986,1058459725644292241),(987,136349643186265),(988,918845935957803149),(989,136355548913776),(990,2072672),(991,3383599),(992,119311441690777),(993,131956831314032),(994,972895730972352647),(995,1040449725315334286),(996,977397681265098894),(997,1139531116342493384),(998,116562259992721),(999,71334740879533037279838348),(1000,1094475876802961555),(1001,73450766883216111613165715),(1002,954876934080757899),(1003,8486466158039661658246),(1004,2031703),(1005,11806425149669892284448),(1006,2072696),(1007,1058448728514674830),(1008,1094477526137757846),(1009,14020088512500382638140),(1010,1094478076094898346),(1012,129204092354606),(1013,968386083359498375),(1014,16644751542),(1015,1040440377856114857),(1016,32644945066126123295170586),(1017,11142887365099632590862),(1018,1044962120431952007),(1019,1094477525801844870),(1020,1135043461982617785),(1021,309519164374091654748703113254),(1022,8966135536155247419546),(1023,109962371203209),(1024,118211527385238),(1025,103915929870504),(1026,19647258443765338347929626),(1027,1044962122311065775),(1028,37782916796570231252451357),(1029,55314591967526261657600136),(1030,3514721),(1031,2892097),(1032,1445708812874547232),(1033,3121473),(1034,120407060603014),(1035,102814874558598),(1039,29319845686888028321480733),(1040,8966176086144348250259),(1041,1040449725382910154),(1042,1099011909875818634),(1043,1139531116141191322),(1044,1013431426891849943),(1046,69521167570066619963097222),(1047,136353267761230),(1048,1753270),(1049,3547439),(1050,9003105611335123452051),(1051,515043810768819082324989821067),(1052,1040432131183337622),(1053,1040445877024596103),(1055,9298240006266692165771),(1056,103366643826827),(1057,2031830),(1058,123709622239385),(1059,2031671),(1060,2031798),(1061,1589797059895279630),(1062,29319845722916825407553568),(1063,842269349062525062),(1064,986407080079843475),(1065,1062978718233223343),(1067,136354475720800),(1068,986402131471908998),(1069,1139547611231699122),(1070,623996742166819330510323900585),(1071,1094504467595583658),(1072,19647258394225192422604814),(1073,3383631),(1074,2892111),(1076,1094503917571162290),(1077,968388282987126926),(1079,121508719665298),(1080,7674777888649368436870),(1081,990912328639307915),(1083,1040432130981970062),(1084,11806208973589243494429),(1085,1135009371148263485),(1086,69519950035413761118060678),(1087,66196252509633430609363084),(1088,842269899086766219),(1089,932347939015483531),(1090,972895731307430035),(1091,118211795427475),(1092,9298212975316300472413),(1093,842274297670213779),(1094,3481969),(1095,1053937981860438171),(1096,990912327162749075),(1097,129206173802669),(1098,1058466873409659027),(1099,1080987070167130256),(1100,1040445877024571527),(1101,76171182126839190646915119),(1102,11806208971939372072977),(1103,133055739748507),(1104,6494024117452704669832),(1105,37783211921949166198521888),(1106,932325396946477190),(1107,113809252556943),(1109,65289669010057027776749704),(1110,102816753819802),(1111,98967926169768),(1112,19647258443769736931311642),(1113,101716906614956),(1114,8633918497494601515146),(1115,138555109056627),(1116,19647258394225192691040270),(1117,37783101309053563100954672),(1118,936862532081139847),(1119,8633913992245169733770),(1120,14020088508102268911676),(1121,9298167940976341516444),(1122,824254950418817166),(1123,93469629595694),(1125,1094477525197996179),(1126,66499000725604620498452614),(1127,129207784136843),(1128,1058466322848465038),(1129,8670987648569691422859),(1132,1418692713071067178),(1133,103915594293390),(1134,96218677321870),(1136,9298023808193931870364),(1137,1491059),(1138,8966131047950527881366),(1139,1013428127551529110),(1140,9150688548034176155800),(1141,1094495120404332698),(1142,13577366650333239574576),(1143,1040449725315760270),(1144,968390482010407111),(1145,123158188392481),(1146,7084252354570109820987),(1147,118211594215559),(1148,995413729243398294),(1149,995413729243439254),(1150,121510196502728),(1151,8855301946026721869968),(1152,123709622509772),(1153,968389382498336903),(1154,1116998273120706712),(1155,299615645240530850851462701088),(1156,123709890977992),(1157,8486326530506415587462),(1158,1135043461982617789),(1159,136355885326525),(1160,1094477526070509718),(1161,1094477526070542490),(1162,977398780709625990),(1163,1094495120471548054),(1164,133605831188693),(1165,1058466322915647686),(1166,8154384215269987958920),(1167,118209782145162),(1168,1135043461982658740),(1169,120410617782426),(1170,1094498968359362743),(1171,133056142303399),(1172,4612122915974116999197),(1173,127007620407462),(1174,8634067138824709456076),(1175,8929206034601757237383),(1177,13356005721448725102666),(1178,109412682498185),(1179,123153624793184),(1180,515043509127709532471063355532),(1181,1040449725517127830),(1182,12765709902292852490266),(1184,7674777888649368625296),(1185,114363102093451),(1186,29319845736440270149648410),(1187,1099011914909311159),(1188,61057026490673648194666635),(1189,8966176068551893532811),(1190,1121524412602171542),(1191,8670987639222433071242),(1192,100616656593031),(1193,55616491349509745386070151),(1194,309517654212968340240143351840),(1195,76171292834334579537576138),(1196,968374537145409671),(1197,4612122915974116933661),(1198,1058459725509836934),(1199,118761685926023),(1200,114363102478471),(1201,599232500034115663481835536518),(1202,15348200029416728420384),(1203,8486475169637500305608),(1204,8486466158589753508040),(1205,111225344855148633803726895),(1206,1099011912359174291),(1208,8486331036855090659496),(1209,136901614297260),(1210,1982678),(1211,116010826260627),(1212,1040455771153162409),(1213,1121523315976364201),(1214,1121529913046130869),(1215,337599989572083012913872633198320449871904),(1216,4464548965583463874585),(1217,1040432681274704047),(1218,37783211944481459865616416),(1219,936862535235461255),(1220,1058469622188753101),(1221,1080992019110232231),(1222,1121529911972389045),(1224,8707921672962785788108),(1225,8670992145571644792974),(1226,98416425255046),(1227,1040450275608510671),(1229,8929174493463661822102),(1230,76171182140359338062487722),(1231,34156139261156903793066016),(1232,9335146996416430424203),(1233,133605831123122),(1234,8634058125577939419334),(1235,123158188490785),(1236,309519165813032273038830600224),(1237,9298276039463032750258),(1238,1117024664621220025),(1240,1032515441575152628765896966170),(1241,41875144472763757057525538908229812372),(1243,1040449725516931207),(1244,1950162546862784544),(1245,309519165923766794971811274812),(1247,792729753094414482),(1248,13577366650333239771216),(1249,34155991687204313848217632),(1250,544757697290793403921059741836),(1251,118211594018951),(1254,601709892007965830849303593134),(1255,132503232192657),(1256,14020088509751939129436),(1257,8377170021389043374715695199281226),(1258,8929206035155875692742),(1259,1121523315976626377),(1260,8966135553199758000274),(1261,9298275991627162722397),(1262,579418201644350853554343510042),(1263,972895730301067417),(1264,1139544311555596466),(1265,626446022704158281875865084041),(1266,62871706699349633019265160),(1271,106390084321065885076029457),(1273,1058466873409495179),(1274,70124486732194071539032209),(1275,127008761258150),(1277,1040450275608019079),(1278,846779546028187787),(1279,1058449279075721355),(1281,63475173277808086433841299),(1282,73146875099735434166681735),(1283,8929264583050610270409),(1284,1094477526137757862),(1285,121510733349021),(1287,72543814313632103021019278),(1288,5111771392894694571468327620935828),(1289,8929061901822569136274),(1290,1121523315238314134),(1291,309519165923789313519502458912),(1292,136903762043084),(1293,1121523315976560841),(1294,1040450275608289415),(1295,136903761952921),(1296,103916265439409),(1297,136901614207129),(1298,792729752087707787),(1299,11806479192865622130720),(1300,990912328638898323),(1301,11806479192865622065184),(1303,842273746773524627),(1304,1441257437901815840),(1305,65288746528717261354746001),(1306,309514329630174497402702397472),(1307,6899911046515666509959),(1308,1094498968963309715),(1309,130306826453197),(1310,986403230916870298),(1311,1094478076094898330),(1313,1121529911972421813),(1314,53199119357155448965939336),(1315,73450729886136926427529384),(1316,842273747645841542),(1317,1044962122311327951),(1318,100615582834826),(1319,74962256293718160435437736),(1320,986399382491603098),(1321,9150666051479267508390),(1322,129206173704365),(1325,1581152),(1326,1058460275534053515),(1327,1094493471136735379),(1328,1121529913046376658),(1329,1121529913046393045),(1330,1094495119531794579),(1331,1058460275534569670),(1332,9187564043226314367183),(1333,1040445326933483655),(1334,1040455772629557383),(1335,1094495670428213395),(1336,1044962121035858055),(1337,1044962121035997319),(1338,1040432681274703918),(1339,8523368657784717525126),(1340,1040449725315375251),(1341,9150666051479267909830),(1342,1589832797848731696),(1344,972895731106570441),(1345,8966104026902922125513),(1346,1072111691360620170398830813226),(1347,106115557187752),(1348,1117024664621359281),(1349,11585037196439035723823),(1350,116009685147786),(1351,972895730904776839),(1352,136353335009462),(1353,6936818045462168944774),(1354,1013428126947156118),(1356,23878683284360327426474001),(1357,1058448728716075162),(1358,309514329630138468605683433504),(1359,1094503917571096746),(1360,1139531114798727325),(1361,579421832554398342737652990090),(1362,968387729405624455),(1363,309519165923712737481087778833),(1364,936862535503962251),(1365,828762948898177171),(1366,851283145454321821),(1367,103916399558813),(1370,37781330205425513064038426),(1371,123709890822301),(1372,102816485294234),(1373,133605831155925),(1375,1058449279075868826),(1376,932356186829086859),(1377,981904030141407378),(1378,8486322025257252274310),(1379,896312544523829383),(1380,120960977551507),(1381,1044962122311000233),(1382,70730204160228680669446282),(1384,71032730812578761746538634),(1385,34155733468823776722681870),(1386,1094478076094660755),(1387,62871485144761566481203340),(1388,8117414157133615882380),(1389,1121529913046163637),(1390,1040428282691272873),(1391,103366643761299),(1392,1040448076048335047),(1393,10403111055),(1394,8633913987295756763182),(1395,2072688),(1396,1441257437901750304),(1397,7933036814230610911367),(1398,968388282986668167),(1399,1139531116342476954),(1400,8671005660219421614219),(1401,124258908258418),(1402,8080651300866537078923),(1403,37783211921949165929889821),(1404,96768164479022),(1405,113811198722191),(1406,9187519004478375624876),(1407,972895730300936330),(1408,9298023808193931911324),(1409,8966135548799832473746),(1410,73450730012249808406995078),(1411,1094498968963571890),(1412,1094498968963571893),(1413,73450582456316567458594962),(1414,1040432681274695830),(1415,1053967119656853683),(1416,8523413684433464967302),(1418,968391031765778567),(1419,1135039063399309484),(1420,1040450824424702118),(1421,1040455773166624934),(1422,986402131404865678),(1423,1040449725651321031),(1424,69823804979453883109982342),(1425,599232499111764944048062873734),(1426,279807093454708262015361998880),(1427,76171182131347188388020378),(1429,127008760782983),(1432,1040455769877831815),(1433,8929210537655118815371),(1434,8929061902373466005673),(1435,8523413693231168536710),(1436,1035947225669755014),(1437,9335174031210079281335),(1438,8671005660219421343883),(1439,113259361722383),(1440,8671005660219421368459),(1441,13577312602188029493265),(1442,138553095626845),(1443,13577348635934797013040),(1445,85768417058849),(1446,105563586043937),(1447,846779546095444138),(1448,846779546095444141),(1449,6936818043812968784040),(1450,1058449279075877039),(1452,824256600088977543),(1453,9298276039463032791218),(1454,981870491076845706),(1455,127007083249801),(1456,1094503917571063974),(1457,1094503917638443174),(1458,102816753819818),(1459,101716571013289),(1460,995415378779332754),(1461,1139539913509134509),(1462,842269349196808334),(1464,1491047),(1465,8633913992795529773222),(1466,8634062630277010899082),(1467,968375087236792473),(1468,986399382491603083),(1469,435806883542358030672054009992),(1470,73450324183863695800156299),(1471,1058470170803527855),(1472,842274846889312426),(1473,1135028616763613340),(1474,986399381686542483),(1475,1630427866926506026),(1477,7969961829223346929810),(1478,6899893028269067485329),(1479,96217066512527),(1480,123709286916241),(1482,130304208887976),(1483,1085466478122492072),(1484,132503232192687),(1485,130304678682797),(1486,990912328102027403),(1487,1058466873409249419),(1488,623994324019910590635405590667),(1489,6752319075129433923726),(1490,14362812569),(1491,12987016787981905813536),(1492,70124486750212318741971080),(1493,1053944579802652841),(1494,65289410570967669760229521),(1495,134155586912370),(1496,119853948723275),(1498,1013431426757615773),(1499,990912328639144093),(1500,4908912642396202648349303235002568),(1501,119857236893723),(1502,131957033476281),(1503,968376736571383955),(1504,13355929156955920621615),(1506,73450729886136926427553966),(1507,1135041812513841332),(1508,101167351849095),(1509,500184299868763656465291255862),(1510,102816485367922),(1511,1089995916138832007),(1512,1099011914909573335),(1513,1094495120471548039),(1514,990912328102273181),(1515,7674777882602323132555),(1516,134154512908402),(1517,76171182131344440615600298),(1518,6899906535768945041562),(1519,8670811983992216232071),(1520,846779546565165170),(1521,842270998262898835),(1522,76171477238698530483658866),(1523,1094477526137757831),(1524,13023964328121953026096),(1525,2039920),(1526,2039932),(1527,788210208870621322),(1528,102814740168732),(1529,1044962121572728967),(1530,8634121186418619629703),(1532,1085468127255666827),(1533,118209782145048),(1534,9298240006267967250602),(1535,131951059410991),(1536,599229175598801197092744413318),(1537,968375087236792467),(1538,1040432681274720431),(1539,114363102224523),(1540,1094492919300546707),(1541,2031731),(1542,1058442681200550027),(1543,8080516174183870578843),(1544,1884215),(1545,1884342),(1546,15503081578),(1547,1581238),(1548,1094495120404078731),(1549,846779546028318867),(1550,8966085994359584784537),(1554,1094495120403939478),(1555,1094502817254269129),(1556,1094495120404390089),(1557,11806208974138395328529),(1558,1139544311555645621),(1559,6899915548466227757198),(1560,2031851),(1561,9298253512116429856951),(1562,8966176069101918019757),(1563,73450914497709894297575559),(1564,11806425149670160719904),(1565,1099011912090706067),(1566,41875225666782005104206695762565955729),(1567,8855301948225745174700),(1568,109412398870107956040917039),(1569,4868293345967603203088656224075916),(1570,114852565058373787260248124),(1571,1099011913835569335),(1573,6936696433977169379421),(1574,828762947891437703),(1576,98967926202513),(1577,1040432681274515591),(1578,6863017558368784269427),(1579,1753209),(1580,76472638732920062094139546),(1581,65289705903524282327285908),(1582,124259109585010),(1583,932341891634380939),(1584,76169411027718040785748122),(1585,6899884020518647644294),(1586,932341891634348167),(1587,19647258389718843613388814),(1588,792727003308638254),(1589,14020088509750865256508),(1590,1982551),(1591,932341341542989959),(1592,9298262516566905512115),(1593,102814740209692),(1594,1121524414548639913),(1595,788225053955334286),(1596,842269349196734606),(1597,34155991763780352463994912),(1599,279803768724178326555694850080),(1600,119857237680263),(1601,119859250946183),(1602,66498483964537087903039633),(1603,75263159371343042257780872),(1604,66498779112442267255906444),(1605,66196547657538609962229900),(1606,55617266144289887205113992),(1607,7969817691493806317718),(1609,1044962122311082153),(1610,1982646),(1611,136354073067610),(1612,127008761061545),(1613,8855491099955487432747),(1615,574459795310133834048288792727),(1616,128658296430698),(1618,1925302),(1619,83569393803297),(1621,123155504037921),(1623,465519862336850895076083253388),(1624,8965959893569615552647),(1625,623995230898868868974619549850),(1626,9298276039463033053394),(1627,13614206068893428342816),(1628,66800715464475091397607563),(1629,1058460275534078091),(1630,136354878406714),(1631,968387729405649031),(1632,9150593986187239162008),(1633,8117553796212875042955),(1634,9298212957725321977899),(1635,1040450275608486038),(1636,138553901154419),(1637,1058470170803527819),(1638,36574175408367542557073440),(1639,8523373161384681005198),(1640,55616380669045303061651592),(1641,71032730817082911062605962),(1642,116008879734918),(1643,136354878455872),(1644,56825306493165181198278796),(1645,1139531116342124698),(1646,76471457997153916479946886),(1647,7084391982655930638369),(1648,62871558931738411075223692),(1650,1974396),(1651,37783396411922745173434400),(1652,12323321316393806856271),(1653,6899893027718841974926),(1654,1085484072322023622),(1655,9298023790046486437952),(1656,8486466158036507517062),(1657,133605830647955),(1659,1085496716705276043),(1660,623995230714383416589069009102),(1661,119311173255368),(1662,8670956116774760267930),(1663,1843324),(1664,76171477315281164759916679),(1665,70729798237272470224715911),(1667,8929206034605582499975),(1668,330794342172799683370721218246018749218966),(1669,842270998598467723),(1670,936862535571259531),(1671,1094498968694874259),(1672,8634067138824709456011),(1673,65289853522512868277403784),(1674,96768432914478),(1675,990912328505090187),(1676,58032608557890278950961166),(1677,127005875298350),(1678,13577312604388730609711),(1679,8117553796213143863435),(1680,8302021239699354034383),(1681,129205167022126),(1682,8929210537655454359691),(1683,475406758186895072525885374481),(1684,79172421034033),(1685,1843312),(1686,1058448728715903022),(1687,96768433111086),(1688,623996742166846378499186073800),(1689,8966171583096624423118),(1690,918831641232777354),(1692,73450766923757856256327884),(1694,69520134529876093897367686),(1695,70730204160229230425260170),(1696,1661864000654606384),(1697,1414215499172503602),(1699,1053963823470985419),(1700,83567246057489),(1701,35893516913776679601333252806903717948),(1705,1135030266232520905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570377,get4 s2570377 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570377 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14463a08c390f19 0x11442f183af0a89 0xb8c6a3806d086a 0x4c409a8137025e) (w 0xbf40ba84af0dba 0x134c09583190602 0x3401e814f0bba 0x1b601f83c508fe)) (q (w 0x13c2000c8f30001 0x141c0368347030a 0xc6417e830102ea 0x3423f84d30256) (w 0x53c1e285dd007a 0x11444e9406d807e 0x23b4592866d0c06 0xdac10c83c10a4e))) (q (q (w 0x1c6c39487230dba 0x4ae38e87270e5a 0x17fa09bc3631181 0x324c2db43198bda) (w 0xd8e2838b8b0aae 0x6740d0891d0001 0x6fc0ba850709da 0xb6c16e87f70096)) (q (w 0x1774093847f102e 0x86463d400195b6 0x1b9400086ea824f 0x623f85dd0256) (w 0xc1a38aff09e5 0x16b423340018002 0x26ec09b83f311e6 0x1dbc39a877102ea)))) (q (q (q (w 0x1aa20d0c6dd0eea 0x310c35286a31a96 0xebe0d9804b1532 0x1541b185ad0105) (w 0xeba1b1c00705c2 0x12c621833311e6 0x14ac0ba83630366 0xb8c36e8adb0342)) (q (w 0xc0456d8afd0602 0x2bfc28384ee8343 0x684001834702ea 0x4bc09a83010262) (w 0xe841cc86e50002 0x11fc2ee812b15b6 0x68640b852a8003 0x98c0ed827f02f1))) (q (q (w 0x86463f8b251872 0x13bc674873883b7 0xf04191817703b6 0x18b441988630de2) (w 0x1bac261865b0ca2 0x5140ba81950a0e 0xb7465781b3037e 0x137c0d08817000e)) (q (w 0x10d436e85e315b6 0x27720cac4510bfe 0x10d408286eb0552 0x5dc2d484ee83b7) (w 0xc8c0d982dc84c7 0x20cc44686f104c6 0x1bac261865b0caa 0x178c0ed8caf028a))))) (q (q (q (q (w 0x141a385ed0dba 0xe842ee847f032a 0x656228843515b6 0x1bc461c88c10e71) (w 0x194c31686870a22 0x1bac15484c30cb6 0x76e22884350dba 0x5ae12a816b1249)) (q (w 0x40ca82e303b5 0x1b448c84b30256 0x11fc1e285dd007e 0xf46a3814f001a) (w 0xec0db40018dd2 0x197c20186070012 0x75c48c86310aca 0x24cc28a84d309aa))) (q (q (w 0xdac29382eb0b42 0x1cb4394872b0e46 0x153c23f871d0e4e 0x271a01dc1f309be) (w 0xc9409482db0ab2 0x1434114867d035a 0xd1c0c5856509e2 0x179401d82fb091a)) (q (w 0x1b740a987028077 0x2cfc30a403f8e46 0xcc41e4820d046e 0x6cc233842d0572) (w 0x1b636e82fb05ba 0x10cc59f83310c29 0xf24076820d046e 0x117c0ad82b90272)))) (q (q (q (w 0x20bc42b806d082e 0xb740d982db0ab2 0x25fa036c6dd05f6 0x32641e4412b828a) (w 0x11456a8caf0572 0xb6c12781a105ba 0x4aa0cac2fb102e 0x1b940ca815b08be)) (q (w 0x11423f806d1232 0x17fc40b81a105ba 0xb740df817505f6 0x205c16d824f0342) (w 0x354c01d803f05f6 0x4006803d0bca 0x17b4424406d829e 0x354c01d800d007e))) (q (q (w 0xf4000814f0bca 0x2d3a01dc06d001a 0x143428982290366 0x62c2b28bf509a6) (w 0x325a01fc2fb091a 0x168401f86fb02a6 0x149c2f28d530ec2 0x1c843b287670ed2)) (q (w 0x11fc01d87430ed6 0x401e814f001a 0x1e82000c0010bbe 0x136465e848d1a02) (w 0xee006814f0002 0x136448789470f41 0xec05587a0807f 0x136448c8cbd007e)))))) (q (q (q (q (q (w 0x177401dc00d0002 0x1b618f8734807f 0x318a055c0011825 0x9544ac85ff025e) (w 0x1bac1d783328257 0xb8437288f30366 0x44c17181310152 0x242ff82ab02de)) (q (w 0x3845048bc5148e 0x95423f834f1866 0x1364687812b0dba 0xec37080ab02d6) (w 0xe64006814f007a 0x246401f84b30742 0xec2ef800109b2 0x156456840018dd2))) (q (q (w 0x12344fe82d912be 0xcc081400d838e 0x2e040958559096a 0x2c9c46582e102ea) (w 0x4bc17e81350602 0x240419784cd001a 0x53c25384ab0bc2 0x214a006c001038e)) (q (w 0x259a019c39f0726 0x12cc01dc411082e 0x346a98cf90066 0x2732006c29b0002) (w 0x1e8426b8d31176a 0x53c000800d0bc2 0x1e1440b86b08067 0x19d45da8ab714be)))) (q (q (q (w 0xa6c000814f0066 0xcc67c87a08067 0x2cfc0fb403d8002 0x117c0c08c1c807f) (w 0x20b448f834f1222 0xe4c29985210396 0x354c01d84b3073e 0x311a055c00119f2)) (q (w 0xf2095c4110836 0xa6c00680330156 0x2019c5dd001b 0x247c3f0403d994a) (w 0xa6c29981cb12e6 0x12cc1cf83930a42 0x33e46a9800d0076 0x601e80010066))) (q (q (w 0x52c349400d8bae 0xe1c42940338d8a 0xc1425889fd0b92 0x2ae65386ea807b) (w 0x2122097cbb10ddd 0x1f9209ac0010ba6 0x220a5ca3f009e 0x311c26c84030bda)) (q (w 0x17342e28841128e 0x4d4000829b04aa 0x54e1818c34829f 0x53c000800d08d1) (w 0x1bb425c86f0801b 0x10d404f88f30746 0xd3c61f80130032 0x3845f386dd1222))))) (q (q (q (q (w 0x28fc2ff8129025a 0x12b4182803d0632 0xa6c0a985d5001a 0x17640008135029e) (w 0x600085d30002 0x44b3803b1771 0x16142c5878e801b 0x1c542bf87168027)) (q (w 0x2ed450340138026 0xd9414a403b956e 0xa5c12188b0807b 0x4a60c48b0d052a) (w 0x208a09ac36b0cc9 0x286453b414f86e2 0x23bc41183d100e6 0x56e00b892e82a7))) (q (q (w 0x29da0b5c2050db9 0x26e432d41958e0a 0x6de02b813a8343 0x131a01dc4990075) (w 0x83453a41d7901e 0xc7c61c831d052e 0x81603983b883b7 0x2212114c2491805)) (q (w 0x384547426381be 0x10bc1368bc684ff 0xfa2136c5d3051e 0x45c5ee429b8722) (w 0xbae0ee88b28557 0xc66001800701c9 0x24ea0cbc19703e9 0xabc4fa43338802)))) (q (q (q (w 0x13121a7c1830a06 0x75c44e436390ca 0xe86666890683af 0x16da0bcc19702f1) (w 0x1e5c081419784da 0x2a21d7c13b04db 0x50a1e2c0fb0f2e 0x24c07d40998132)) (q (w 0xf261cd85208127 0x50a22fc0730ad5 0x119e29c81ef03da 0x2a2234c0071449) (w 0x12b6030813b01e6 0x130a257c2f51871 0x249c1dc44b1887e 0x71c03c820b0a3e))) (q (q (w 0x12e610c884c896b 0x13361ae83571235 0x194a26ac6831215 0x31bc34f44ef9362) (w 0x14461298be28a07 0x157a289cacd0775 0x18ec1d545178b4e 0x14ce158828e8a57)) (q (w 0x7422a2c2a5051d 0x774603838b03fe 0x301c03d805483ff 0x2cca2abc37f1286) (w 0x1aca2d0c1d100a6 0x16840e745a98d5e 0x16b65d586dc8b43 0x1bcc2e2c5870dd9))))))) (q (q (q (q (q (q (w 0x14741c889908b93 0x178e1138b508b9b 0x26c2301c10f13b1 0x6f463b4605890e) (w 0x2f7c1278bce837b 0x18461be847c8c0f 0x185603a8025014d 0x202a318c4ab1909)) (q (w 0x130a015c02b01b2 0xf8405446358902 0x31409d43e180c2 0x18fe2b882788c77) (w 0x19063ab85910e21 0x8ea324ccd51485 0x2e9a326c17102e6 0xdc4570464f8902))) (q (q (w 0x19463e683b70772 0x131a32fc3cb0989 0x62c63746658782 0x140e281820a8ccf) (w 0xb6233ac0250045 0x11e233ec2db111e 0x90208ec475023a 0x906298820b00e2)) (q (w 0x13644924681838a 0x71c5048189151a 0x19c0504683838a 0xe4c5c1803106fe) (w 0x3f413380c28d2f 0x3c44ca82788d33 0x156c25a83110d32 0xe2c0048887069a)))) (q (q (q (w 0xc4603c83b9002a 0x39a25ac2e11421 0x3f425a82890ae6 0xa9454844b5800e) (w 0x94437944b5896a 0x2410a884484a3 0x3de050801501ee 0x114c1ba839702ea)) (q (w 0x114c5b280fc8ae7 0x211234cc7b5038e 0x1344225834d1072 0x2c434c86d30d6e) (w 0x4845ae8175017a 0xee412d811f1902 0x1a661ed894300f2 0xee4229806101ed))) (q (q (w 0x3de1ed894300f2 0x13440968ce1156d 0x1e434c817501ee 0x15cc12d40f787b6) (w 0x4b61ed80790772 0xcbc20d841d0969 0x82c0508031156e 0xe2c0ff8003008e)) (q (w 0x177407b83b90bae 0x96c1ed84d10726 0x894117812d02ea 0x2820ffc22b00f2) (w 0x23f420d841d0622 0x1e434b84bb0f72 0xcd43ce43118726 0x29741888ab7066e))))) (q (q (q (q (w 0xe4c0ba853903fe 0x3dc09684d10bba 0x1e41dc825b0bae 0x8ac112823107b6) (w 0x1a5c48440f7845e 0xdc422984d10932 0x89407b85d707b6 0x210a07bc25b00f2)) (q (w 0x7fe22c812d8896 0xce40f38ab700cd 0x1dc01283b90142 0x156c086406787b6) (w 0xcbc20d8887069a 0xe4c1c585dd11fa 0x79c61f431189a2 0xc406280a10206))) (q (q (w 0x3dc1d883111706 0x178403380090bca 0xf6c0ff84d10726 0x3543d543118bae) (w 0x116608180fb187e 0x116420e80c50975 0x2418883b90122 0x17742f2839300ce)) (q (w 0xf6c0ff85e109a2 0x226a0ffc0f70bae 0x1b7462181e508e2 0x17842688ab70bca) (w 0xe0405084530062 0x134029804706ea 0x3dc2eb83db03fe 0xc462af810c83ff)))) (q (q (q (w 0x10b400484590166 0x15f401880a10762 0x2424033864d1a6a 0x179424c846d0926) (w 0x114c2f084d10bba 0xf6c0ff837106fe 0xc42033c0f70bae 0x2cc05a842f0afa)) (q (w 0x132422c80af083a 0x7fe2f0864d0bba 0x67427684d70219 0xe940f4823b0a6e) (w 0x112c2298a891672 0x22c00481ff09a2 0xedc1d980730122 0xf6c2f085dd12c2))) (q (q (w 0x179403380f70bae 0x22e2ef82a280cf 0x7d2048c2270db9 0x2ffc0fb40f78432) (w 0xd741f841f59066 0x7fe2c386f283ef 0x148a113c5f312d5 0x234a151c3810392)) (q (w 0x14ac2a0431186fa 0x11661c889e48763 0x2eb2113c2271871 0x6743ef447182b2) (w 0x4e20cec1c7040e 0x27404c4207821e 0x83410c8af88133 0x11ec461847c813b)))))) (q (q (q (q (q (w 0x12ee12a85c8896b 0x14842bd832d0a71 0x141c26e82110b6e 0x8b425d859906da) (w 0x714142825502de 0x1a02116c07b009a 0xa24549853103ca 0x12ec5cb82028977)) (q (w 0x5c1448247045a 0x8b60458049038a 0x1a4a01fc3a3007d 0x31aa25dc6f11686) (w 0x23b2295c31f1026 0x9544ba455b8432 0x1ee22b9ca4901c2 0x12ec3724397872e))) (q (q (w 0xf261c883c88977 0x17ce50c8a1f01c9 0x15ea340c11317b9 0x34720a0cc710282) (w 0x1a5e39a877109ee 0x46c60084270cb1 0x49c37146998006 0x2d1437886e50dd6)) (q (w 0x30e439b41278dd6 0x1a963168ae88d3f 0x14aa357cb450dd5 0x1b8c37b86e90432) (w 0xb8c295c6f10dd6 0x347c2ee85630bbe 0x91c5e3857b065a 0x9542e98c710ae6)))) (q (q (q (w 0xbd429546b18bb6 0x1ace37186c50dee 0x1ac416e46b58226 0xcb46388d1f0d6a) (w 0x158c1238bc70af6 0x176c2ef85dd0ba6 0x1aca358c2550ae6 0xb3c02281418282)) (q (w 0x158c2ef86b50d62 0xcb468f85db0bba 0x15cc1238bc70af6 0x1ac612a85d318e2) (w 0x269c4798113036d 0x8b410546b5828a 0x174c2b98289038a 0x1ae627a8126845b))) (q (q (w 0x1afe19685f30b6e 0x4ec04780951751 0x13c43aa80dd01a2 0x1afc35c85b70422) (w 0xc0404186dd08f6 0x12e4371409585ba 0x16dc21a86f10dd6 0xb7417184b98d72)) (q (w 0x16dc63a8bdc8d7f 0x1964599849d084e 0x25423f86bf0942 0x12402686dd0006) (w 0x59c49c40958082 0x2ccc194839901ba 0x12e225ac4b7096a 0x5bc25a847b0db6))))) (q (q (q (q (w 0x1ac404a8b0111c2 0xa14123825304aa 0x174c2ee85db0512 0x10402685df0dba) (w 0xb74171822d0106 0x16da04ac5730092 0xa1406780ed0af6 0x107c22185b681db)) (q (w 0x94c07680e501a2 0x15cc0018285048e 0xcb44ea875481db 0xd2c05484b587d2) (w 0x142428381af0352 0x1ad407685af17ba 0x174c001825508f6 0x104024804d0bb6))) (q (q (w 0x51411680830ae6 0x177c2ee8095134e 0x40c00680e48107 0x142428381af14a2) (w 0xb7443785af17ba 0x1d5406e87a6896f 0x12dc2db821109e2 0x5144d380830b9e)) (q (w 0x13402482dd012a 0xa24142825304aa 0x17742ef85730006 0x84427885c88107) (w 0x1ac420f86b4812b 0x17742b98c710af6 0x177c11686dd0ba6 0x6bc0d4809e8423)))) (q (q (q (w 0x23cc0898bdd00ae 0x1d5225bc145134e 0xde45db832f07ea 0x14242838a511416) (w 0x1b742e98bdd0d72 0x12e62ef85dd096e 0x15ee34e86610ee1 0x1b9435286430756)) (q (w 0xa6a2e4c3a3167e 0x3bc0b3429b86be 0x172414d80a50146 0x23840f5805506d2) (w 0xb7417184b91602 0x1b742e985db04aa 0x177404184b7045a 0x49a077c5730bbe))) (q (q (w 0x13d425b80ef0236 0x1b742e985dd0ae6 0x20c2ed85df045a 0x20c04a85b68107) (w 0x844144828504aa 0x8f401a8ba88107 0x1bdc35784fa812b 0x1bc437286eb0dc6)) (q (w 0x51461e89a681df 0x110c068809501de 0x1a643aa80dd089a 0x1b7400185b709da) (w 0x27c479409589ba 0x28f425a40ef828a 0x14c022804b0146 0x12ea093c0030696)))))))) (q (q (q (q (q (q (q (w 0xe8c59f81f50cf2 0x141c0d781a9024e 0x13d42d781750a12 0x6fc0e58053012a) (w 0x20c0d982cf05aa 0x174c11686dd0422 0x94c12a85df0bba 0x15cc1448285048e)) (q (w 0x8645f440838bb6 0x1cdc3bf8095898a 0x7fc3c187890eda 0xef428386af024f) (w 0x14c6038b1d02ea 0x12c16a81bf0396 0x176c2b9824704aa 0x1b742e985dd0106))) (q (q (w 0x1bba0d7c5df045a 0x1bac37186f7012a 0x2c6c37340958de2 0x49e26e8c6d024e) (w 0x24dc39a81370edd 0xd0439b41f58ee2 0x162410286e703fe 0xf2c09b873d0d36)) (q (w 0xd043734211877a 0x81463687830537 0xa6c3bf444d8d46 0x1aa410281ff18da) (w 0x1bc41e5844d0422 0x250c16e82e303ea 0x1b6a108c127077a 0x1e0a14dc11b0226)))) (q (q (q (w 0x1b9c29f8b1b0a4e 0x30e43148c6d111a 0x2f52226c4dd0432 0x33bc39984b590b2) (w 0x12d436b44b988fe 0x124425c844d0ece 0x1cd225ac47f0902 0xb8c25a8771089a)) (q (w 0x84437b829b05ba 0x174c2ee80030b26 0x84627a85df0dba 0x5d402481ed05b9) (w 0x136c27185070776 0x8441c085211996 0x91c1298255035e 0x20c2ed85730512))) (q (q (w 0x158c35941af845a 0x250c1e485f30b6e 0x72c00182dd13fe 0x8f464f813a8423) (w 0x14e403980ed073e 0x224c02a831502ea 0x394599821105a2 0x7bc26d84f10682)) (q (w 0x72c1c085211996 0xa14123825304aa 0x176c2b980030512 0x1b742e985dd0106) (w 0x7be0d785df045a 0x15402e805707e1 0xd2108c79b076e 0x1d540d880dd0842))))) (q (q (q (q (w 0x2f741088073047a 0xd62ef85dd0006 0x1cc0ff867f024d 0x1b6c0f581f500aa) (w 0xa142c9803511c2 0x1b742ee80830ae6 0x174c2ed822d0bbe 0x9540f784dd09da)) (q (w 0xb441718289035e 0x2ccc5e38260806b 0xd4093c5d30cb2 0x6bc2b98285048e) (w 0x1a7c3c4403584aa 0x7ae347862d03fe 0x222424085270ecd 0x7ac2df85bd09ee))) (q (q (w 0xdd42f985b70ac6 0x94c171803506fe 0x17742b98003050a 0x137437b81af09da) (w 0x174c11686dd03de 0xa242ed80830bbe 0xef404a403584aa 0x50204ac9430536)) (q (w 0x49c21485b70ac6 0x11402983bb0fae 0xa1412382dd0096 0x6bc26e84ed0006) (w 0x8b436e81ef012a 0x20c2ef85dd0ba6 0x95414485730bb6 0x1141678034808b)))) (q (q (q (w 0x173c3cb85b6806b 0x12dc62180ed0d6a 0xa1412a82cf0602 0x51411685d30bb6) (w 0x23cc02b808300e6 0x177c2ee8035134e 0x168425940458ae6 0x301c1cc80dd083a)) (q (w 0x4fc6578139037e 0x15c02282dd13fe 0x5144d388f30226 0x17742e9822d006a) (w 0x91c12982550bbe 0x137201ac0830ae6 0x11658d88ef0702 0x20e00180590d99))) (q (q (w 0x1bc204ac1c70a3d 0x73411940ed95a6 0x31b431286870b82 0x1bb417a85db090e) (w 0x160c2c686f50dc6 0x20c40ed8bea824f 0x160c37a82f50846 0x49c371858d0dda)) (q (w 0x6cc5c389d8824f 0x108c51f87e5021e 0x28220a0cc6d04aa 0x1bc20d7c2b10306) (w 0x5020f5c62d0fb6 0x19ac37784610466 0x245f3829703d6 0x43c0dc86dd0bb6)))))) (q (q (q (q (q (w 0x30d451f814b0fca 0x49c3628c6d0602 0x136430141418dc6 0x1af41808c35147e) (w 0x7be63682550846 0x63416080d91221 0x1b6418085ff17ce 0x11842c181ef0282)) (q (w 0x5bc0b98c6d024e 0x1bd20a0c5910dbe 0x1b620f7ca0912e6 0x86417e86d70bb6) (w 0x5dc0c1860b02ea 0x2fc20fac1b305c6 0x205a108cc6d17ce 0x25cc3be86d9031a))) (q (q (w 0x7bc2c1858d0422 0x5d2108cc6d0b06 0x1bb2116c19f115a 0xa3c34186dd03ea) (w 0x28fc48981ef045a 0x5043cc82550422 0x49c2c1858d18da 0x33c2093c6e10dc6)) (q (w 0x2dca0a0c04f10ee 0xee20f7c17502f6 0x261a0fac3bb0722 0x262a0c8c19105f2) (w 0xd4149421189ce 0xf3c6868cec806b 0x8f61a0899707ee 0x158c4ed8af70db1)))) (q (q (q (w 0x22d441a881719be 0xa5c619883909ae 0x95400487d101aa 0x1312130c7910e7e) (w 0x337c1de876909de 0x4144a1829b0236 0x160c36142858f22 0x28242fd8175055e)) (q (w 0x23bc4d184e90dce 0x12c02983cf0776 0x176c12a8c0703be 0x23bc62b42d18296) (w 0xb840288049050a 0x9540a582e305a2 0x982142c5db0baa 0x60c13982c10b06))) (q (q (w 0xa5414786e7188e 0x95405b8a79017e 0x37c21942d18012 0x1b0a17cc3410806) (w 0xbe4373858304c2 0x176c2ea82850012 0x98637585db0ce2 0x311a142cc0717ad)) (q (w 0x8f41e78419081e 0x95417c8009050a 0x30ec1168294883b 0x244c0ef8255104a) (w 0x18043b44421947e 0x10842b1890f130a 0x241688a3f05c6 0x18b461542d18f22))))) (q (q (q (q (w 0x1a9c441865b0dba 0xef41ee854d098e 0xb440a5828505c6 0x1b9c12a81550b06) (w 0xb462ea85db083a 0xc4c16885830e7d 0x3a42ed841d0dce 0x1082074c6eb04c2)) (q (w 0x19c2130cc47017e 0x2262074c5db01d2 0x244427880170a92 0x5d2168c18d068a) (w 0x2d344a882a50a5a 0xf765f388f30552 0x1076010801f1221 0x68626381a10fc9))) (q (q (w 0xee41dd83bd0a36 0x36407080170626 0xc4e20e8be7052e 0x1b9c28d84370341) (w 0x64455283bb077a 0xa540c081870032 0x1bd41ee86e30626 0x13645f3829704aa)) (q (w 0x17542ed8d0105a2 0x1b9437580e9083a 0x1432074c08b0bc2 0x1fbc278892b0b62) (w 0x11cc2e38a3e8323 0x1364492855d1866 0x2f9c00182550716 0xc044b985e68343)))) (q (q (q (w 0x1f941708b5d060a 0x68446889d90a36 0xee40fa83bb0322 0x95400e80e1002e) (w 0x10745f380050006 0x5d41808c8085a3 0x146c3f282e116ca 0x64468818117ce)) (q (w 0xc4e20e8255052a 0xc4c2ae85a31865 0x7d41dd81a10a1e 0xb4414a8019031a) (w 0xb4620e8be704aa 0x642189c4d70f39 0x9fc18981a1031a 0xee40fa83bb099e))) (q (q (w 0x30cc2ee841d04aa 0x6465f382d10bae 0x19f20d0c0191961 0x15d42e38905185e) (w 0x9542ae8c330b4e 0x6840c886e485a3 0x1ec20c8c0e90116 0x22189c51103be)) (q (w 0x23bc18c43dd8f62 0x17ac50482d109b2 0x72c025805305a3 0x52c2fd8a0903be) (w 0x177406e88428843 0xb42211c9a7028e 0x148430286f70606 0x15042928c730dd2))))))) (q (q (q (q (q (q (w 0x17ec3ed82190c4a 0x1b8c0f5867900a2 0x4140a582e30236 0xb84024820b0dba) (w 0x1bc4504829704aa 0x108417081130846 0x7ae12a8285077a 0x51c2ee8b771085)) (q (w 0x120c26242d1934e 0x203437b85d70dd6 0xc0e312862b0c0a 0x834210c4690db9) (w 0x1ba4181831f1872 0x95416886f118e6 0x4141de814b05c6 0xa14371811b0226))) (q (q (w 0xa160f5828704aa 0x1f5c26c842b1249 0x1ff40ba42d18776 0xeec168818309d2) (w 0x252c0ef804b00a6 0x52c0f582851226 0x244c0ef822c83d7 0x15742e38c3283bf)) (q (w 0x1224309422d84aa 0xeec11684e902ea 0x9bc0ef80510092 0x7ac14a828f033e) (w 0x34fa0f5c2550296 0x236c3d6886909d2 0x67c13981750aa6 0xcb414a81df0232)))) (q (q (q (w 0x9842d385c70ff2 0xa1612a828f0012 0x21a403f83db1349 0x181437b42d19072) (w 0x28c431286e90d8a 0x51404984d08607 0x1fe420c82850606 0x41408c80b10bce)) (q (w 0x77c2e3890f0602 0x169c160829705c6 0x24130827302ea 0xa54147819f03d6) (w 0xcb4168409384aa 0x2c62d385e70ff2 0x175c4d38d190de1 0x144c14b80690162))) (q (q (w 0x46436e87ad09d2 0x28fc2ff8c1b186a 0x9cc2a981750126 0x5dc0f5800904c2) (w 0x95414a828f033e 0x28fc67980088127 0x9541478093045a 0x2a34504409383d6)) (q (w 0x4ea058c925045a 0x25c3e6808d0256 0x1b8c055852a811b 0x25a4195857d0bba) (w 0x146c3eb807f011a 0x60c36e81d11042 0x247c1718a090d06 0x14442b180af01aa))))) (q (q (q (q (w 0x171c630831302ea 0x98413b80b704aa 0x24c1ee80b10012 0x169c421407f83d6) (w 0x247c004826100fe 0x64437281eb0126 0x28fa03fc0e90116 0x954147829503be)) (q (w 0x24e1698c0e811b 0x1f41a183710775 0xd601a828c812f 0x2ae19583f515dd) (w 0xd2058c2530515 0x24b2074c1810562 0x4ae5c883db07ea 0xf720c8c683051d))) (q (q (w 0xc2426c41d18296 0x21c20efcb0707fe 0x336c4d341eb840a 0x8dc15c8324845b) (w 0x94e01986e2846f 0x8520b1c163046d 0x8e41a74215854a 0x9860b08630846f)) (q (w 0x17d2139c8731a21 0x59403342858652 0x2565cd809480cf 0x502041c16f0105) (w 0xc0f541418092 0x7ae0ac84ac82cb 0x502145cd091275 0x1c5be41418006)))) (q (q (q (w 0xa2e1a0828a8573 0x342a168c80d0cc9 0x333c57f43038236 0x2c6c59583410006) (w 0x41462543099642 0x1b72189c46b08ca 0xd64108434f82f6 0xd6629388088423)) (q (w 0xf76376858d0dcd 0x20a1c2c3910709 0xb142af44198092 0x1bac25886f4858b) (w 0x48402181428847 0x26cc09e4121824a 0x1136182848c886f 0x118656581a915b9))) (q (q (w 0x1b8437b8a9d0dc5 0x177c15444698dd2 0x3a40ba446b8dd6 0x120e467812481d3) (w 0x122620182590ac1 0x492256c3670f9d 0x1341c644b18092 0x140038080896b)) (q (w 0x51409f89a68103 0x1b8c69486f0896f 0x3342234c4690973 0x3b437544bb81ae) (w 0x1f0432540ed8dca 0x514154802f099f 0x139e06b80c28553 0x11f2090c1210279)))))) (q (q (q (q (q (w 0x2552204c47b0812 0x72428144ef85d2 0x30140c480d5132a 0x2e5429144fb961a) (w 0xdfc5bc45038a3a 0xdde1bb8a188a13 0xffc4af83831199 0x724120450d89f2)) (q (w 0x1ab415086f48483 0x144614b8b770a1f 0xcd41e78d0d07a9 0x146e2eb87a687ab) (w 0x2cc1678b6701f1 0x2c4418451d8172 0x3252058c201174a 0x14087844d19ba))) (q (q (w 0x269c5c6830513fa 0x11362ec85d718a2 0x1bd20b1c2f702c5 0x1aec50f89ab060e) (w 0x29c04f8209073a 0x2c4628802f02de 0x31401784bb0206 0x2e340878a9b05c2)) (q (w 0xaa4058410398a2 0x67c61785e707c2 0x147417081030576 0xbc2268b8d021e) (w 0x31440b189a70dd6 0xaa44ba40b1828a 0x24062813900c2 0x1d40388cdf091a)))) (q (q (q (w 0x5140b189a70dd6 0x67c136813c8207 0x2e34104810f018a 0x29e628802f014e) (w 0x58c4d380b10206 0x29c5bd40b1828a 0x2e34003802f02de 0x192c42140a798a2)) (q (w 0x43c062826108a6 0x58c017816f062a 0x2122081cc51171a 0x2d3c3d88201145e) (w 0x2e342ee8103014e 0x113462881450162 0x2c62468306814f 0x17942ee81470dea))) (q (q (w 0x29c5c68103800a 0x5f4058426d98a2 0x1bac23581490dea 0x2c60538c5104da) (w 0x1bac3d382fb0291 0x5ec0bf8c1282fb 0x1774424417b955e 0x210a154c03d04db)) (q (w 0xaa615482f78bba 0x5ec1018531059e 0x17940a382fd18a2 0x5c4058417b82fa) (w 0x5f62ee86708163 0x1bb40be86270f4d 0x177c3ac82be85f7 0x40c3d3808b064a))))) (q (q (q (q (w 0xbec25488810012 0x2c60bd80b1028a 0x15c16b826b0271 0x3252081c113038a) (w 0x3144127c247049e 0x25644ba426b8162 0x7f415442bf992a 0x1e9c081826b05b2)) (q (w 0x514058822f18a2 0x93c16c40b182f6 0x51c0a48a5a8207 0xad45a940b18162) (w 0x8bc0b18a87064a 0x1eac0c486708293 0x58c445884882c7 0x6e42ee8b8d0406))) (q (q (w 0x2c40a489a702ea 0xfcc5ec4163828a 0x5ee24389bb0afe 0x1bcc0c883ff1061) (w 0x4b426841918afe 0x2dd40c882e0825b 0x1bbc0bd86e90126 0x1bc444086f705c6)) (q (w 0x178437285dd0dea 0x8be2af83068323 0x1fa454d89bf017e 0x1bd416181f30322) (w 0xe5c05241918bba 0xf6c12d807904d7 0x9dc17f826f0322 0x1b140b1817304d2)))) (q (q (q (w 0x5140588149134e 0x1e463c826a82c7 0xe220c8c3db04b6 0x18e1cb806300b2) (w 0x12d448488910011 0x2a4052803100e2 0xe2212dcb550c2a 0x18c12d83df1102)) (q (w 0x25d2031cb550322 0xf8c4848d330256 0x1bca095c3df1722 0x1a44035819b0aa2) (w 0x17e40cdc685020a 0xdac24388c1043a 0xbd4119812b0dd2 0xf9c37885d70dee))) (q (q (w 0x1bbc37281490dc6 0x66c4dd425b96aa 0x34ac0cdc8c1043a 0x1ba437782f5090e) (w 0x5243718cff16aa 0x2204004421d8dca 0x96c30a821d170a 0x644362816300c6)) (q (w 0x5140588149134e 0x2c40b880a680c7 0x58e243819a814f 0x18b44468b470635) (w 0x4b20c8c68f0d16 0x1bd40c885c108fe 0x1bdc0a486e30bba 0x8cc0b186e90256))))))))) (q (q (q (q (q (q (q (q (w 0xbd437286f10dde 0x4ae0a486e30dee 0x7cc09587e90205 0x8c410685d70586) (w 0x2122081c06718a2 0x4ae0fe85dd0bf6 0x1d426c818b0415 0x46437980090aba)) (q (w 0x16f437488b70236 0x177437a819102f6 0x4ac17086ef0dee 0x1bc410681490dc6) (w 0x9a417180670dca 0xbfc37b823304ee 0x30c2095c23118a2 0x18c081812b0bba))) (q (q (w 0x2c40a486c5134e 0x2ff2031c0a7028a 0x314416c80090c0e 0x2d544ff8adf0462) (w 0x40e16181f30fd2 0x2d644248a230c7d 0xb6c0878009057e 0x29c55789fd049e)) (q (w 0x2c403180cd02e6 0x178c5f785348257 0x6e402f81f11836 0x27f40958c5102ea) (w 0x29c5578103028a 0x314103410380c6 0x9e42ba82be8257 0x4b41528848825b)))) (q (q (q (w 0x91c424412d8ba6 0x27f40878009025a 0x4b655785d3019a 0x1bd4096806b060d) (w 0x2912096caaf0ba6 0x306c0048075004a 0x27f40968c5102ea 0x29c0318aaf0206)) (q (w 0xb2a031c1450162 0x319a053c5c10c3e 0x1b7434988f3036a 0x1b8c0348afb114e) (w 0x100c17c85188163 0x2adc268410384ae 0x2fec22588e511ce 0x51401981510d5a))) (q (q (w 0x6d410b80b11172 0x2bec45386dd0d26 0x208a019c31700d2 0x265c20881231a1a) (w 0x7340be40b18682 0x1b8443d8032825b 0x22c03f81030dc6 0x652019c6ef074e)) (q (w 0x163c22486ed0162 0x4b401986df1092 0x24240008ab7094a 0x1e5c47e89968067) (w 0xd0447783b907a6 0x2692058c5dd0ce2 0xf4c22383351506 0x2c409680330652))))) (q (q (q (q (w 0x111c69c817c8067 0x448484950926 0x2e62019c2f70066 0x2c64c18c050496) (w 0x177460580330de5 0x5262ee8c0a825b 0x3ea0b1c36b0755 0xe920bdc10104e2)) (q (w 0x2cc09d419b809a 0x15020e6c25f017a 0x13453b41f19a82 0x7f63e288230772) (w 0xa84363808b0d95 0xacc6294207853a 0x91e4758000843b 0x1aaa127c0051609))) (q (q (w 0x22c6524207840e 0x22ec40f86ef0dc6 0x1bc417784910796 0x1b140448bff0dee) (w 0x2dc41c425b8dd6 0x135c679425f84ae 0x9c64bc8a5284d7 0xa761fb8445085d)) (q (w 0x1b72140c1b50501 0xffc4e342a980fa 0xafe3fb8a9a856b 0x2b0216bc2b31899) (w 0x16bc53d42db8702 0x1fd436e42ef89d6 0xbfe13a813e85f7 0xc1e003805701a2)))) (q (q (q (w 0x1e9a18bc08b0dc5 0x25344d6431b8116 0x23442a480171792 0x6341a28a731256) (w 0x25d2192c37d12c2 0xd21c4c3a700fe 0x22c47943978b62 0x11366a4869287a7)) (q (w 0x253a229c3a700fd 0x6341ee437386e6 0xdbc3bf42d785ae 0x5b42c6876d0e4a) (w 0x1b820b6c6e70bde 0xba45f6446b8712 0x123627f8a72890f 0x2a2c64d836911b1))) (q (q (w 0x90c36e83bb05d2 0xa341e380170f1a 0xc4a685b10ba6 0x1ca453684d314e6) (w 0xd140c68b610f02 0x33140bc44a5891a 0x11ac61c8a2b05ca 0x150c33c862d1066)) (q (w 0xef425282191386 0x1b7444c831703aa 0x38418d824b02ea 0x314c14683c7002e) (w 0x25342d885d30bba 0xc1d3807f16c2 0xd140c684df04f6 0x75653984f50a0e)))))) (q (q (q (q (q (w 0x29b40ea832509b9 0x27ec1458d0685cb 0xc960c68003123e 0xb9419281d512e9) (w 0x1450241d5891a 0xc960ea86ec85cb 0x11a21e3c0171179 0x176c045846b8ba6)) (q (w 0x1b9c070890307fe 0xc940ff858d08a6 0x32fa0ffc5db0d42 0x7fc0ea83dd01c2) (w 0x9fa0eac5dd0dd6 0x75418d82d708a2 0x116457541d58bba 0x1dc1a187eb0f9a))) (q (q (w 0x36458a8145004a 0xb5e1528c8c83ff 0x33c07d84170131 0x17c0f280a10f9a) (w 0xce422e4099948a 0xac5198023019e 0xb5c04c81750302 0x1dc01281ff134e)) (q (w 0x754045814507a6 0xc681402b81b2 0xae015831a8133 0x276405f80bb0119) (w 0x1482046c255124a 0x18420ffc381180e 0x34f212ac0bb016e 0x302a18dc00300f6)))) (q (q (q (w 0x112c0a282ad0566 0x1bcc04589a7028e 0xf8c1ef832f053a 0x51c4d380dd04a6) (w 0x301c02a42ad8116 0x1cc4a1837500b6 0x30242d98a5e80b7 0x83410c8d14864b)) (q (w 0xf4e0b888fe8673 0x2a7c2e5805105b9 0x32d44af43ff90be 0x114e00e8b30882f) (w 0x9c60c682710525 0x6b627681ad14a5 0x10ca22ec9891201 0x3f2246c4030fa6))) (q (q (w 0x2fc05a8c61115a 0x30c0638c60894b 0x203c33240c3894a 0x267428f40c78fb6) (w 0x25604a8394894b 0xcba1cacd270de1 0x176c37a44b583ea 0x12d227fc58509db)) (q (w 0xb142db44b58682 0x146612589d8858b 0x1f9228eca7d0989 0x71c04a451f860a) (w 0x86c425865e812b 0xc461888cd28437 0x554150843f03ad 0x11fc1b183aa82ab))))) (q (q (q (q (w 0x75e23e847906d2 0x9e606682b704f1 0x20e2150c2b3051d 0x14c289426784ce) (w 0x14c35b42b78776 0x28ba1a6c34d0fae 0x6243d143638312 0x148e12a80088757)) (q (w 0x14ae48083cd14cd 0x301416c81e51701 0x2412296c1890406 0x22c0e9800901aa) (w 0x157c2d388e883a7 0x150642e8a468a73 0x7f21eac32b07a9 0x102c5c545498682))) (q (q (w 0x22342ca853e8a9b 0xc7c0c886290b7a 0x15465b086f28323 0xf440fa806115ad) (w 0x127450c8d388abf 0x2c1c379449d8942 0x125e24b84788ac3 0x15ce0008c271211)) (q (w 0x71c55c819d19d5 0x93e12786f2833b 0x268c56a85c71219 0x96612c8cf30aba) (w 0xcc22582ad09a1 0x17740a288431092 0x3142019c9a7028e 0x157660289830496)))) (q (q (q (w 0x11c5c880511911 0x1b721c3c3df070e 0x5441ca457580e2 0x1b8c37b86930dc2) (w 0x8cc37b41518d5a 0x79c0f289c4872b 0x1656038894883cf 0x16861bf8a0b1985)) (q (w 0xdfc68b8d2108e9 0xcd455481648b47 0xdfc2d189090c5e 0xa8e15183108b47) (w 0x1bca125c24b0de5 0x15dc37943118ae2 0x135e26b86f28ae3 0x1bca2bbc54f0af1))) (q (q (w 0x153c26e45798fee 0x15562aa86f289bb 0x1bca2acc5590de5 0x153c20545538aa6) (w 0xfde1fb86f28817 0x1bca1fdc3fb0de5 0x153c20643fd87fa 0x101620286f2881b)) (q (w 0x1bca201c4030de5 0x95c379456f8ade 0x169e2a7862084af 0x136a2dfc8eb0de5) (w 0x249437944db8a9e 0x171e4a586f28b83 0x1bca2e4c9110de5 0x153c4ea45cb931a))))))) (q (q (q (q (q (q (w 0x21604286f28b9f 0x1bca2ecc9190de5 0x1e4c37945e394c6 0x17ae52f86f28bcb) (w 0x1bca2f7ca470de5 0x2aec37945f394ca 0x17e653786f28beb 0x2c8a301cb0b0de5)) (q (w 0x2c2437946078a9e 0x18562a78a128c27 0x1bca310cb3b0de5 0x2b6c379462792ae) (w 0x18be2a7889e8c53 0x1bca318cad50de5 0x2d6c379463f92da 0x198642d86f28cbf))) (q (q (w 0x1bca33ecbd30de5 0x2684379467f97a2 0x1a2e5f386f28d07 0x1bca34cc9470de5) (w 0x2174379469b9412 0x1a7e4f086f28d3b 0x1bca351cc470de5 0x2c0c37946a59486)) (q (w 0x1aa660c86f28d4f 0x1bca355cc370de5 0x309437946b19852 0x1ade61686f28d67) (w 0x1bca35ccc330de5 0x14a437946bb9042 0x1af64be86f28a53 0x1bca35fc9d90de5)))) (q (q (q (w 0x180437946c1953e 0x1b0e3e886f28c03 0x1d52086c54f0219 0x78c37946c78a9e) (w 0x1b262a7877a83c7 0x1bca0d1c54f0345 0x153c59a46cb9966 0x1b4651c86f28d9b)) (q (w 0x56a36ac54f12c5 0x153c4cd415b8a9e 0xa2e14586f28daf 0x123a15cc2b90de5) (w 0x153c692448f8a9e 0x1bee67986f28df3 0x1bca009c54f0025 0x17b437940018002))) (q (q (w 0x1c0e69986f28bdb 0x1bca27cc4f90de5 0x17fc379414b8296 0x1ae03586f28bff) (w 0x1bca385cd390de5 0x153c0cb47159226 0x145e28b86f2832f 0x1bca324c6490de5)) (q (w 0x1fc379471796c6 0x6be0d786f280ff 0x1bca11ec23d0de5 0x74437946058c0a) (w 0x9762a7825c83a3 0x1120efc1df0de5 0x68437940458a9e 0xbe617c86f28343))))) (q (q (q (q (w 0x1bca20ec41d0de5 0x153c204471d94c2 0x143628686f28813 0x732123c2470de5) (w 0x40c37941cd8a9e 0x122624486f28207 0x1bca1ffc3ff0de5 0x1464379451f8a3e)) (q (w 0x9ae13586f28a33 0xb92246c48d0de5 0xb1437942e58a9e 0xafe15f86f2858b) (w 0x1bca390c9170de5 0x97c379429d853a 0xc9619286f284bf 0x1bca20bc4170de5))) (q (q (w 0xad4379408d811a 0xee2a7803a856b 0x1bca058c0b10de5 0x14e437946198c32) (w 0x1cbe43486f28a73 0x15322a0c5410de5 0x1274379454d8a9e 0x153e2b986f2893b)) (q (w 0x1bca12cc2590de5 0x157437940338066 0x152e2a58a888abb 0x15ce318884f05b9) (w 0x16f2318c28316e9 0x161436f461f8c3e 0x2b64092813e8de7 0x1ce61948cc08e6f)))) (q (q (q (w 0x1b7239dc0f30141 0x17541f4473d9796 0x1d1605e8bd88e87 0xaf23a4c1e5061d) (w 0xdac1d842bd84de 0x1a1c2de43b18a4e 0x1264000474b8c4a 0x1d3e26b80948e9b)) (q (w 0x2a20ddc1bb18bd 0x2c4211ac23500be 0x2c623aac003163e 0x125c116435786ae) (w 0x1bec05c86b2845b 0x1c3a05cc6030ac2 0x15fc39f44978612 0xf0e1e184c68c07))) (q (q (w 0x1cfe43d88f50e81 0xb923a0c499176d 0x229447942e581c2 0x1d6e2c382828eaf) (w 0xfdc67686a108d5 0x10ac3ad858700fe 0x55c1d38009009a 0x1bb404586e30d26)) (q (w 0x5c05d87a30dea 0x121c45c475b87ba 0x1fc60a86e1036a 0x55c10b815f1086) (w 0x1a404586e30d26 0x5dc10d44878dba 0x33f423d892b08fe 0x176c37888970b9e)))))) (q (q (q (q (q (w 0x55c25f8ae300d2 0x2fec0aa86f50682 0x13441183bd0d26 0x109c36e86e30012) (w 0x1d6c1d38017090e 0x86e04580bb15f6 0x5dc37884f503f1 0x7e658d8a691496)) (q (w 0x1bd40fc821b09b9 0x208c1de8bfb02aa 0x5c2438009009a 0x22c37182170eb6) (w 0x2ec57d86dd0d26 0x11aa0fcc069074e 0x7e4141807f047a 0x2fec1de81550dea))) (q (q (w 0x1d6c24384271046 0x1a4c04586e302ae 0xe9c36e8009009a 0x55605d801715f6) (w 0xe9c03f86f90819 0x15742ed889682af 0x293430488430566 0x2ec20684070656)) (q (w 0x2a1433c41f987ba 0x149c17482190a7e 0x16dc37b86f109ea 0x210c15985d30bb6) (w 0x22c37186dd036a 0x103420981f9182a 0x1b841ee8ac3080e 0x7e605d8a4d02ae)))) (q (q (q (w 0x7e40a080531639 0x2ec57d8877149a 0x264c04c421b87ba 0x3941c4801f0ad2) (w 0x2ec57d88770436 0x754421421b87ba 0x55211ec0bb01ca 0x1bac0b283bb0f9a)) (q (w 0xfec526837f0436 0xe260af823d03f2 0x85c58e81051009 0x6d41bf869302aa) (w 0x2d2c60a821b0dba 0x142436282e70dd6 0x57c1ee8389066e 0x1b8404586e303f2))) (q (q (w 0x2ec11e8a4d02ae 0x55c039865082af 0x29341ee81f907f6 0x210c2ee815f047a) (w 0x48c2a4817c82af 0xfda0fcc157084e 0x7e60ab81f90292 0xce427a86af0a39)) (q (w 0x14c14385b70ba6 0x1bc40398153008a 0x15242ed83bd07e2 0x161c2bf86ed0dea) (w 0x1e9c375827f0dc6 0xfdc20980dd0116 0x7e4195832d07ea 0x109c05d827f0012))))) (q (q (q (q (w 0x1f34102404582ae 0xf543ea8cec82a7 0x85e1d086f4840b 0x21dc36e821b8ba6) (w 0x54c35081510dfa 0x14420586ef0e2a 0xdfc1c08053009a 0x7e43d386eb0dc6)) (q (w 0x81437880dd0116 0x109c13f8009008a 0x5460ab842b0176 0x7e437581550775) (w 0x54e0ab842b02a2 0x55603987cd0769 0x24022815102a6 0x55c213827f0856))) (q (q (w 0x6d465040458176 0x136c2c387250546 0x24ac1fd832e82a3 0x23441e381f509ba) (w 0x4ea0a9c01709e6 0x1afa0abc04700a2 0x5740ab41f58512 0x6de0ac81b683f3)) (q (w 0xc7a11ec7010e3d 0x21ec38d427f8dfe 0x11438442878e7e 0x39c00f801d02a6) (w 0x1c220a9c0450176 0x5c1dd838b0aa2 0x740018407065a 0x39c00f8153081a)))) (q (q (q (w 0x329200bc0450176 0x2ec2f8401d808a 0x5c21583bb01cf 0xa265f686f482a7) (w 0x1140a98ac1092d 0xa0c26e83f50856 0x1c3a0a9c01d002e 0x54c1bf8a8d1636)) (q (w 0x5c022828309ba 0x1146094153803a 0x65449584b48547 0x10ac21381fd151a) (w 0x23cc1708468832b 0x156442385df0ba6 0x14c028835f1496 0xef437588ef096a))) (q (q (w 0xcae1fb87cd079e 0x13940cf85b7108d 0xb8c16f418f831e 0x2d1437b823f1182) (w 0x19bc42385d30d0e 0x63c27884f50a86 0x2c845ff85590aa6 0x12457d804b0dba)) (q (w 0x654001832b00d2 0xfdc1e787cd0de2 0x11436f81530176 0xef4375801d0dde) (w 0xa8c215842703fa 0x7602288e3002e 0x2ee0a28157134d 0xdd40238ce1065d)))))))) (q (q (q (q (q (q (w 0x54e3e6807302aa 0x48c1fb85dd0025 0x10ac02280e70772 0xfda073c01d002e) (w 0x17740b281230026 0x39c00e80170856 0x68c5624157808a 0xf641fb84dd0bba)) (q (w 0x2b041dc80530246 0xc0ab82db00f6 0x5c215801d01ce 0xdfc58e4017808a) (w 0x23b432b89ee803b 0x11143e440538796 0x5c54040e78852 0x63e29886dc82af))) (q (q (w 0x20cac08b182d 0x1d5438741fd8816 0x32e409f423f89ba 0x12840fe405d80ba) (w 0x33409c42a3865a 0x1b8c25c831e85b7 0xc7e031879485bf 0x5cc1538a370069)) (q (w 0x265c00b8cc68657 0x33b21baca190673 0xdf419c83410f3e 0xe2e0c285508713) (w 0xc221dac4490671 0xc2626b83390bea 0x5d21eac5d30129 0x71c35b8b6b08c2)))) (q (q (q (w 0x208a0e3c4d70e9e 0x1f221ecc3390f2e 0x101e1a083390882 0x24b2195c32b01d1) (w 0x2ab4035440d897a 0x24e40f2823a8827 0x2a2427887a0884f 0x3c00d81a10152)) (q (w 0x44c004815b0032 0xc3c621810f022e 0x7cc213817102de 0x58422480610652) (w 0x24e2214c5e10bae 0x10a44e281710c9a 0xca40f981610bc2 0xf72214c061065a))) (q (q (w 0x60426b85c9123e 0x1a2c074817517ca 0x13642f688428303 0x1a2c074818117ca) (w 0x147c17e8301102e 0x1342074c11317c2 0x28dc00441818932 0x322230c1cb0382)) (q (w 0x108c35640c987f2 0x12cc20888f887f3 0x108e22686e28823 0x11a2226c30704c1) (w 0x11ae37584698d42 0xcca115c22b0db9 0x1174286433381be 0x2aac62a445d8506))))) (q (q (q (q (w 0x125e3e68cba890f 0x10b4039890103ed 0x23ba0fbc3bb0766 0xd0453d44bf959a) (w 0x192c0d580fc8a3b 0x576062844b02ba 0x1b0426b8051164d 0x20e436e41ab8396)) (q (w 0x14fe06b88f88a3f 0x15262408811144d 0x33722aec44b085d 0x15a60038005021e) (w 0x139a2f8c0d7085d 0x3a438a45f58806 0x123606f848c81d3 0xffa0fec1fd16d1))) (q (q (w 0x5cc0f343ff8396 0x19be228867083cf 0x185c11e85d30729 0x1b7461c899f0c46) (w 0x1caa11ec6e70b06 0x21ec2e986c505ce 0x1b8c3738583047a 0xedc32883bd0746)) (q (w 0xdfc2c686ed0d82 0x12402781050dce 0x45404580330de2 0x1b741d3807f07f6) (w 0xeda0a0c2830282 0xdfc0248141079e 0x176c421414187f6 0x20da11ec37f0b7e)))) (q (q (q (w 0x1e543d387570f9a 0x51401985090932 0x73a1cac0070006 0x1542ab80a303ba) (w 0x125c0aa805706b6 0x28e1bf80730f9a 0x24ac26281771095 0x5b419b83b3077a)) (q (w 0x1dd20aac3a700fe 0x55427b872309de 0x1bfc36e83a700fe 0x189c36584d482ab) (w 0x74034807b02aa 0xe9c03f84a30146 0x8f423f80450b7e 0x11f41fd8317072a))) (q (q (w 0xca4045837f08f6 0x183c10386d88147 0x1b8443084fd05ce 0x24ac2e980d302ee) (w 0xcdc1d9879706c2 0x1ec36e83dd0dfe 0x1fc045800700d2 0x740398169074e)) (q (w 0x16fc19480a3097a 0xc5c1ca823d008a 0xdfc23d847d07f6 0x1efc3f940458116) (w 0x1cc37f827f0c46 0xe7c0ff8b1d00d2 0x14241978609050e 0x1fc0228683147a)))))) (q (q (q (q (q (w 0xe5411e85bf074e 0x11ec23e83fb062e 0x592022c08b06fe 0x7403d83dd066e) (w 0xfec02281231212 0xdfc23e847b0b7e 0x1241bf879a808b 0x4dc39340a3808a)) (q (w 0x55638d87290e5a 0x1c08e83991285 0x4541d3807f0282 0x295420c4169808a) (w 0x59c2a38ba1141e 0x7ec29088f901ba 0xcbc2ec84d9167a 0x124027808b02d2))) (q (q (w 0x28c484837f0f96 0x5040038115023a 0x59e1d3807f008a 0x188c26281db0e69) (w 0xb2430e8617101a 0xcc08286f102aa 0x1f2c143890908fe 0x21dc36e86c10116)) (q (w 0x2f6412183bd009e 0xedc1cc832f0836 0x28c1bf804902ce 0x1fc0038115023a) (w 0x28e0228141074e 0x1b9c05185db0fb1 0x114024816711de 0x103c57a404586fe)))) (q (q (q (w 0x57c1a08339040a 0x171402240a3808a 0x21dc2e240a38146 0x506024804f008a) (w 0x1c943bf82191569 0x1b9c47787c302a2 0x4141bf85890b0e 0x1b7405180450092)) (q (w 0x50604586e30282 0x51c1ed80670149 0x5040a289a704a6 0x10e04580490086) (w 0x1bb2033c149134d 0x57c12d86f5076a 0x1a4c370857f0b0e 0x114039807b0dba))) (q (q (w 0x76021801d0146 0xdfc021c07b1639 0x7da0a0c01d022a 0xdfc2d08329066a) (w 0x54400b86d482a3 0x11436380450006 0xdfc003840882a3 0x55600e8115008a)) (q (w 0x5440aa83d908f5 0xdfc00e81150282 0x4dc664401d8146 0x328437886dd0dc6) (w 0x12c3ab82dd05c6 0x22c0038b1d0b46 0xc19380a308fe 0x11ec02286f907b2))))) (q (q (q (q (w 0x10c00e811b06fe 0x761bf801d0236 0xf642188a190ce1 0x2ac23d801718b2) (w 0x46c32c8043904e 0x74022837f0df2 0x1024021847c8147 0x74022837f000e)) (q (w 0xee41ae842c8087 0x2ae3178673066a 0x2ac23a80170c0d 0xdfc003800311de) (w 0x124051801d008a 0x10e022815f0086 0x13c43b85d30d91 0x74021807b163a))) (q (q (w 0x20c400ec37f008a 0x1bdc25786c48087 0x162c2df40458dc6 0x7436f837f0086) (w 0x7600e8c128147 0x10a055c5db1815 0x28c024801d11de 0x2254004401d86fe)) (q (w 0xa0c23c4043803a 0x50624480b88147 0x2a920a8c02508b1 0x15644db407d80fa) (w 0x744147415589b2 0x1a9a0b3c0ad0d16 0xc340a1416989ae 0xaec643416d80be)))) (q (q (q (w 0x7761338b0c839f 0x7de112822311e5 0x7ee06d802502f5 0x7fe128831117b1) (w 0x254a102c451108d 0x344c217420781b6 0x39c19c40d381a6 0x36c01640e78f8e)) (q (w 0x100c3a2402d889e 0x108c2148ae48447 0xc225890108ba 0x28c47b82b50cfa) (w 0xa0c0ca8033176e 0x23cc0a887c0847b 0x51427c823d0f4e 0x54615a867d032a))) (q (q (w 0x2ed4505844f0f4d 0x654019867d02a2 0x269c1428a0a82a3 0x2a5211ec1950f4e) (w 0x24240a3833d01b6 0x8f60ca823d0932 0x1b74068842910fd 0x28405480750c9a)) (w 0x18422085e1000a 0x112c0a384231202 0x6540a2823d09a2 0x4a3))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,995415378846400626),(6,69521389070625237620080840),(9,16644489331),(11,14161666199),(14,14698537099),(21,1008920128266493985),(22,7933005263191407755399),(25,105563586183201),(26,1121499123901980838),(27,4381495706021814894946548746158214),(29,8523409193480435769459),(30,7932924208295196278922),(31,91282754745906969293742122),(33,1058466873409659014),(34,96723363592960381536296992),(41,309519165923789312967666040849),(45,936862535705043083),(46,507612241893141447603477659787),(49,102816082436129),(51,105563586191393),(53,6936818041063652671602),(54,96722330575259264895811616),(55,2877773149089082458118),(62,968387731083411591),(63,102816619053134),(64,113259563843727),(65,53199119357152700186869899),(66,9335020892325443477618),(69,1581239),(70,8338910223695779127410),(72,132503030833198),(73,8080525187430506422427),(74,9298240006267967332527),(75,8080642292017880490119),(76,8634008573885799587975),(78,747675611052908593),(81,990912328974418034),(83,37782916774041237999403034),(85,1974387),(86,102816619585650),(88,8892371076209278574706),(92,8338914727845095194738),(93,67707963380147953391984673),(97,343040518906877851178566094303334310789267),(99,279803768576604373966018437152),(100,64987621918987124745617555),(105,534855082637749314326195486856),(115,1040449725315358862),(116,842273747042017394),(118,72543814246012679077756942),(119,67706930240855147390500897),(123,11142342363015744405542),(127,569517102945257196904988704902),(129,8634044614227690414194),(131,1044962120432017454),(134,16644751475),(142,8117553796211801292946),(144,544759510679549847462585991314),(145,123709286916303),(147,7084112724291507142688),(148,4685689757393953241241532473016346),(149,56826413324833400894414988),(150,1843421),(151,128657490829387),(154,267427390608980068933149515790),(155,309519165923766780676683456544),(160,8338914727844826472562),(163,105563586494497),(164,1843315),(165,846779546564911218),(166,85771571437601),(167,8523382168583667310797),(168,8080642292562938183713),(169,64080706283422559432220811),(170,70730536237639808068935794),(171,972895730905194647),(173,981902925864427635),(174,68010010214469245141696659),(175,1753203),(177,12322906976431257542670),(178,936862535235518603),(179,846779546632380530),(180,71032915243979706371031154),(181,792727004046802990),(182,76472675437228434505498769),(188,6125540257300004097690147737665578),(189,7969808679346279465096),(190,1884385),(192,8302021240248908120221),(199,96768164454446),(200,309521583996838996413585424416),(202,193),(203,616564265231618840321659682931),(204,2031809),(205,71334740861516985543000203),(206,1058448728514576526),(208,842273745229897842),(209,74962256293718162583183475),(213,76171182131349937166835826),(214,9150666051479267647654),(215,9187518983037898793074),(219,66496713050082214595928203),(221,932341891634405515),(222,1058442131310518414),(227,8855495628299160641650),(230,544749838977813500052443857011),(231,75263159303789047847223432),(232,6936818045460558168178),(233,5030616993865876554747850454548614),(234,136903090692231),(235,542281211494560396289652293646),(236,896306371543924372040243961903),(237,96722588789153246367678496),(238,1040432131384664214),(239,70730241089731879131857010),(240,39216688545572550453213186462837874828),(241,1058472919582482546),(243,66498742295524109997809816),(245,4462667441652123926058495919726737),(247,70729023460508926341406892),(248,34156139261156903793131568),(250,559614792110191595643278082162),(251,1008903635055517729),(252,68010194835032369567793291),(253,65289927174381174294454407),(254,8154442781860782784658),(255,1121511768084078706),(258,119311441272887),(259,64986551926765506207555719),(264,131957033328807),(266,100617461899411),(267,74957570217160815872958496),(269,76468727491679102341341216),(270,1121523313090437255),(271,896344759624742151614636867626),(273,1098996516981465202),(275,279807093454649707523289243680),(276,968375087236817043),(277,97318121644078),(278,9335038905077034336289),(279,134154512908409),(281,131957099831405),(282,72845455256526777952116872),(283,8892371075658583056529),(286,995415928601632801),(287,579420925970700576615000268915),(288,594282250333222840224126910603),(290,129758144315435),(291,8154429267762761384050),(293,100617462112370),(295,8486470661086043594866),(296,68010157995615454082687009),(297,105563586428961),(298,1058466322848080019),(299,100617327632498),(300,1117016964952383602),(302,6899902032168378056819),(303,8523220017003292156018),(304,8301958157414907936913),(305,972895731307700371),(309,1058472916428152946),(310,1843382),(312,74962256293718160435232903),(313,1053963273782313099),(316,75264635128894884081279129),(320,37782879758955350617096239),(321,120410953375858),(322,118210990121095),(323,1135012671697158205),(324,1015928),(325,4868350298766709493825410859974770),(333,9298167922280885215325),(334,968391028141899890),(336,1121496924475826326),(337,66801084584032741841150098),(340,113809051148334),(341,8080516178031825715357),(342,968388831131959329),(346,986406525491798130),(347,8634058125027579355278),(348,8080642274973436698738),(350,9150449855604658192552),(351,71031291772857637833588850),(354,616567892599378012461369319538),(355,109417084915129649931706447),(358,11585037195888675905562),(360,15827815375332908326944),(363,55315034689386229911437448),(365,56826191963904516446953612),(367,11806997176647462387744),(370,7932937721842857205875),(373,101716906614955),(374,1040432681274490926),(375,1080990919330308294),(379,1843414),(380,8523364149785433104498),(381,1044962120431624238),(383,66497598520821549844570252),(385,986391134678147211),(387,4462655047742850250367179798225035),(388,71032915266509249380204658),(389,139100905865373),(392,136905640812658),(393,856711332602670283501880361034),(395,1499200),(396,117657945956491),(397,8486434621845811880075),(399,1008909132612771873),(400,1044962121572802695),(401,11142698173774585741350),(402,1121514516997365874),(403,1058472370967634059),(405,1121499123834781831),(409,8523382168583600005267),(412,127008090284239),(422,4746653365566915461945483857084550),(423,100616656707630),(424,297140974715045566830726447156),(425,1121514516997619865),(427,127008157278374),(428,309519165923789306921090285597),(433,8523238035801190350995),(434,7932924208295196156042),(438,1121523314097250473),(439,309519165923789298674753200160),(441,71032730763038616022532234),(442,1121523315238363340),(443,9187537015030876397771),(450,1053962173599563979),(451,37389000051368593396386383260223217809),(452,8892389116448727556303),(453,8671010155020405497970),(459,1121524412870746278),(464,36574175444396339576037408),(468,12322906976431257542726),(469,100617059360889),(471,4239479217460481894408915371786376),(472,309519165923762285324668370958),(474,1121523315909517519),(479,12987052816778052313120),(481,12986944725439192760337),(482,4482848325663525781442146834940040),(483,114363102060679),(484,129206643695786),(489,1080969475833340048),(490,9187559541825710022831),(492,1040453024387555530),(494,1884374),(496,72845344589573134576918664),(498,132505379938449),(502,1080987069898670224),(503,136901614051382),(507,118211795902578),(508,12987624843754615832608),(509,120410819158130),(510,117112149532786),(511,9335110974215608688754),(513,118211661160562),(514,120410684416114),(515,1040455223410811022),(517,981901281160478835),(518,5111746643766533032005462230925468),(520,76170591772482038731997334),(521,56523739202121217682391154),(523,76171477238713925323776114),(526,896319142465953906),(528,96767426256942),(529,105563317993505),(531,326705636228948679571119993354664251891852),(532,2509133319377256148046265112214714566136963119),(539,5111711971772808855189187672096916),(541,136349643120727),(542,828762948562706567),(550,37389000036512102301834581669250736267),(553,127008760848519),(555,32342381650910976496230442),(559,62871780292669494613074056),(560,71031291813405979613388946),(563,623994324093756131316914692244),(564,623994323392653745829706473504),(565,623994323614131771605886566432),(568,65289410557456870878118033),(577,8670987648018525937810),(579,6863017558367844589683),(581,29319882544340230889340957),(582,1040449723704696946),(583,8523413677836462268531),(587,1058462474557333643),(590,75264155662188648540119154),(594,9298240006267967348906),(596,1040428282691068039),(598,39216931939441972540383522010923368584),(600,981886983751221391),(602,8523364152535823220878),(603,67707963330606158870315041),(604,131954281414705),(605,64986551913254707258335368),(607,579425761895389517357620773002),(608,8523368657782637453447),(614,1058466323519627465),(615,64987289796530653948436616),(619,129208120270962),(621,15436898419),(622,15705333875),(624,136355147202666),(627,64987511238522682488291475),(630,1974392),(636,990912328974811250),(637,581901641567992283501677453446),(639,1974327),(640,1080981022584717456),(641,1058470170803470504),(645,616567892894588971334980010152),(646,8670960626972531286130),(647,136349642924089),(648,9150553435097082110009),(649,8634058125027579117706),(651,1121511768352768114),(652,68312352552513623454531698),(653,139101107060769),(654,74962256293718162717466831),(655,1040432131183132718),(657,8670956116771471442054),(660,1017933924859535474),(661,8670983143871089336518),(662,8523238035801391882410),(663,9335110971468507898056),(664,96768768655499),(665,1121496924475957398),(666,76171182140358783877128334),(668,63475689912756135013843058),(669,8892389113697330872488),(670,37783396411922745173442592),(671,8154429269961918849171),(672,5111781309110353287455068074131570),(674,824258249557745814),(676,309514329630138468605683499040),(677,136355079987377),(678,539807147055739804713321906291),(679,8597196169775274377330),(680,1058472919313989746),(681,134705409843314),(682,134705409581170),(684,124808731189362),(685,111225787599529898595065903),(686,1013428127752462486),(687,62569475050789542951002254),(688,1017933926738837618),(690,1040455773166362759),(691,69291121041790809157195973726378098714),(692,1139513522344140947),(693,62870046285209169762017416),(694,941344690761965702),(695,136905641074802),(696,134704470073458),(697,6936818041062712983666),(698,79724190720046),(699,1117027411990839411),(700,842271545871089778),(701,1080987069696835665),(714,61057211016662830317445259),(715,1117011469273710745),(716,1121523315976298665),(718,911220587444230069240163860512),(723,1062974317032202355),(724,1116998272919207993),(725,15772475506),(726,1053944579802603566),(733,2292152473388800892537029227970585),(735,986406529451376754),(736,1017928977057505394),(737,1974368),(738,1884275),(739,8670811988389457387634),(740,842273746773524594),(741,1121511768218574962),(742,8707921672962785812686),(743,8043753311868605218931),(748,124259646742642),(753,1121520566459342962),(754,986407080079966322),(756,8633859946850014077069),(757,972895729294139506),(758,8523364138790316728434),(759,69520134538887693346340978),(760,972895731106128019),(761,986399381619105906),(762,64986330538815023928729714),(763,3547451),(764,990912325082046578),(765,103916131229862),(766,8634098644228005576842),(767,6936818045460960821362),(768,990912327095312498),(769,136352327688256),(770,1032495794575179479080858001434),(773,19647258394225192691089440),(776,1058466323049865370),(777,1017933926738862194),(778,6863013045421294633075),(779,3383611),(780,71032915262005098922950770),(783,1418702609883955260),(784,9335174021861613166706),(788,1121520564580032626),(790,3547457),(792,70730241089747271422132338),(793,76472675437228434505547921),(794,12987070831177367224352),(795,139103053611165),(796,7416487435123968778406),(797,66496823744058005826723980),(799,1098981675721973874),(800,128657223237738),(802,73752592532275843088703636),(803,3416411),(804,75262532168530987465097330),(805,65289927079803932852248712),(806,1080969475833340078),(807,106390084321065885076414496),(811,3023201),(814,1925175),(815,9298276030114432434290),(816,1139547610090455154),(817,2974017),(818,12987016787981637378080),(819,1040445325121503367),(823,126458401579161),(824,2031846),(825,139103053766856),(826,59847953079089831810809991),(827,1925241),(829,121510599155912),(830,986407080079450226),(831,1099002568590942322),(832,6899906535768945041547),(835,3416445),(836,3416427),(838,105561505374267),(840,3383659),(842,864786795631353905),(843,7464550728467797809687260811755567),(844,1099002566443196530),(845,842274297670320242),(846,623996741834566266351730892914),(847,1139534962686836850),(848,131951059804241),(849,1098993770350174322),(850,1121511768487010418),(852,986406527370879090),(853,71032472544640484764606578),(855,138553499271261),(856,986406529921523826),(857,986406526230118514),(858,67707963330605608711839777),(859,1139534963089514610),(860,9298176929482153582706),(861,8670956105778502721650),(862,1121520564311597170),(863,8338910223695174844530),(864,1058472919582457970),(865,828762947018973298),(867,15436791923),(868,16644882547),(870,6863017558368448749683),(872,1017933924591100018),(873,128657693171867),(875,7785363769252576936051),(877,1135030266030686301),(889,1491065),(893,124255217016946),(897,8634067138824910782578),(898,118761685377159),(900,15436791990),(901,69823546729544850863652978),(903,15436529779),(906,842273747041992818),(907,1058473471284396146),(910,1121520566325100658),(912,986407080079573106),(919,1058472920119394418),(920,117660630564928),(923,544759510679549847462585925770),(924,1117015867454496920),(925,537328847096122236276697055372),(926,500184299868538469886584078382),(928,1013430326775996573),(929,9335061422526355308744),(931,136354878570574),(932,9298023808194401697969),(933,1445724207648178236),(934,8302030246898272804978),(936,119861130215514),(937,896308694488260742),(939,67707483715237151939543073),(940,102816485187731),(942,138552827887740),(943,75263491412736369298186390),(955,131955220553809),(956,96218878451851),(962,972895730502393991),(965,11806425149670160793647),(971,14832836817),(973,113813011112078),(976,16644882614),(977,1884281),(978,16980426934),(979,123158188458017),(980,819738705199718534),(983,8855364996965891448886),(985,1058459725644046478),(987,136349643186265),(989,136355548913776),(990,2072672),(992,119311441690777),(994,972895730972352647),(995,1040449725315334286),(998,116562259992721),(1005,11806425149669892284448),(1006,2072696),(1007,1058448728514674830),(1009,14020088512500382638140),(1013,968386083359498375),(1014,16644751542),(1015,1040440377856114857),(1016,32644945066126123295170586),(1017,11142887365099632590862),(1020,1135043461982617785),(1021,309519164374091654748703113254),(1023,109962371203209),(1024,118211527385238),(1025,103915929870504),(1026,19647258443765338347929626),(1027,1044962122311065775),(1030,3514721),(1031,2892097),(1034,120407060603014),(1035,102814874558598),(1044,1013431426891849943),(1048,1753270),(1049,3547439),(1052,1040432131183337622),(1053,1040445877024596103),(1055,9298240006266692165771),(1056,103366643826827),(1057,2031830),(1059,2031671),(1060,2031798),(1063,842269349062525062),(1064,986407080079843475),(1067,136354475720800),(1073,3383631),(1077,968388282987126926),(1079,121508719665298),(1080,7674777888649368436870),(1083,1040432130981970062),(1084,11806208973589243494429),(1086,69519950035413761118060678),(1091,118211795427475),(1094,3481969),(1098,1058466873409659027),(1100,1040445877024571527),(1104,6494024117452704669832),(1105,37783211921949166198521888),(1107,113809252556943),(1109,65289669010057027776749704),(1111,98967926169768),(1115,138555109056627),(1117,37783101309053563100954672),(1119,8633913992245169733770),(1120,14020088508102268911676),(1122,824254950418817166),(1123,93469629595694),(1133,103915594293390),(1134,96218677321870),(1137,1491059),(1139,1013428127551529110),(1144,968390482010407111),(1145,123158188392481),(1149,995413729243439254),(1152,123709622509772),(1162,977398780709625990),(1165,1058466322915647686),(1167,118209782145162),(1168,1135043461982658740),(1169,120410617782426),(1172,4612122915974116999197),(1177,13356005721448725102666),(1178,109412682498185),(1180,515043509127709532471063355532),(1181,1040449725517127830),(1182,12765709902292852490266),(1184,7674777888649368625296),(1185,114363102093451),(1186,29319845736440270149648410),(1190,1121524412602171542),(1192,100616656593031),(1196,968374537145409671),(1197,4612122915974116933661),(1198,1058459725509836934),(1199,118761685926023),(1202,15348200029416728420384),(1203,8486475169637500305608),(1205,111225344855148633803726895),(1208,8486331036855090659496),(1211,116010826260627),(1213,1121523315976364201),(1216,4464548965583463874585),(1217,1040432681274704047),(1226,98416425255046),(1231,34156139261156903793066016),(1234,8634058125577939419334),(1235,123158188490785),(1236,309519165813032273038830600224),(1243,1040449725516931207),(1245,309519165923766794971811274812),(1248,13577366650333239771216),(1249,34155991687204313848217632),(1251,118211594018951),(1255,132503232192657),(1256,14020088509751939129436),(1259,1121523315976626377),(1263,972895730301067417),(1265,626446022704158281875865084041),(1273,1058466873409495179),(1275,127008761258150),(1277,1040450275608019079),(1281,63475173277808086433841299),(1285,121510733349021),(1290,1121523315238314134),(1291,309519165923789313519502458912),(1292,136903762043084),(1293,1121523315976560841),(1294,1040450275608289415),(1296,103916265439409),(1299,11806479192865622130720),(1300,990912328638898323),(1301,11806479192865622065184),(1303,842273746773524627),(1305,65288746528717261354746001),(1306,309514329630174497402702397472),(1309,130306826453197),(1314,53199119357155448965939336),(1316,842273747645841542),(1317,1044962122311327951),(1318,100615582834826),(1319,74962256293718160435437736),(1325,1581152),(1331,1058460275534569670),(1333,1040445326933483655),(1334,1040455772629557383),(1336,1044962121035858055),(1338,1040432681274703918),(1340,1040449725315375251),(1341,9150666051479267909830),(1349,11585037196439035723823),(1354,1013428126947156118),(1356,23878683284360327426474001),(1358,309514329630138468605683433504),(1360,1139531114798727325),(1361,579421832554398342737652990090),(1363,309519165923712737481087778833),(1367,103916399558813),(1371,123709890822301),(1372,102816485294234),(1375,1058449279075868826),(1378,8486322025257252274310),(1379,896312544523829383),(1380,120960977551507),(1392,1040448076048335047),(1393,10403111055),(1394,8633913987295756763182),(1395,2072688),(1398,968388282986668167),(1400,8671005660219421614219),(1401,124258908258418),(1404,96768164479022),(1408,9298023808193931911324),(1414,1040432681274695830),(1415,1053967119656853683),(1416,8523413684433464967302),(1419,1135039063399309484),(1421,1040455773166624934),(1426,279807093454708262015361998880),(1427,76171182131347188388020378),(1435,8523413693231168536710),(1439,113259361722383),(1440,8671005660219421368459),(1442,138553095626845),(1447,846779546095444138),(1452,824256600088977543),(1455,127007083249801),(1458,102816753819818),(1459,101716571013289),(1461,1139539913509134509),(1462,842269349196808334),(1464,1491047),(1466,8634062630277010899082),(1467,968375087236792473),(1468,986399382491603083),(1471,1058470170803527855),(1477,7969961829223346929810),(1479,96217066512527),(1480,123709286916241),(1484,132503232192687),(1486,990912328102027403),(1487,1058466873409249419),(1489,6752319075129433923726),(1491,12987016787981905813536),(1493,1053944579802652841),(1495,134155586912370),(1498,1013431426757615773),(1501,119857236893723),(1502,131957033476281),(1503,968376736571383955),(1504,13355929156955920621615),(1510,102816485367922),(1516,134154512908402),(1517,76171182131344440615600298),(1518,6899906535768945041562),(1520,846779546565165170),(1522,76171477238698530483658866),(1525,2039920),(1526,2039932),(1529,1044962121572728967),(1532,1085468127255666827),(1533,118209782145048),(1538,1040432681274720431),(1541,2031731),(1542,1058442681200550027),(1543,8080516174183870578843),(1544,1884215),(1545,1884342),(1546,15503081578),(1549,846779546028318867),(1560,2031851),(1568,109412398870107956040917039),(1570,114852565058373787260248124),(1576,98967926202513),(1578,6863017558368784269427),(1579,1753209),(1581,65289705903524282327285908),(1582,124259109585010),(1586,932341891634348167),(1588,792727003308638254),(1596,842269349196734606),(1599,279803768724178326555694850080),(1601,119859250946183),(1602,66498483964537087903039633),(1605,66196547657538609962229900),(1607,7969817691493806317718),(1618,1925302),(1621,123155504037921),(1627,13614206068893428342816),(1637,1058470170803527819),(1640,55616380669045303061651592),(1643,136354878455872),(1644,56825306493165181198278796),(1650,1974396),(1651,37783396411922745173434400),(1659,1085496716705276043),(1661,119311173255368),(1663,1843324),(1674,96768432914478),(1677,127005875298350),(1681,129205167022126),(1686,1058448728715903022),(1687,96768433111086),(1697,1414215499172503602),(1705,1135030266232520905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570377 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96e03082ff04c1 0x4421986d711c5 0x5d412d8117126a 0x9c3ff893903ce) (w 0x51c211806104a2 0x112c22084471202 0x5440ca814509a2 0x1144605423d847a)) (q (w 0x8f43d3815104a3 0x288409f4151832a 0xcf445542678152 0x18402f832f02ea) (w 0xa3e38280a084ff 0x3ec08080cf04fe 0x36c012815103f6 0x8f43d389a711e6))) (q (q (w 0xa3a0a8c195028a 0x2ada11ec145004a 0x8f447984d1050a 0xa3a11ec195028a) (w 0x108c2688ab70052 0x6540a2823d0f4e 0x1f142a6854e847b 0x1e1419e802906ce)) (q (w 0x108c26884a7156e 0x140ca81450f4e 0x4cc016402982a2 0x9fa016c4d1156e) (w 0x7ec08080fb019e 0x36c01688f3004a 0x6540a2823d0052 0x36c01280d28053)))) (q (q (q (w 0x514014814704a6 0x50a014c005032a 0x33416b8207057a 0x36c11a823902ea) (w 0x51401280a908a2 0x23cc4d387c100c2 0xb60ca80290896 0x684149812504cd)) (q (w 0x152c2788c110dbe 0x6422880db0006 0x19340a8815b0036 0x1dc4e382a3005a) (w 0x28403a80a9000a 0x1f040308145004a 0xa422588f3134e 0x3441304019832a))) (q (q (w 0x1d436e864d0852 0x110400280a10152 0x17842118061176a 0x5143d380291202) (w 0xb60ca8019028e 0x1f7c1c685350749 0x8ec0ba825b1906 0x1ffc007893903ce)) (q (w 0x1784576802d004e 0x111c4808bb500c2 0x51c21185d70882 0x54401480190f4e) (w 0x3e0018195028a 0x6542118a9511e5 0x10c200cc011002a 0x943d38b910882))))) (q (q (q (q (w 0x65400a80110032 0x27ec3644011801e 0x540708012802b 0x2e44220895f07ee) (w 0x3c0ca84230bba 0x824175820a8027 0xfc12284e0802b 0xeb41d886431066)) (q (w 0x5436e8695167e 0xe6c364867d0dd2 0xcc4010832f0722 0x2a5414287050dee) (w 0x4041de85dd0bae 0x27ec09186e502f6 0x3ec0678b910de2 0x440a2844b01b6))) (q (q (w 0x65400985e1001e 0x4c06d844b01a6 0x160088005028a 0x16042c783ef0de9) (w 0x27ec08086ed0f4e 0x1e9c06d8011028a 0x19c2009c195000a 0x9bc0ba819f09e2)) (q (w 0x3d45de816d0286 0xe743cb89a7028a 0x11141f285e70f82 0x4c228800f11e6) (w 0x660ca80050f4e 0x1bd43d389510de5 0xf942f3830d02ea 0x51407c80cd11e6)))) (q (q (q (w 0x1e8a010c7a7134e 0x17442bb855314f6 0x6407c80cd0042 0x269c0088145084a) (w 0xe6c37a879701b6 0x11141f285e70f82 0x4c228800f11e6 0x3e0ca80050f4e)) (q (w 0x3c21983470cdd 0x143d3801301b6 0x44423b4005832a 0x2e74004400f8802) (w 0x6544d38005001e 0x1b7c06e8a14801f 0x161c2c586f50dda 0x7408a82470afe))) (q (q (w 0x1e9c00280091416 0x460078195134e 0x31450587c108e1 0x3c250801101ae) (w 0x65447989a70f4e 0x44411686f6801f 0x460ca89a70802 0x69408080dd11c5)) (q (w 0xcbc0ba8031013e 0x33406786330f82 0x45402683790146 0x2425180570176) (w 0x140a280110dee 0x65447989a70f4e 0x3343a44011801e 0x4e02b81b7027e)))))) (q (q (q (q (q (w 0xd54009846d0859 0xcbc01880a1013e 0x1341bc8c8b0f82 0x269c3d3814500ae) (w 0x662dc819511e6 0x12845058031099d 0x4f413484368043 0x31420084e70042)) (q (w 0x140a280190012 0x65447989a70f4e 0x3c00888150b72 0x3e0028195134e) (w 0x8fa008c0050011 0xc3c27580dd10fa 0xd7c1aa88010e92 0x2e4406683eb027e))) (q (q (w 0xfd40fc8391008e 0x13442eb827308f6 0x137400281950896 0x5142f081150146) (w 0x4400e8499173e 0x10541394019801e 0x108c02b813b060e 0x4408a8b9f0032)) (q (w 0x3c0ca81450932 0x65403380328023 0x112c2f840118022 0x662008195028e) (w 0x100400c84991451 0xce2007c00f0022 0x69c01c4011886a 0xfda00cc0a1014a)))) (q (q (q (w 0x1c36f8b8b0b16 0x9e60583f68043 0x8640f886770465 0x1bd437086f105d2) (w 0xa636e86e30a1e 0x13c013896710ee 0x20a013c6f7032a 0x4ec13a830f0e92)) (q (w 0x15c0a28027027e 0xa2013c195028e 0x1bdc010802700e2 0x51c2eb84a70bba) (w 0xf8c1f383bd032a 0x861ef89011722 0x1b840da87fb0f75 0x21dc0bb86dd0dde))) (q (q (w 0xd2c3018615052e 0x10c414e86f701fa 0x33c002819501ba 0x13c2908849028a) (w 0xe1c0db84670092 0x51425385dd019e 0x1c1f183e7001e 0x175c1ef89011722)) (q (w 0xab447140218042 0x65401080278066 0x9e0ca80268043 0x2e4448082630011) (w 0x10da014c3df000a 0x2f6406580b70ae2 0xfdc21789950012 0x45c889010bae))))) (q (q (q (q (w 0x3c0028195028a 0x9e010802707be 0x84013802911c5 0x192c0ae856c8043) (w 0x112c002814501ae 0xa613d826c804f 0xba429384b903e1 0xa5c18b8c150dc2)) (q (w 0x102c2eb80370dee 0x2004218842f0696 0x1bc401486df01ba 0x112c01385e10a02) (w 0x514010842304a6 0xef40078005032a 0x191c35784648043 0x9e1d4836b0c7a))) (q (q (w 0xe641ce863b0815 0x6dc004402d865a 0xcbc2088263019e 0x269c0028145005a) (w 0x6543d380dd11e6 0xcb405583e8806f 0x16ac01b80bf0816 0xef42dc80270dde)) (q (w 0xcc4372800f0dd2 0x841aa80050696 0x1d0a01bc42507e6 0x278a01cc40b065a) (w 0x16aa01fc64b017e 0xc2c18940398072 0xea41b5863d0c8e 0x2402b80390dde)))) (q (q (q (w 0x28cc01b86f7007e 0xef40a283f3084a 0x3c37488f3134e 0x141a583310dca) (w 0x843d380dd06aa 0x60c1494037832a 0xb3436e4039855e 0x3d45bb88770486)) (q (w 0x48408284b1009e 0x51401c830b096e 0x37437089a7001e 0x243d387c1073a) (w 0x270201cc195000a 0xba437885270fc6 0xe201fc6f50dee 0x1a1c336803f091a))) (q (q (w 0x18f4431857f0bee 0x1b841de83a90c86 0xcc4372800f0dd2 0x23cc22283e511f6) (w 0xdc21784510dea 0x3741aa80050696 0xe60ca80210f4e 0xa5430a82490399)) (q (w 0x1bbc2d585cd09d2 0x1f041ce839b0072 0x37401b842f11f6 0x3c4d387a7028a) (w 0x141a581950042 0x8143d3403786aa 0x176c1f44039832a 0x3ac077403f8736))))))) (q (q (q (q (q (q (w 0xf240db80130096 0x169c2ed83e90732 0x15c3d381450b9a 0x240b488f3134e) (w 0x1bd401f80d70856 0xd2c00780370de6 0x6543d38355000a 0x2fc205403f8042)) (q (w 0xfa4196802d805a 0xfc21785ab0bb6 0x1e9c0a286f30dea 0xd54002834b134e) (w 0x3c01b86df0072 0x1baa01cc021032a 0x1bc201fc36b127a 0x1a1c01f84631182))) (q (q (w 0x9c31e84ff0c8e 0xba401c86ef0752 0x1ba437083bd0dee 0xcc401086e5001e) (w 0x1f72013c0370dbe 0x1b7c01380398b0a 0x1abc4dd4027806e 0x1ba401bc5ab0dde)) (q (w 0x160437686f707e6 0x1bd437b82e90de2 0xfe0ca87a708a2 0x154c3f7830b0ba1) (w 0x1e9a023c2ef0ab2 0x1b7c02381950cde 0x10cc016803f0b0a 0x114437a89a7028a)))) (q (q (q (w 0x111447983e50f2e 0x6543d387c10736 0xb406e86f2805b 0x9c37286e1001e) (w 0x843d384510dea 0xfdc216402d832a 0xf94023c58b007f 0x23cc3d389df0dbe)) (q (w 0xdc3784067832a 0x304401c86f705d2 0x1b9400786e90b9e 0x19c3d389df0dbe) (w 0xb421683f30dc2 0x11c01381950042 0x9c01689df0dbe 0x1b8c0ca80210f4e))) (q (q (w 0x6543714021832a 0x1b7c06e829c804f 0xce4376858f0b0e 0x2f62016c1950f4e) (w 0x1f0401640378ade 0x1e9c47983d10f9a 0x19c2016c021032a 0x108c2ee844b0672)) (q (w 0xb4010819507b6 0xb60ab88e68043 0x514023c12d09a1 0x1e436e40678042) (w 0x5c40b7830e80ef 0x16c39b8079084e 0xca425580610abe 0x32e183813a8107))))) (q (q (q (q (w 0x3212068cb8f0db9 0x221c217832f017e 0x292069c0d7018a 0x4840db87490962) (w 0x3745b840db80ae 0x284258801281df 0x10c207ac0570152 0x1bb43ab834b01de)) (q (w 0x2407a803108a2 0x3c4d385d3000a 0x19c42ee88f30f4e 0x3be0ca81450042) (w 0x3ac105864d01b5 0xd2c4ef84310326 0x2940098943009e 0x3d4017803101de))) (q (q (w 0x176c3d38451001e 0x1400480570ba6 0x19c42ee88f3134e 0x4e0ca81450042) (w 0xbc20d80f10a15 0x16c22f832f0822 0x240098d53001a 0x23cc4d3800f000a)) (q (w 0x842ee87a708a2 0x174c2ed8195028a 0x161c201400d8ce2 0x114400680d7085e) (w 0x19c42ee87a70dda 0x20e4471400d832a 0x9bc3a480a5010e 0x3f405f80c10272)))) (q (q (q (w 0x840028145085e 0x31406b8007001a 0xf640008251032a 0x18dc19780610726) (w 0x4e0068887001e 0x1bca043c44f08e1 0x14943f886dd04be 0x1bbc1c6836b074a)) (q (w 0x1ba4082800704d6 0x1b8437a857f0dca 0x50c2288a7905c6 0x4c03080d30276) (w 0x3c0a28087065e 0x3444380d70042 0x1d4c3254013818a 0x112c043c15d152a))) (q (q (w 0x6540a2801311e6 0x11a009c0d7000a 0x51400989a70896 0x1852009c021032a) (w 0x277c15981970422 0x176c2c586df01ba 0x11e009857f0dea 0x3400783390002)) (q (w 0x36e62886dc81a7 0x1b72077c645007d 0x14d4078c7f10462 0x3bc19783a50a4a) (w 0xdac13b826f01fa 0x794377830b02ea 0x294360802f0062 0x12c402782e30142)))))) (q (q (q (q (q (w 0x4ec05d8121020a 0x1ba43708021028a 0x3419c86e5001e 0x14009800900ae) (w 0x65403388f3134e 0x3d2023c04701a6 0x37407586df0072 0x240078021028a)) (q (w 0x34c47980050026 0x65403389a7008e 0x2a40d2810081d7 0x66c05240ef805e) (w 0xc2c0ba874903da 0x10c419d832f01de 0x34010814501d6 0x14009800900ae))) (q (q (w 0x33c06680d311e6 0x65403389a7008e 0xcbc0f481e081d7 0x294017803102ea) (w 0x3ac25b84b10142 0x34c02380cd019e 0x269c479800900ae 0x140ca814500ce)) (q (w 0x11e0098021001e 0x12dc0a184b10e75 0x34e47989a7028a 0x19ec1ec857f0001) (w 0x113c006802101a6 0x15c22886f5001e 0x269c00280130012 0x654023844b11e6)))) (q (q (q (w 0x1494106813481a7 0x1b041d281eb0dde 0x1b9436e857f0002 0x13402580710962) (w 0x3401080690eae 0xcbc00786e90dc2 0x114437a8445089e 0x14009800900ae)) (q (w 0x11c22588f3134e 0x3c429b4071832a 0x4141d2836b0a4a 0x16ac0db80bb0dde) (w 0x269c02b86e90002 0x15fc0ca86e511e6 0xbc07981e50616 0x1c425a80a1014a))) (q (q (w 0x1bd402b80d305c6 0x23cc3708009065e 0x11142278451134e 0x51400980470896) (w 0x840078005032a 0x1240654013801a 0xe940f68536808f 0x1cdc2bf85ab071a)) (q (w 0x178400c8083008e 0x11042238bb500c2 0x175c03389010dea 0x1e9c0a384230bba) (w 0x3c010800d0026 0x360028195028a 0xc4358804d0ad5 0x248c29f8a0b0012))))) (q (q (q (q (w 0x45c14180a30b7e 0x269c3d38005028a 0x3e006819511e6 0x125c02b8001027d) (w 0x4e00681450226 0x15e408780c50be9 0x1e9c00680050012 0x304200cc195134e)) (q (w 0x6ac60840218d82 0x8402680a107ca 0xc0417e8175005e 0x1e9c0a28013060a) (w 0x72c4798057001e 0x6408985c70dbe 0x4e0068195134e 0xc041c08cf717b5))) (q (q (w 0x21435a81390002 0x5140e58013019e 0x34089800f0f4e 0x23cc4d3801900ae) (w 0xcec3764013832a 0x1f04197858f095a 0x51405483a50352 0x1ad406780e90dbe)) (q (w 0xc0417e8175005e 0x1543ab8001096e 0x44c0078007000a 0x344d3801900ae) (w 0x860ca88f30f4e 0x8643438c450e69 0xef40b183b10c7a 0x1ba437885370042)))) (q (q (q (w 0x165436e80130dde 0xc0417186e500d2 0x425b83050dee 0x1c00280550eae) (w 0x6402b8113001e 0x6544d3800d11e6 0xf9411c80a88043 0x33c0ba802f0042)) (q (w 0x12dc35a830105fa 0x51402a87570002 0x1c00787a7000a 0x6402b800d0226) (w 0x860ca88f3134e 0x11e06682fd0271 0xc1435788bb0ded 0x1f3400084b705c6))) (q (q (w 0xef437883af019e 0x2841068239034a 0x12c0ba802f1142 0x4c377800f037e) (w 0x44c4798057008e 0x6543d389a70032 0xeba02ac145001a 0xe140d287cd019e)) (q (w 0x19e01780a1013e 0x406788f102a5 0xc0409f813900ba 0x84026806702ea) (w 0x15c009804700aa 0x51400780190226 0x23cc4d387a7001a 0x6fc16e400f832a)))))))) (q (q (q (q (q (q (q (w 0xc0409580090226 0x34002814500be 0x65447989a70f4e 0x65412887a68027) (w 0x9740074019801e 0x6544d38113000e 0x3745194021801a 0x4c0ba802100ab)) (q (w 0x5140ca87a711e6 0x269c08980470032 0x6540a2800d0f4e 0xd7402a88e28033) (w 0x65447987a7028a 0x2ddc4714021801e 0xcbc1cc84b7059e 0x6941d780cf0042))) (q (q (w 0x6402588a10142 0x44c0238175005e 0x269c3d3800d028a 0x4c007819511e6) (w 0x12ec0d283c4801f 0x11c09d8175005e 0x2408780d7018a 0x340028145001e)) (q (w 0x65447989a70f4e 0x934064400f8026 0x11c4017832f02ea 0x133c08780d7018a) (w 0x15c03080090f82 0x269c4798013001e 0x140ca81450f4e 0xc455b400f801a)))) (q (q (q (w 0x2d426880fb0186 0x10bc5c880bf0182 0x6540a280d7110e 0x2422585d7001a) (w 0x21a009c00f000a 0x4c129800901ae 0x140ca81450896 0x15fc2014013801e)) (q (w 0x37c3794019885e 0x3c2ee86f50032 0x248405a822e8033 0x240413080b30eb2) (w 0x24006810f0032 0x177437a85d7000a 0x4c211800f028e 0x2ed40654005832a))) (q (q (w 0x2e42009c0570882 0x66268813b082a 0x1264253802d03f9 0x2e4200cc019156e) (w 0x860db84d1019e 0x284000804b04b9 0x132c55b8031005a 0x1d0421780dd0042)) (q (w 0x51408980570032 0x112c0028007001a 0xce40be4021801e 0x1134211402d801e) (w 0x11042648901028e 0x6540a2802d0896 0x94a016c005001e 0xb4089894307b6))))) (q (q (q (q (w 0x14007800d032a 0x17741aa8596805b 0x3c0ca84230896 0x156136800e805f) (w 0x5d402a80dd191d 0xe74023813f0602 0x132c280802f065e 0x44c2f0802d028a)) (q (w 0x108c2258005001a 0x1b22017c00f032a 0x60426880010076 0x514211844b005e) (w 0x3c2ee802d032a 0xee2bf874c805f 0x2e4420f857f0d45 0x2e2c01d84d10276))) (q (q (w 0x4c02b86f50032 0x514089802f0042 0xb40028007001a 0xca002c00f0bba) (w 0x3c2ee80051816 0xd145514005832a 0x1d82006c0031076 0x1b3c399876b12b6)) (q (w 0x4e0dc86dc801f 0x1b7200ccb6d0db9 0x11fc1fc402186da 0xbe0ce86dc805b) (w 0xee209830100d5 0x1c72023c1c70db9 0x2dfc36e405587f6 0x17e2478a4e80bb)))) (q (q (q (w 0x20e2033c0151619 0x1c600481d304ae 0x280a041c2b31305 0x101412b80d50222) (w 0x4a436e40858012 0x6240ee8066810f 0x27e040861480cf 0x12a410185ab00e1)) (q (w 0x8c40c480b10a62 0x14640f1817480e3 0x28626b80070702 0x2403d82b710ed) (w 0x2961a082f90132 0x2a619c83410a55 0xb02059c0670db9 0x6b45d585590aba))) (q (q (w 0x62458681dd1072 0x147419c40bb8dba 0x39c3d484be8183 0x3603c800d0f8e) (w 0x15c18c85fb05b5 0x21dc0338c51009e 0x13e0c48209117e 0x13a061c0d51071)) (q (w 0x27c033404f80f2 0x5cc12040678312 0x17e02f86dc80f3 0x1b5c30a80bd0c21) (w 0xeca04fc1891072 0x1b5a05ec33707ae 0xccc00440c98856 0x22065ca6d003a)))))) (q (q (q (q (q (w 0x24ea066c189090e 0x34e00e8283123e 0x101412b80c30a71 0x26405880091756) (w 0x9cc00440c3803a 0x1c436e40d78bf2 0x126c1ab870a80e3 0x24139849f0ce6)) (q (w 0x39e141848d136e 0x22075c2191009 0x20a438540ef8da2 0xa42078c493092a) (w 0x95c11181df0ff2 0x9cc06b811d123e 0x26dc07887030146 0xc72078c5d70506))) (q (q (w 0x8844e140f38e96 0x21ac19740f58796 0x92c00a40f98f9a 0x3840c389590526) (w 0x3f6125854481f7 0x1b7203ec07d0db9 0xad407d40998132 0x10d423f850c81f7)) (q (w 0x1b72080c665174e 0xa9c114407580ea 0x44e06f824e821f 0x476628877903dd) (w 0x2fca091c1bd1745 0x1e462a4125831a 0x141c17285b1019a 0x32606484f280f3)))) (q (q (q (w 0x4a642883771591 0x1c5c2a8801f1299 0x140c1c18009031a 0x135c4bd86d10d7a) (w 0x4ae15886cc803f 0x158c082861f0591 0x2bcc5d784790486 0x248c2fb8d42825b)) (q (w 0x3cc385868f04fa 0xb142b1856f0b7a 0xa0c39085e509c6 0x6140ba40f385d2) (w 0xce422184b48267 0x32ac05a8c5a826b 0x133405e86111236 0x5145058111066e))) (q (q (w 0x2b1205ac25506fa 0x13e205ec3bb158e 0x4e60a783710732 0x1b7209ec2d10cd1) (w 0x61c36e413f8392 0x51e0c586dc8287 0x1b720a7c1c50db9 0x1ec36e41518402)) (q (w 0x54e0bf86dc80f7 0x21c20abc2250db9 0x236c36e415b83e6 0x58e46e86dc82bb) (w 0x17ba0b4c1f31281 0x7cc588416d83e6 0x5fe5a786dc82f7 0x1b720c0cb990db9))))) (q (q (q (q (w 0x2d6436e418596ce 0x62643b86dc830f 0x1b720c5c8070db9 0x7cc4b841938d56) (w 0x66e60d86dc832f 0x1b720cec3650db9 0x10f436e419f981e 0x69e46286dc834b)) (q (w 0x1fca0d4cc790db9 0x20fc36e41ab83e6 0x6de15c86dc835b 0x1b720dccaf10db9) (w 0x303436e41bd97f2 0x1ae03586dc837f 0x1b720e2c5990db9 0x12a436e41c78aca))) (q (q (w 0x73626086dc8393 0x1b720e9c1f30bd1 0xf436e41e18642 0x78e55f86dc807b) (w 0x1b720f3c6670db9 0x24c36e41e98606 0x7ae0f786dc8127 0x5920f7cc050db9)) (q (w 0x25c36e416583e6 0x18e03186dc812f 0x1b720f8c4fb0db9 0xafc36e41f98482) (w 0x7f618d86dc83f7 0xdca04ac0950db9 0x319436e420183e6 0x8161b186dc8407)))) (q (q (q (w 0x1b72103c52d0db9 0x7cc2a040b18162 0x82e1d586dc8413 0x1b72108c84f0db9) (w 0x15cc36e41bb8376 0x88e18f86dc8443 0x1b720f9c1f30611 0xec36e422587aa)) (q (w 0x5600a86dc8077 0x1b720fbc1f70db9 0x20c36e41dd83ba 0x1e603c86dc8107) (w 0x1b72033c0670db9 0x4ac36e41238246 0x27e04f86dc8257 0x1b72006c00d0db9))) (q (q (w 0x29ac36e40cd819a 0x2f605e86dc8453 0x1b72052c0a50db9 0xb9436e40c38186) (w 0x3ee07d86dc845b 0x1b7208ec11d0db9 0x14373404f809e 0x22118c591045f)) (q (w 0x2d444a42358552 0x8e60ca846a816b 0x2d4004423b80ee 0x8f61fe871c816b) (w 0x1c11e8201065d 0x5c50c842c8403 0x1f603e8343012e 0x25e37b82e905bd))))))) (q (q (q (q (q (q (w 0x1bda11ec4510671 0x3411c423f8072 0x19741ba83410272 0x1b9c60880390b16) (w 0x36423827b0b22 0xda421a813d1265 0x2e427c84d301e6 0x1b9450b847f0d5e)) (q (w 0xba460a8233001a 0xe42c5865d0dee 0x1b846088027108e 0x1bc413d85910dce) (w 0xa0460a400d8dd6 0x1b842c58219047e 0x1bc4608800d004e 0x3627f80290462))) (q (q (w 0x17e2014c14714e1 0x3640f840399416 0x2e614b850f05da 0x30c426e805f0dbd) (w 0x315a079c671001a 0x4f600686df01a6 0x1bd409e80a51085 0x19c407985ab0dbe)) (q (w 0x3436f40f3801a 0x8c62e980f2827b 0xf7211fc2b30d85 0x174c0d68009064a) (w 0x4f407981d50b8a 0x3be00e80ee835b 0x8e20f5c1bb03d5 0x240f5824181b6)))) (q (q (q (w 0x3bc35e85d30206 0x17140d684d903aa 0x6b61ee813d01e6 0x4fc45782a70199) (w 0x346c095818915f2 0x8e4291809e819b 0x754066807700f6 0x8c407981ad027a)) (q (w 0x137458d815e8257 0x6b409e8d1b0256 0xdd419481348257 0x7bc2d68538826b) (w 0x65412b8405047e 0x4fe0ea801d0012 0xacc0f7824b0481 0x2cc57c8ae50632))) (q (q (w 0x346c2d5813f014a 0x4ac0d6813d0ba6 0x16ac09f823b01e6 0x4f4079812b0ba6) (w 0x85409140f3835a 0x23cc3d3800900ee 0x140ca81b90056 0x4ae00680f30dbe)) (q (w 0x144a09fc589045d 0x7dc0dd8d15069a 0x4fc07786bd02ea 0x13644798077034e) (w 0x140ca812b0ce2 0x3407986df0056 0x48c15281f081df 0xac47987a700ee))))) (q (q (q (q (w 0x23cc02789a68057 0x1b7c0158005028a 0x3bc015c195001a 0x3be0be804f81e6) (w 0x3bc02780a91085 0x2be2054c04f0bba 0x64410684b900ee 0x175c37b823305d2)) (q (w 0x65437a86e10de2 0x4f418b8d1b009e 0x13c2ee80a901de 0x1417b804e8153) (w 0x176c338404f8152 0x7aa077c04f0153 0x13c0de81750122 0xde1fe80368123))) (q (q (w 0x8a412a8a4d01c9 0xe2400e837d013e 0x27e09e80ef009e 0xba445185e10d5d) (w 0x22dc04f80b90dee 0x13c2ea83170dc2 0x43204fc13d01de 0x346c04f84dd1636)) (q (w 0x13c2ed80ef027a 0x10ec31a85c2813f 0x2412b851f149a 0x2e62ea86f70dd2) (w 0x24405982a50631 0x18ac40680b900f6 0xc5c37086f7144e 0x1b9c04c80b1052e)))) (q (q (q (w 0x16ac2ea80c3014a 0x4f4027809f032a 0x24602785db01de 0x13c33885e10055) (w 0xae02785db0122 0x1a8441d81650011 0xd0437883a1077a 0x56c1e3828a809f)) (q (w 0x240445383cd02d2 0x40c02786eb080e 0x15fc42183410672 0x339a027c6df0dea) (w 0x34c2ea86f7168a 0x1bd436f857f1086 0x1b843718c31009e 0x3401581950ce2))) (q (q (w 0xac618804f0b86 0x654371800d0ce2 0x2460028842809f 0x2662e9804f809e) (w 0x1b8a04fc4f50589 0x28ec29081b301d6 0x4140888287097a 0x95c20280370c22)) (q (w 0xdf402186f10012 0x7540158195003a 0xfdc2174037809e 0x26a404f8a1901f2) (w 0xef41f8856f07ee 0x28643cd83b7065e 0x229c0158219009e 0x1bc437584690dee)))))) (q (q (q (q (q (w 0x28642f580090702 0xf7402781d5032a 0x4f42e28037004e 0x229a04fc0990dc2) (w 0x28d43d984350bd6 0x4f40ca86e908d2 0xac37b821907ba 0x4f401b80270dd6)) (q (w 0x27c2e286e10132 0xf640af40378de2 0x4f40ea837d0086 0x28d2021c037009e) (w 0x1bdc10c815f0022 0x1b8437886eb0dd2 0xac04c8043004e 0x25742814011806e))) (q (q (w 0x25ec50d86bd0402 0xac01b801109ae 0x1774027813d03aa 0x299c1974011809e) (w 0x1d7c01880ff0f9a 0x2406a8cd1018a 0x140a281d51682 0x1e9c15988f3134e)) (q (w 0x75400e80b48063 0x13c09e8031134e 0x4fc0084037832a 0x80405080088087) (w 0x10c26b897b1436 0xac0ca8031006e 0x14027813d03aa 0x4602785dd0022)))) (q (q (q (w 0x1bac377836f17d9 0x65437086e30de2 0xc60158011009e 0x1f341dc805b15c1) (w 0x13c2ee8030806f 0x1e9c00e80848063 0x1e9c11f80088087 0x4f402781d50062)) (q (w 0x138c1dd405b832a 0x48466c8baf0da6 0x1d7c06785b7002e 0x15c01b856f08aa) (w 0x4402d800700e6 0x1e9c15988f3028a 0x13c0ea80310086 0xd42003c195027a))) (q (q (w 0x1e2c2de855b04ca 0x12141c787350d2e 0x149c05387f10902 0x1a14311861b111a) (w 0xde0da82cb0c2e 0xf7202bc13f0061 0x2c037405b800a 0x42441981ab01ee)) (q (w 0x230401b868f0216 0x1c37b86af05c6 0x10c374805b0ba6 0x269c479808900ae) (w 0x4f40ea8593074e 0x1bc410c8031009e 0x1bbc0da81950dc6 0x1774370802b0022))))) (q (q (q (q (w 0x1e02785db009e 0x30c2005c40303fd 0x6542f340118ba6 0x1e4083402b8022) (w 0x1a443183ad0662 0x346c0ed80cd0c46 0x161c0af86ed045a 0x1bac37b83c105d2)) (q (w 0x65437086e50de2 0x4f40158011000e 0x18b404b402b804e 0x172c32d81b701b6) (w 0x3ec14181010012 0x1b840ca83dd0226 0x16ac37880070dca 0x6fc0d280088063))) (q (q (w 0x1524089820d052e 0x1ba423483dd153a 0x16ac37b83c10062 0x1b8437286f10dd6) (w 0xac09e85e7000e 0xae0138011032a 0x86a018cb9f0011 0x1bc437586e50782)) (q (w 0xde003802b004e 0x124409480310d89 0x20340928ba708fe 0x1bb431586e909ea) (w 0x57c5158a9d1352 0x1bd401b86f70b0e 0x1bac1e082190742 0x4f401386e50de2)))) (q (q (q (w 0xc6003802b0dc2 0x18ac374880d0201 0x1bdc1ee8a2b153a 0xf0410c86710ba6) (w 0x1b9437886eb0b56 0xac01880270dc2 0x17c3d1402b800e 0x26540ce40318dea)) (q (w 0x174c0184037885e 0x10e01584dd027a 0x346c11680c9006d 0x29d40c785b502be) (w 0x161c3768d1b0316 0x8cc174899f041a 0x137401880430dee 0x1bac37283c10dc2))) (q (q (w 0x1c01580270de2 0xdbc1444031827a 0xf0401880378742 0x1b9437886eb0dde) (w 0x1c01586e1004e 0x2408e8692804f 0x287407a8bfb01fa 0x167c2cd843f0f6e)) (q (w 0x12340ca86e3086a 0x1bd42c186e70ce2 0x2742ce40318de2 0x1954034862d111a) (w 0xc433280ed0cb6 0x65437180e7025e 0x160c37386710416 0x1bc437583c10dea))))))))) (q (q (q (q (q (q (q (q (w 0xac013813d0dca 0xc60ca85e7000e 0x41448f808709b1 0xa0c0518273025a) (w 0x346c57c404385d2 0x17e4068804307ba 0x1a4c23f86af041a 0x2a9c50b899f0d8a)) (q (w 0x1bdc11982e906b2 0x1bbc1e080310ba6 0x1b8c37286f10dd6 0x1c01581950dc2) (w 0xda013c027027a 0x1bc437586ef0782 0x9c37086e30dca 0x9e00381950056))) (q (q (w 0x135c00f81f50c31 0x28ac33181d88057 0x5f401340318432 0xba41198190806f) (w 0x240c786f7041a 0x37c0708d1b0bae 0x1b8c2bf86770176 0x210c36f86f10dc2)) (q (w 0x654013800d0dea 0xc467f4043806e 0x19dc0788c150dd2 0x1b8437186e50afe) (w 0x1bd442186df0de2 0xdc0138007001a 0x1ba2018c043032a 0x17740184037858e)))) (q (q (q (w 0xc60488027804e 0x10e06c81430525 0x23ca027c05b004d 0x9c01881950bba) (w 0x5d40fc8b0e80af 0x7dc11580d50012 0xbb40f78043166e 0x140038d1b0106)) (q (w 0x1e9c1598057009e 0x3401386df032a 0x4fc01340438062 0x129425984b680bf) (w 0x1640e1837b0ebe 0x140c01580090906 0x60c35e823f02ea 0x1c30c801f09ae))) (q (q (w 0x174c1598005028a 0x1e9c10e89a700be 0x1b7c02b8195009e 0x7e018800d004e) (w 0x19ac2fb868d1515 0x174c37b84d31782 0x90c0ca86e10dde 0x1c002828d166e)) (q (w 0x149c10e80430566 0x174c37b801f0dde 0x1b7c3d386f1009e 0x9c0ca8031001a) (w 0x16dc2b189d08057 0x11ec282845b08fe 0x1b44004811516f2 0x145426986e906d2))))) (q (q (q (q (w 0x1a243438c4103b2 0xac0bb83230c1a 0x7c37781b50a4e 0x1c37286e1043a) (w 0x174c37b80430566 0x1bc402789a700be 0xc400686df0f4e 0xc42ee8027032a)) (q (w 0x35a013c5d5003f 0x14f423f86af0506 0x1bd437b82e91086 0x65437586e30dc2) (w 0x302c2d580270057 0x9e00f86710bc2 0x291400d87eb18ad 0xb5c4e7817507c2))) (q (q (w 0x8dc01380d9004a 0x1b7c37a801f0ce2 0x178400f4025801a 0x10e2bf80708063) (w 0xaa027c2e919c9 0xae2bf86770baa 0x63439c835719f5 0x9c02bca1d136e)) (q (w 0x9433888430bc2 0x9600686df003e 0x58437a802b003d 0x19c44218057004a) (w 0x1b7c012815902c2 0x289c6724025801a 0x240aa81c6804f 0x60404085ab031e)))) (q (q (q (w 0x774059851f00ce 0x346c00f800701ba 0xae62b800d0dbe 0x15e33880250dea) (w 0x65437180270dc1 0x1edc1e14027803e 0x9c315880d0b86 0x1b8c00f80570a1e)) (q (w 0x9434980070dca 0x13c54c4027832a 0x7c2bf8c15036a 0x1b9433886e10dea) (w 0x1a4c3718027000e 0x7a012c195004a 0x1b7c37a802b0086 0x24a2013c671001a))) (q (q (w 0x175437586f70f6e 0x7c013850f0062 0x65401286c50dc6 0x4143598bba804f) (w 0xa7c24584c28057 0x188c1df831d0b3e 0x185c1078213101a 0xac16588050c3a)) (q (w 0x3740da85e10dd6 0x7c2bf8843182a 0x1b9400686df0dea 0x1b8c36282e7000e) (w 0xb2015c1950dc2 0x4145dd80a301e2 0x203460a81b50596 0x15fc42186770c2e)))))) (q (q (q (q (q (w 0x143c43c86230c56 0xb9c01386710056 0x1b7c37a80250d8a 0x65437186e1001a) (w 0x7c2ed8091000e 0x8d2006c2c3000f 0x7f41be80bd0be6 0x136c03f80071a46)) (q (w 0x1c1d3837d00ba 0x19c426d8224803f 0x7c3724025800e 0x15ec0eb86ea804f) (w 0x34b403480750ab2 0xc9c00f802f03f6 0x64c384401f800e 0x9c00f81190012))) (q (q (w 0x19c42e98095064e 0x7ea00fc007004a 0x23cc08b802f00ea 0x177c193801f0066) (w 0x7e0038671004a 0x24c0f2832b0011 0x136c5f087150d76 0x7c2e98327012a)) (q (w 0x7e0038d230ce2 0x9600380630299 0x1a013cbcd000d 0x704003402b85fa) (w 0xbe0e58006805b 0x1a018cd23000d 0x46c00340438af2 0x15e08c8006809f)))) (q (q (q (w 0x1a02cc117000d 0xb64003405d85aa 0x18e16e800680bf 0x1a033c305000d) (w 0x2b4003406985c2 0x4e009800680df 0x1a038c14f000d 0xb4c00340738602)) (q (w 0x1e62e0800680eb 0x1a040c841000d 0x27cc00340838b92 0x21e0b68006810b) (w 0x1a044c621000d 0x18a40034091964e 0x2560bf80068127 0x1a04bc63f000d))) (q (q (w 0x2a8400340198032 0x27651780068133 0x1a04fcb65000d 0x2f7400340a197ca) (w 0x29e39e8006814b 0x1a056c699000d 0x1a6c00340b197c2 0x2d634e80068167)) (q (w 0x1a05cc6a5000d 0x1adc00340bb8336 0x30e35c8006817b 0x1a062c529000d) (w 0x180400340c9833e 0x33e0d48006819b 0x1a068c817000d 0x2efc00340d3955e))))) (q (q (q (q (w 0x36e2f6800681af 0x1a070c14b000d 0x1ac00340e58bfe 0x39e665800680d7) (w 0x1a075c715000d 0x34b400340ed83c6 0x3c6155800681df 0x49a079c649000d)) (q (w 0x1a04003400d801a 0x1fe03f800681eb 0x1a07bc1e9000d 0x6bc00340f996d6) (w 0xd601a800681f7 0x1a07ec1d1000d 0x68400340ff8536 0x40e20e80068203))) (q (q (w 0x1a084c3ff000d 0x234003410b872e 0x4361028006811b 0x1a088c259000d) (w 0x2ae40034115840e 0x4661048006822f 0x1a08dc211000d 0x88c003411d8442)) (q (w 0x11e02380068243 0x1a091ca49000d 0xec00341278656 0x3a607480068077) (w 0x1a094c461000d 0x59c003412b8ad2 0x4b60b18174800f 0x1f438440198032)))) (q (q (q (w 0x13643d080c50012 0x316038870f003e 0x1c242b0805d0c61 0x7c06284d900e2) (w 0x105c00440c58e1e 0x10a097c2830282 0x1c2400e856100fa 0x1c3c00f84d90f42)) (q (w 0x15f42ec8272803b 0x184c33f8283025e 0x5d41ad81ce80fb 0xcbc03981310bca) (w 0x38c437840d1432 0x1acc05189230006 0x38e14180630c62 0x13c02185a50cf9))) (q (q (w 0x184c03e805501c6 0x13640a085610cfe 0x74062870f003e 0xd200ec7090f4a) (w 0x1b1a02ac2b1069e 0x46c3688175021e 0x7c26c8013024e 0x1f600e867100aa)) (q (w 0x7940a1810102d5 0x1af407b83150012 0x1bc04486d10162 0x15403e80f10b8a) (w 0x22c00f84d90ce2 0x1b8a00ec0a9003a 0x33a00fc1210bbe 0xa9c01a407d80ee))))))) (q (q (q (q (q (q (w 0x154009815102ea 0x4c093811a8113 0x194c30286e88153 0x41417186db174e) (w 0x2c407486f70d8a 0x1fc01885d301de 0xc62ed86f100de 0xb8c36d856712c9)) (q (w 0x3ac05880e9020a 0x1e408983f30152 0xc426c8661011a 0x1fc1d3806f003a) (w 0x19c42e285db0de2 0xea00ec6eb1826 0x1e9c4d3818701a2 0x1542e2806f003a))) (q (q (w 0x76609808b0ce2 0x2200cc1170031 0x72018c057009e 0x10145ba401d82fa) (w 0xcc0128a5a80f3 0x2dc05f8432804b 0x1c401e8842811b 0x346c605806f022a)) (q (w 0x1c3201ec01d1092 0x1c4438c8707142e 0x1ec00440a98e26 0x14c34940b182ba) (w 0x12e437586ef0dd2 0x4b2029c6f10dee 0x2be203ec07d00ee 0x1d4203bc0770456)))) (q (q (q (w 0xe4062c75d001a 0x174c19b83410dce 0x238c01e80210bbe 0x23c09d4039803a) (w 0x8ac03081b115f2 0x10bc19780af00a6 0x2f6428b85a50ade 0x174c12384030676)) (q (w 0x54c01085df0bba 0x20c400e803d0a0e 0xc5401c8079071a 0x174c08d811d0086) (w 0x1c447180470bbe 0x7401e801302ea 0x1e61a388308073 0x4c0ba80210072))) (q (q (w 0xe9201cc01d007a 0x16dc48a8a19048e 0x8428381850aaa 0x1cc0698537038a) (w 0x10402680630ba6 0x1ec2ee857507da 0x7400c80690086 0xcbc2ac89d680e7)) (q (w 0x286400e803f085a 0xcec2f1832e807f 0x91c1d2803f09d2 0x1644054403f803a) (w 0x1b9c23d847f011f 0x2a436d808e8153 0x7b4697803f0dce 0xfb403983151602))))) (q (q (q (q (w 0x1ec2ba804d0082 0x177c2ee85d30086 0xb8c0348047007a 0x7401c801900c6) (w 0x84401403f91c6 0xfc0a3801b1a5e 0xf401c80630032 0x15c0294019803a)) (q (w 0xa403b811b0073 0x54c2ef85dd0ba6 0xf447180470a0e 0x8ac31c4029803a) (w 0x1694217834900a6 0x2fc04b80570a2e 0x17742e9811b016e 0x17403a80470bbe))) (q (q (w 0x740a9803d0042 0x8403c88e30052 0x7401e801302ea 0x34418a40138032) (w 0x4b4024804300be 0x79c01e85df0ba6 0xe40584021803a 0x11c2ef85dd0ba6)) (q (w 0xa600e803d11c6 0x2ec004804f00a5 0x1f401080290073 0x177c2ee85d303ce) (w 0x744718047007a 0x231a010c0130032 0x10c0ba804902a6 0xa600e831500be)))) (q (q (q (w 0x31a437d84e90119 0xe201fc01d1a5e 0xf42e9815703ca 0xb8c04786e68073) (w 0x32404a803f0db6 0x174c06880290072 0x11c01e85df0bba 0x840098019003a)) (q (w 0x1c14418401991c6 0x231c00d82fb0b5e 0xf40098019028e 0xf42ee801f003a) (w 0x6606286e68027 0x174c004800b080a 0x45c03880b90bbe 0x2e471803d0026))) (q (q (w 0x5c011809b07a5 0xd1415482031132 0x115c3724017828e 0x18c436d8c150dd2) (w 0x149c4cf401f808e 0x1cc4389870d0f5e 0x1b9c2c886410eba 0x1ac1718047003e)) (q (w 0x8340e484b8803f 0x1c40058017003e 0x174c08b803b0366 0x740b885df0bba) (w 0x2e41f9809309a6 0x2e471803d0026 0x1894007894500d9 0xeec2db8567086a)))))) (q (q (q (q (q (w 0x83417184e909ca 0x20407f809f118e 0xc402880490842 0x174c07980d10236) (w 0x24c00e85df0bba 0x4141f98311004e 0x87a007c0b9017e 0x150c3368691006e)) (q (w 0xcbc03083a5077a 0xfdc00084f50a0a 0xf42e986f103c2 0x7241068003071a) (w 0xf4c0e64001803a 0x640f080010b5e 0xac02c805f0366 0x174c0b98537004e))) (q (q (w 0x3c00b809309a6 0x4c05c80470016 0x238c00e803d0bbe 0x1ebc053899e8003) (w 0x164417a87130e1a 0x66373875d0e62 0xcfc5af835706cd 0x1941d2832f0a0a)) (q (w 0x6410681c907da 0xa0c1fd847308de 0x5c00086c5023e 0x2fc0078003028e) (w 0x2e42ef85dd0016 0x174c00981730a6e 0x744718047007a 0x1e9c01582788003)))) (q (q (q (w 0x9c1888001004a 0x238c2ee85df0026 0x601e85db007a 0x3bc07680a51601) (w 0x42c0c540038116 0x154697800309ba 0x5404480eb0ba6 0xf468d8035054e)) (q (w 0x41a001c001003a 0x434004801b0216 0x54001804915c6 0x346c01e8035054e) (w 0x68a000c01d0002 0xbc2904003826a 0xbd44cf400b8706 0x7b458b400f8432))) (q (q (w 0x13c017800b00c6 0x42c092400b810a 0x2fc0484013831a 0x10c4217802d09d2) (w 0x43c29985b302ea 0x48c06f809d01ae 0xd2009c0130012 0x193a00ac2b10306)) (q (w 0x3d43748045101e 0x4c37b802f0016 0x22c00085d3002a 0x1ddc10b86f111c6) (w 0x1b8c37280010dd6 0x52437888e30116 0x5e2005c5c502be 0x20cc07887db0366))))) (q (q (q (q (w 0xbc417986c50c5a 0x89c00786790d5e 0x1bdc293855b164a 0xe8437a80150ba6) (w 0x1b9413d86eb0eee 0x1b8c10c800b0dde 0x437888e30116 0x171460585dd09be)) (q (w 0xf22005cc0b0bb6 0xdd400981650096 0x174c0008341026a 0x3e47185db0016) (w 0x302a009c38101cd 0x3e2e2815f001e 0x14c2da80d7114d 0x292c00184490ba6))) (q (q (w 0x22c19c80c10196 0x2c471800f09ba 0xe2e280ab02be 0xa005c2b30069) (w 0xbd409b4003827e 0x1edc063400f8922 0x335c3de8747002b 0x16a400186f10b56)) (q (w 0x175400087a70ba6 0x114c13840178bae 0x135c08481110012 0x1baa00cc0030baa) (w 0x643384015802a 0x129200bc5d3002e 0x4a40c182770a76 0x30c4bb80b3000e)))) (q (q (q (w 0x1bc26b872f015a 0x13b437840198006 0x1fc21c80c70b06 0x143200dc0010006) (w 0x31c23f86af086a 0x19c42ed86f118fe 0x1fc000801b0dce 0x1bac35680190006)) (q (w 0x3a40d9860a8037 0xb8c37883150432 0x176c0b8816f02ee 0x143c04380b3000e) (w 0x1e9c371801b052e 0x329400c80010006 0x640be401b802e 0x5e652801b002e))) (q (q (w 0x8cc3788cb712d5 0x1bdc2ed801b8002 0x1e9c00b88490ba6 0x1b7c14c86eb0dca) (w 0x20c200ec6ad0dc6 0x9b400e401f800a 0x144400a8ae6803b 0xc03f806f0ba6)) (q (w 0x743d380010dc6 0x542e98842802b 0xa5c1718006802b 0x8cc378801b044e) (w 0x176c001807f0002 0x260200dc6f70dd6 0x39435482e30d5e 0x1234362800901d2)))))))) (q (q (q (q (q (w 0x1bd43db80db1252 0x1bc00d85110ce2 0x1bac35680030dee 0x25ac32b86648037) (w 0x10e42ed82330de2 0x1bac00d86e71086 0x5437b86ad0dc6 0x1fc00b80010f4e)) (q (w 0x1b1200ac003003a 0xb8c17a80db01ca 0x1bd40c886710037 0x175c37b85270bba) (w 0x1bc437182190dde 0xc00080050bc2 0x5e00a8017003a 0x5c42185dd0029))) (q (q (w 0x40f98670802b 0x174c00183a700fe 0x4cc0bd4017802a 0x3e4297833713ee) (w 0x426b869f18ba 0x7600183a700fe 0x10c0ba83450715 0x7405e801301f2)) (q (w 0x1c22009c00309ae 0xc1d3807f002e 0x22009c0150026 0x5941dc80cd056a) (w 0x130c1de847f134a 0x215c315880d098e 0x1bc439c86e30fb6 0xce421a83410002)))) (q (q (q (w 0x541d3807f0b52 0x4c2e985d70006 0x541d3807f0f4a 0x1fb2004c5d50006) (w 0xe9c03f80090ba6 0x2628d8003002a 0x1b7c35785bb0dd5 0x4e421a86e30d5a)) (q (w 0xed41ba83390de2 0x541d3807f0002 0x1fc41880090006 0x176c0018015074e) (w 0xc1d3807f1826 0xe9c03f8849002a 0x1fb2004c003002a 0x2400287a70bba))) (q (q (w 0xc00a83a700fe 0x22009c5df0013 0xc52004c0130332 0x4a40b8816f01d2) (w 0x35406c80fd032e 0x415082b30016 0x64001806f0012 0x329400880190ce2)) (q (w 0x4e52680088023 0x164001849d0145 0x1b945a28b24802b 0x20c4362823d002a) (w 0x174c37b8233001e 0x1b8c00080090de2 0x176c00886ef0dd6 0x3e42486df1822))))) (q (q (q (w 0x2406e81df0105 0x2faa00ac00300de 0x40d9860b0432 0x1ba200bc2e302ee) (w 0x5c075804f001a 0x293400386e70dee 0xacc00583530ba6 0xc03780090542)) (q (w 0x5442140078dc6 0x1bc43bb83a08017 0x1fc1d386f50baa 0x14f2006c0010006) (w 0x2d1433888430036 0x1bd4005800d0dee 0x3c37186eb000e 0x262003c0110006))) (q (q (w 0x19c25184b703a6 0x16447980110002 0x2e00180070066 0x19d2006c01f000d) (w 0x17f400981010206 0x2c07080e50d7e 0x4400480670256 0x3403788f3000a)) (w 0x1600180070066 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,115),(2,16980377792),(3,15033958432),(4,152),(6,15033958582),(8,1925312),(25,105563586183201),(45,1884193),(55,12282388594),(65,100616455241842),(80,9298276030114432475250),(90,76171477274725678100848754),(105,12684951709),(125,1121523313090568306),(126,846777345394131058),(140,623996741834759921135707373615),(204,2031809),(270,1121523313090437255),(279,704545),(310,1843382),(336,1121496924475826326),(815,9298276030114432434290),(1057,2031830),(1263,972895730301067417),(1467,968375087236792473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570377 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0xc07d82af0169 0x44006805b0012 0x3f2002c005000e 0x1bb4150821d01a6) (w 0x242c1858d0dea 0x1bc0038033045e 0x160028003001a 0x13a4050400784da)) (q (w 0x2ddc2eb89df0106 0x1bc004844b01ba 0x177442185dd0006 0x462004c005000e) (w 0x2426c85d70cbe 0x14003806f0bba 0x600180010022 0x66400040038bbe))) (w 0x6 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h59 h79 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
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
  have good : Claims4 f s2570377 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1167,Z2103,Z3495⟩,⟨(R Z348 u79 79),(R u59 Z1356 59),Z2332,Z3866⟩,⟨Z616,Z1534,Z2679,Z4032⟩,⟨Z951,Z1894,(R u63 (R u59 Z3023 59) 63),Z4158⟩⟩,⟨⟨(R u65 Z130 65),Z1202,Z2166,Z3613⟩,⟨Z401,Z1413,Z2364,Z3912⟩,⟨(R Z667 u79 79),(R (R Z1631 u31 31) u64 64),(R (R Z2750 u119 119) u125 125),Z4055⟩,⟨(R u82 Z999 82),(R u98 Z1949 98),Z3085,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1234,Z2250,Z3686⟩,⟨(R u65 Z452 65),Z1446,(R (R Z2456 u47 47) u64 64),Z3936⟩,⟨Z722,Z1789,(R (R Z2883 u55 55) u64 64),Z4078⟩,⟨Z1058,Z2019,(R (R Z3201 u61 61) u64 64),Z1058⟩⟩,⟨⟨Z288,(R u18 Z1290 18),Z2276,Z3800⟩,⟨Z558,(R (R Z1499 u95 95) u125 125),(R u59 Z2608 59),(R (R Z3965 u15 15) u79 79)⟩,⟨Z818,(R u98 Z1838 98),(R (R Z2964 u123 123) u125 125),Z4124⟩,⟨(R u82 Z1108 82),Z2053,(R u128 (R u127 Z3298 127) 128),(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1180 u95 95) u119 119),(R Z2114 u97 97),Z3525⟩,⟨Z353,Z1381,Z2341,Z3875⟩,⟨Z637,Z1540,Z2693,Z4039⟩,⟨Z961,(R Z1901 u97 97),(R u63 (R u59 Z3030 59) 63),Z4162⟩⟩,⟨⟨Z174,Z1213,Z2205,Z3617⟩,⟨Z405,Z1425,Z2369,Z3917⟩,⟨Z701,(R u98 Z1735 98),Z2767,Z4061⟩,⟨(R u82 Z1009 82),(R (R Z1979 u47 47) u55 55),Z3111,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1264,Z2255,Z3738⟩,⟨Z489,(R (R Z1470 u31 31) u61 61),(R u128 Z2473 128),Z3945⟩,⟨Z790,(R Z1794 u97 97),(R u128 Z2902 128),Z4109⟩,⟨Z1065,Z2028,(R u128 Z3217 128),Z1065⟩⟩,⟨⟨Z300,(R u82 Z1319 82),(R (R Z2300 u47 47) u61 61),Z3808⟩,⟨Z565,Z1504,Z2636,(R (R Z3971 u15 15) u79 79)⟩,⟨(R Z827 u79 79),Z1852,Z2978,Z4131⟩,⟨(R u82 Z1115 82),Z2058,Z3319,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1186,(R u98 Z2148 98),Z3542⟩,⟨Z385,(R Z1391 u123 123),Z2345,Z3881⟩,⟨Z651,Z1549,(R (R Z2721 u55 55) u61 61),Z4045⟩,⟨(R Z966 u81 81),(R u98 Z1932 98),(R u63 (R u59 Z3037 59) 63),Z4167⟩⟩,⟨⟨Z185,Z1218,(R (R Z2221 u111 111) u123 123),Z3639⟩,⟨(R u65 Z437 65),Z1429,Z2375,Z3924⟩,⟨Z713,Z1746,Z2788,Z4068⟩,⟨Z1021,Z1997,(R u128 Z3115 128),Z1021⟩⟩,⟨⟨(R u65 Z238 65),Z1271,Z2259,Z3758⟩,⟨(R Z509 u66 66),Z1479,(R Z2483 u111 111),Z3952⟩,⟨Z794,(R u34 Z1811 34),(R u59 Z2926 59),Z4114⟩,⟨(R Z1072 u81 81),Z2041,(R Z3228 u125 125),(R Z1072 u81 81)⟩⟩,⟨⟨Z329,(R u82 Z1328 82),Z2311,Z3828⟩,⟨Z599,Z1513,(R (R Z2645 u119 119) u123 123),(R (R Z3977 u15 15) u79 79)⟩,⟨(R u82 Z907 82),Z1880,Z2995,Z4137⟩,⟨Z1126,Z2063,Z3333,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1191,(R u98 Z2157 98),Z3591⟩,⟨Z395,Z1400,Z2359,Z3902⟩,⟨Z663,Z1620,Z2736,Z4049⟩,⟨(R u18 Z981 18),(R u98 Z1942 98),(R u59 Z3075 59),(R u18 Z981 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1227,Z2230,Z3661⟩,⟨(R u65 Z446 65),Z1437,Z2379,Z3930⟩,⟨Z718,Z1779,(R Z2805 u114 114),Z4074⟩,⟨Z1051,(R (R Z2009 u111 111) u119 119),Z3177,Z1051⟩⟩,⟨⟨Z276,Z1280,Z2268,Z3763⟩,⟨Z546,(R (R Z1495 u95 95) u125 125),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3959⟩,⟨Z814,(R u98 Z1828 98),Z2958,Z4120⟩,⟨(R u18 Z1089 18),Z2045,(R u128 (R u127 Z3294 127) 128),(R u18 Z1089 18)⟩⟩,⟨⟨Z336,Z1337,(R (R Z2325 u111 111) u125 125),Z3832⟩,⟨Z612,Z1528,Z2664,Z4019⟩,⟨(R Z941 u17 17),Z1887,(R Z3015 u114 114),Z4154⟩,⟨(R (R Z1154 u31 31) u55 55),Z2094,Z3341,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1177 u95 95) u119 119),Z2106,Z3496⟩,⟨(R Z350 u79 79),Z1369,Z2333,Z3868⟩,⟨Z617,Z1535,Z2680,Z4034⟩,⟨Z952,Z1898,(R u63 (R u59 Z3024 59) 63),Z4159⟩⟩,⟨⟨Z139,Z1210,Z2170,Z3614⟩,⟨Z402,Z1421,Z2365,Z3913⟩,⟨(R Z668 u79 79),(R u128 Z1650 128),(R (R Z2752 u119 119) u125 125),Z4056⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),(R Z3097 u64 64),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1235,Z2252,Z3688⟩,⟨Z455,Z1447,(R (R Z2458 u47 47) u64 64),Z3938⟩,⟨Z723,Z1790,(R (R Z2884 u55 55) u64 64),Z4104⟩,⟨Z1059,Z2020,(R u128 Z3214 128),Z1059⟩⟩,⟨⟨Z289,(R u18 Z1299 18),Z2283,Z3801⟩,⟨(R Z559 u79 79),Z1500,Z2623,(R (R Z3966 u15 15) u79 79)⟩,⟨Z820,(R u98 Z1839 98),Z2965,Z4127⟩,⟨(R u82 Z1109 82),Z2055,(R u128 (R u127 Z3299 127) 128),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1181 u95 95) u119 119),(R Z2115 u97 97),Z3536⟩,⟨Z382,(R Z1388 u95 95),Z2342,Z3877⟩,⟨Z638,Z1545,(R Z2696 u114 114),Z4040⟩,⟨Z962,(R Z1903 u97 97),(R u63 (R u59 Z3031 59) 63),Z4163⟩⟩,⟨⟨Z175,Z1214,Z2211,Z3618⟩,⟨(R u1 Z423 1),Z1426,Z2370,Z3918⟩,⟨Z704,(R u98 Z1736 98),Z2782,Z4063⟩,⟨(R u82 Z1010 82),(R (R Z1982 u47 47) u55 55),Z3112,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1265,Z2256,Z3739⟩,⟨Z492,(R (R Z1471 u31 31) u61 61),(R u128 Z2475 128),Z3946⟩,⟨Z791,(R Z1795 u97 97),(R u128 Z2903 128),Z4110⟩,⟨Z1069,Z2031,(R u128 Z3218 128),Z1069⟩⟩,⟨⟨Z307,(R u82 Z1322 82),(R (R Z2302 u47 47) u61 61),Z3809⟩,⟨Z593,Z1507,(R (R Z2641 u119 119) u123 123),(R (R Z3972 u15 15) u79 79)⟩,⟨(R Z828 u79 79),Z1866,(R Z2989 u50 50),Z4132⟩,⟨(R u82 Z1119 82),Z2060,Z3321,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1187,(R u98 Z2151 98),Z3543⟩,⟨Z386,(R (R Z1392 u95 95) u123 123),Z2356,(R (R Z3897 u15 15) u79 79)⟩,⟨Z652,Z1550,(R (R Z2722 u55 55) u61 61),Z4046⟩,⟨(R Z967 u81 81),(R u98 Z1936 98),Z3071,(R Z967 u81 81)⟩⟩,⟨⟨Z187,Z1222,(R (R Z2222 u111 111) u123 123),Z3641⟩,⟨(R u65 Z440 65),Z1430,Z2376,Z3925⟩,⟨Z715,(R Z1770 u33 33),Z2789,Z4069⟩,⟨Z1023,(R (R Z2005 u111 111) u119 119),(R u128 Z3116 128),Z1023⟩⟩,⟨⟨(R u65 Z239 65),Z1273,Z2262,Z3759⟩,⟨(R Z510 u66 66),Z1481,Z2488,Z3955⟩,⟨Z795,(R u34 Z1813 34),Z2946,Z4115⟩,⟨(R Z1074 u81 81),Z2042,(R u128 (R u127 Z3291 127) 128),(R Z1074 u81 81)⟩⟩,⟨⟨Z330,(R u82 Z1329 82),Z2320,Z3829⟩,⟨Z606,Z1515,(R (R Z2646 u119 119) u123 123),(R (R Z3978 u15 15) u79 79)⟩,⟨(R u82 Z910 82),Z1881,Z2997,Z4139⟩,⟨Z1129,Z2064,Z3335,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1192,(R u98 Z2160 98),Z3594⟩,⟨Z398,Z1401,Z2361,Z3903⟩,⟨Z664,(R (R Z1628 u31 31) u64 64),Z2745,Z4050⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),(R u59 Z3079 59),(R u18 Z983 18)⟩⟩,⟨⟨Z194,Z1230,Z2233,Z3680⟩,⟨(R u65 Z447 65),Z1440,Z2380,Z3931⟩,⟨Z719,Z1780,Z2878,Z4075⟩,⟨Z1052,(R (R Z2010 u111 111) u119 119),(R (R Z3198 u61 61) u64 64),Z1052⟩⟩,⟨⟨Z277,(R Z1282 u81 81),Z2269,Z3764⟩,⟨Z547,(R (R Z1496 u95 95) u125 125),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3960⟩,⟨Z815,(R u98 Z1829 98),(R (R Z2959 u123 123) u125 125),Z4121⟩,⟨(R u18 Z1094 18),Z2046,(R u128 (R u127 Z3295 127) 128),(R u18 Z1094 18)⟩⟩,⟨⟨Z342,Z1341,(R (R Z2326 u111 111) u125 125),Z3848⟩,⟨Z613,Z1529,Z2665,Z4024⟩,⟨Z948,Z1888,(R Z3016 u114 114),Z4155⟩,⟨(R (R Z1155 u31 31) u55 55),Z2096,Z3385,(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1178 u119 119),Z2109,Z3498⟩,⟨(R Z351 u79 79),Z1370,Z2335,Z3873⟩,⟨Z618,Z1536,Z2681,Z4035⟩,⟨Z953,(R Z1899 u97 97),(R u63 (R u59 Z3025 59) 63),Z4160⟩⟩,⟨⟨Z172,Z1211,Z2198,Z3615⟩,⟨Z403,Z1423,Z2367,Z3914⟩,⟨(R Z670 u79 79),(R Z1653 u95 95),Z2753,Z4059⟩,⟨(R u82 Z1007 82),Z1955,(R u128 Z3109 128),(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1259 u17 17),Z2253,Z3733⟩,⟨Z486,Z1455,(R (R Z2459 u47 47) u64 64),(R (R Z3940 u15 15) u79 79)⟩,⟨Z777,Z1791,(R u128 Z2896 128),Z4105⟩,⟨Z1063,Z2021,(R u128 Z3215 128),Z1063⟩⟩,⟨⟨(R Z294 u66 66),(R u18 Z1303 18),(R (R Z2297 u47 47) u61 61),Z3803⟩,⟨(R Z560 u79 79),Z1501,Z2624,(R (R Z3969 u15 15) u79 79)⟩,⟨Z821,(R u98 Z1841 98),Z2966,Z4128⟩,⟨(R u82 Z1113 82),Z2056,(R u128 (R u127 Z3300 127) 128),(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1182,(R Z2116 u97 97),Z3538⟩,⟨Z383,(R (R Z1389 u95 95) u123 123),Z2343,Z3878⟩,⟨(R Z639 u15 15),Z1546,(R Z2699 u114 114),Z4041⟩,⟨Z963,(R Z1904 u97 97),(R u63 (R u59 Z3035 59) 63),Z4164⟩⟩,⟨⟨Z176,Z1215,(R (R Z2217 u111 111) u123 123),Z3619⟩,⟨(R u1 Z424 1),Z1427,Z2371,(R (R Z3919 u15 15) u79 79)⟩,⟨Z706,(R u98 Z1739 98),Z2783,Z4064⟩,⟨(R u82 Z1011 82),(R (R Z1983 u47 47) u55 55),Z3113,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1267,Z2257,Z3741⟩,⟨Z497,(R (R Z1473 u31 31) u61 61),(R u128 Z2477 128),Z3950⟩,⟨Z792,(R Z1796 u97 97),(R u128 Z2905 128),Z4112⟩,⟨(R Z1070 u81 81),Z2039,(R u128 Z3219 128),(R Z1070 u81 81)⟩⟩,⟨⟨Z310,(R u82 Z1323 82),Z2307,Z3826⟩,⟨Z595,Z1509,(R (R Z2642 u119 119) u123 123),(R (R Z3975 u15 15) u79 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1872,Z2992,Z4135⟩,⟨(R u82 Z1120 82),Z2061,Z3327,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1189,(R u98 Z2152 98),Z3553⟩,⟨Z387,(R (R Z1393 u95 95) u123 123),Z2357,Z3900⟩,⟨Z653,Z1552,(R (R Z2724 u55 55) u61 61),Z4047⟩,⟨Z970,(R u98 Z1937 98),(R u59 Z3073 59),Z970⟩⟩,⟨⟨(R Z189 u66 66),Z1224,Z2223,Z3644⟩,⟨(R u65 Z441 65),Z1432,Z2377,Z3928⟩,⟨Z716,Z1777,(R Z2800 u114 114),Z4070⟩,⟨Z1038,(R Z2006 u111 111),Z3117,Z1038⟩⟩,⟨⟨Z244,Z1274,Z2265,Z3761⟩,⟨Z541,Z1490,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3956⟩,⟨Z796,(R u98 Z1826 98),Z2947,Z4118⟩,⟨Z1076,Z2043,(R u128 (R u127 Z3292 127) 128),Z1076⟩⟩,⟨⟨Z332,(R u82 Z1331 82),(R (R Z2323 u111 111) u125 125),Z3830⟩,⟨Z607,Z1516,Z2647,(R (R Z3979 u15 15) u79 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1882,Z2998,Z4140⟩,⟨(R (R Z1151 u31 31) u55 55),Z2091,Z3337,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1197,(R u98 Z2161 98),Z3595⟩,⟨Z399,Z1404,Z2362,Z3906⟩,⟨(R Z665 u79 79),(R (R Z1629 u31 31) u64 64),(R (R Z2747 u119 119) u125 125),Z4053⟩,⟨(R u82 Z997 82),(R u98 Z1944 98),(R u59 Z3080 59),(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1232,Z2240,Z3682⟩,⟨(R u65 Z449 65),Z1442,Z2381,Z3934⟩,⟨Z720,Z1781,(R (R Z2880 u55 55) u64 64),Z4076⟩,⟨Z1053,Z2011,(R (R Z3199 u61 61) u64 64),Z1053⟩⟩,⟨⟨Z282,(R Z1285 u81 81),Z2270,Z3765⟩,⟨Z548,(R (R Z1497 u95 95) u125 125),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3963 u15 15) u79 79)⟩,⟨Z816,(R u98 Z1836 98),(R (R Z2960 u123 123) u125 125),Z4122⟩,⟨(R u82 Z1103 82),Z2047,(R u128 (R u127 Z3296 127) 128),(R u82 Z1103 82)⟩⟩,⟨⟨Z345,(R u59 Z1345 59),(R (R Z2328 u111 111) u125 125),Z3854⟩,⟨Z614,Z1532,(R Z2671 u50 50),Z4028⟩,⟨Z949,Z1892,(R Z3017 u114 114),Z4156⟩,⟨Z1156,Z2100,Z3445,Z1156⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1179 u95 95) u119 119),(R Z2112 u97 97),Z3517⟩,⟨(R Z352 u79 79),Z1375,Z2339,Z3874⟩,⟨Z628,Z1538,Z2682,Z4038⟩,⟨Z960,(R Z1900 u97 97),(R u63 (R u59 Z3029 59) 63),Z4161⟩⟩,⟨⟨Z173,Z1212,Z2200,Z3616⟩,⟨Z404,Z1424,Z2368,Z3916⟩,⟨Z671,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2755,Z4060⟩,⟨(R u82 Z1008 82),Z1958,(R u128 Z3110 128),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1262,Z2254,Z3735⟩,⟨Z488,(R (R Z1469 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3944⟩,⟨Z789,Z1792,(R u128 Z2899 128),Z4108⟩,⟨Z1064,Z2025,(R u128 Z3216 128),Z1064⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1316 82),(R (R Z2299 u47 47) u61 61),Z3806⟩,⟨(R Z564 u79 79),Z1503,Z2630,(R (R Z3970 u15 15) u79 79)⟩,⟨(R Z826 u79 79),Z1850,Z2977,Z4129⟩,⟨(R u82 Z1114 82),Z2057,(R u128 Z3316 128),(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1184,(R u98 Z2145 98),Z3540⟩,⟨Z384,(R (R Z1390 u95 95) u123 123),Z2344,Z3879⟩,⟨Z650,Z1548,Z2700,Z4044⟩,⟨(R Z964 u81 81),(R u34 Z1910 34),(R u63 (R u59 Z3036 59) 63),Z4165⟩⟩,⟨⟨Z184,Z1216,(R (R Z2219 u111 111) u123 123),Z3632⟩,⟨(R u65 Z434 65),Z1428,Z2374,Z3923⟩,⟨Z707,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2787,Z4067⟩,⟨(R u82 Z1012 82),(R (R Z1984 u47 47) u55 55),(R u128 Z3114 128),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1268,Z2258,Z3756⟩,⟨Z498,Z1478,(R u128 Z2478 128),Z3951⟩,⟨Z793,Z1799,Z2912,Z4113⟩,⟨(R Z1071 u81 81),Z2040,Z3222,(R Z1071 u81 81)⟩⟩,⟨⟨(R Z322 u15 15),(R u82 Z1325 82),Z2309,Z3827⟩,⟨Z596,Z1510,(R Z2644 u123 123),(R (R Z3976 u15 15) u79 79)⟩,⟨(R u82 Z906 82),(R Z1874 u33 33),Z2994,Z4136⟩,⟨(R u82 Z1121 82),Z2062,Z3328,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1190,(R u98 Z2154 98),Z3589⟩,⟨Z388,Z1394,Z2358,Z3901⟩,⟨Z654,Z1606,(R (R Z2726 u55 55) u61 61),Z4048⟩,⟨(R u18 Z972 18),(R u98 Z1938 98),(R u59 Z3074 59),(R u18 Z972 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1225,Z2229,Z3651⟩,⟨(R u65 Z443 65),Z1436,Z2378,Z3929⟩,⟨Z717,Z1778,(R Z2801 u114 114),Z4073⟩,⟨(R Z1044 u17 17),(R (R Z2008 u111 111) u119 119),(R Z3121 u123 123),(R Z1044 u17 17)⟩⟩,⟨⟨Z275,Z1277,Z2267,Z3762⟩,⟨Z542,(R Z1494 u95 95),Z2525,Z3957⟩,⟨Z797,(R u98 Z1827 98),Z2948,Z4119⟩,⟨(R u18 Z1081 18),Z2044,(R u128 (R u127 Z3293 127) 128),(R u18 Z1081 18)⟩⟩,⟨⟨Z333,(R u82 Z1332 82),(R Z2324 u111 111),Z3831⟩,⟨Z611,Z1527,Z2652,(R (R Z3980 u15 15) u79 79)⟩,⟨Z917,Z1886,Z3001,Z4153⟩,⟨(R (R Z1153 u31 31) u55 55),Z2093,Z3339,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1200,(R u98 Z2163 98),Z3596⟩,⟨Z400,Z1407,Z2363,Z3909⟩,⟨(R Z666 u79 79),(R (R Z1630 u31 31) u64 64),(R (R Z2748 u119 119) u125 125),Z4054⟩,⟨(R u82 Z998 82),(R u98 Z1948 98),(R u59 Z3081 59),(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1233,Z2242,Z3684⟩,⟨(R u65 Z450 65),Z1444,Z2435,Z3935⟩,⟨Z721,Z1782,(R (R Z2881 u55 55) u64 64),Z4077⟩,⟨Z1057,Z2016,(R (R Z3200 u61 61) u64 64),Z1057⟩⟩,⟨⟨Z287,(R Z1286 u81 81),Z2275,Z3774⟩,⟨Z554,(R Z1498 u125 125),Z2594,(R (R Z3964 u15 15) u79 79)⟩,⟨Z817,(R u98 Z1837 98),(R (R Z2961 u123 123) u125 125),Z4123⟩,⟨(R u82 Z1107 82),Z2052,(R u128 (R u127 Z3297 127) 128),(R u82 Z1107 82)⟩⟩,⟨⟨(R Z347 u79 79),(R u59 Z1350 59),Z2329,Z3860⟩,⟨Z615,Z1533,Z2678,Z4030⟩,⟨Z950,Z1893,(R u63 (R u59 Z3019 59) 63),Z4157⟩,⟨Z1158,Z2102,Z3488,Z1158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
