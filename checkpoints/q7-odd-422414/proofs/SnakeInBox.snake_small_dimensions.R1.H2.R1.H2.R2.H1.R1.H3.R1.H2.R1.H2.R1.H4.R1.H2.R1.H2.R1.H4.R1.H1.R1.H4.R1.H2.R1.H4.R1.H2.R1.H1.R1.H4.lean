import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2546950 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126456320278586) (lf 90119) (lf 90119)) (lf 102816082649227) (lf 114363102478478) (lf 16712114361)) (node (lf 113809185431687) (lf 1466419) (lf 12617969311018801217558) (lf 3522833)) (node (lf 963870385950048390) (lf 4094124075) (lf 139103053652125) (lf 3473751)) (node (lf 53328528793617) (lf 127008023109831) (lf 68727060930667) (lf 1425454))) (node (node (node (lf 10134610055) (lf 117661569302606) (lf 10134610055) (lf 10134610055)) (lf 12684992683) (lf 132505178595533) (lf 13946297028757492023354)) (node (lf 1187857) (lf 1089973376486105234) (lf 66526963769429) (lf 3211559)) (node (lf 120407194837147) (lf 35738222026797) (lf 194621209395299) (lf 3506535)) (node (lf 160532187676712) (lf 15638012103) (lf 1657386792527724592) (lf 102265050841116))) (node (node (node (lf 10403029131) (lf 131956025983066) (lf 10403029131) (lf 10403029131)) (lf 96218744414351) (lf 47834460741651) (lf 1139544861982818492)) (node (lf 5570224147) (lf 16443220149) (lf 121510733439179) (lf 3522871)) (node (lf 51131384569869) (lf 139100906021021) (lf 127558852821158) (lf 3252619)) (node (lf 127005875314855) (lf 120410416439435) (lf 63228563054643) (lf 119857371365406))) (node (node (node (lf 17043571204107) (lf 133056611369066) (lf 17043571204107) (lf 17043571204107)) (lf 62126769446929) (lf 6241820755) (lf 3227907)) (node (lf 30238650327059) (lf 35737953558581) (lf 53332555702301) (lf 3162439)) (node (lf 1288047087694594062) (lf 696397) (lf 1080992019110232232) (lf 95667175669776)) (node (lf 11342766217) (lf 13758980237) (lf 136905641320629) (lf 105565330604086)))) (node (node (node (node (lf 1204359) (lf 136351925076026) (lf 1204359) (lf 1204359)) (lf 837765199746654346) (lf 53331750412365) (lf 136904835801273)) (node (lf 96217938911371) (lf 63225610002451) (lf 119311441748167) (lf 3408159)) (node (lf 17044376608779) (lf 3959775259) (lf 1585320401323098192) (lf 3244381)) (node (lf 53330676293661) (lf 963883583378350214) (lf 132507057873069) (lf 1687630))) (node (node (node (lf 13355901063) (lf 128656685744206) (lf 13355901063) (lf 13355901063)) (lf 15906250925) (lf 114912858284177) (lf 8389501021)) (node (lf 114908697059469) (lf 4094107701) (lf 123709622509769) (lf 3359023)) (node (lf 120407060603019) (lf 68723839311925) (lf 16242262243) (lf 3309929)) (node (lf 12081004712) (lf 15638143177) (lf 16175177905) (lf 123155772080156))) (node (node (node (lf 13624270987) (lf 126458870415456) (lf 13624270987) (lf 13624270987)) (lf 96768768655502) (lf 133605092925651) (lf 2072769)) (node (lf 10134659219) (lf 1396146674501730326) (lf 120960977617050) (lf 3375425)) (node (lf 121506840682651) (lf 35738222010417) (lf 66528037642343) (lf 3473785)) (node (lf 127005338427527) (lf 1053955576194228362) (lf 133605898215603) (lf 131951999451166))) (node (node (node (lf 25840603750411) (lf 136355548954736) (lf 25840603750411) (lf 25840603750411)) (lf 106114751783081) (lf 5973385237) (lf 3326211)) (node (lf 47830836371463) (lf 66524816023593) (lf 123709890977997) (lf 3162443)) (node (lf 88521357615247) (lf 1745101) (lf 7315742819) (lf 113259361976336)) (node (lf 15637815465) (lf 14832738445) (lf 1135043461982863540) (lf 123157516910646)))) (node (node (node (node (lf 1543626759) (lf 119859653066816) (lf 1543626759) (lf 1543626759)) (lf 7315234859) (lf 62128917192783) (lf 1024091)) (node (lf 113810124955783) (lf 133603213615283) (lf 118761685926038) (lf 3522847)) (node (lf 50029859659795) (lf 102816351084699) (lf 123709890961569) (lf 3473761)) (node (lf 123705863954589) (lf 5973286983) (lf 1135039063399415980) (lf 1884262))) (node (node (node (lf 110512261111943) (lf 138552290541646) (lf 110512261111943) (lf 110512261111943)) (lf 1433647) (lf 123709085556881) (lf 16980549869)) (node (lf 7674566190327676371080) (lf 12416622771) (lf 1117015867454570696) (lf 3522863)) (node (lf 102815008776331) (lf 106115557187765) (lf 1612345848116297766) (lf 3441009)) (node (lf 56628003266567) (lf 1663051) (lf 1085497268139327664) (lf 136349911810076))) (node (node (node (lf 7453250302387237781643) (lf 136354475212896) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 35737416622121) (lf 133605361377491) (lf 1974497)) (node (lf 14161207443) (lf 100617327796375) (lf 53332555817045) (lf 3506497)) (node (lf 121508719763613) (lf 1441187618644951072) (lf 13282160193960348811304) (lf 3219847)) (node (lf 1035927981128999046) (lf 6241787981) (lf 133605831098546) (lf 102266258800686))) (node (node (node (lf 43432789794823) (lf 138555109113976) (lf 43432789794823) (lf 43432789794823)) (lf 132504104607919) (lf 16443416787) (lf 3514795)) (node (lf 118209782145171) (lf 136902151184567) (lf 121510733455517) (lf 3457359)) (node (lf 87971601793166) (lf 56630687899719) (lf 130307900334251) (lf 126453501706256)) (node (lf 1400875) (lf 1504246261309063182) (lf 2039929) (lf 133053121708086)))) (node (node (node (node (lf 4764917767) (lf 131954281152576) (lf 4764917767) (lf 4764917767)) (lf 4094009357) (lf 62128917192777) (lf 942139)) (node (lf 7600770206283894702214) (lf 133602945163411) (lf 53332287348821) (lf 3260709)) (node (lf 85232590957988797898440714) (lf 846779546229620890) (lf 15101272225) (lf 3342691)) (node (lf 106113677893777) (lf 7047159881) (lf 1974385) (lf 2031736))) (node (node (node (lf 2885804043) (lf 138552827412566) (lf 2885804043) (lf 2885804043)) (lf 1360113478899384334) (lf 8855446076609906966672) (lf 16980484285)) (node (lf 7674638256168252833928) (lf 12685090997) (lf 6241869899) (lf 3359031)) (node (lf 120409073868939) (lf 103916399665309) (lf 128108608643239) (lf 3539313)) (node (lf 100617059377319) (lf 129206509478091) (lf 7852679219) (lf 102265185058846))) (node (node (node (lf 112711552868493) (lf 133056342933606) (lf 112711552868493) (lf 112711552868493)) (lf 35737416605713) (lf 981902380739747986) (lf 3162371)) (node (lf 7748434236364146507923) (lf 828762948696850582) (lf 68725718605853) (lf 3195205)) (node (lf 8117414155484147122316) (lf 12953526449) (lf 136904835915977) (lf 3383707)) (node (lf 7046832169) (lf 6241755149) (lf 66528305913909) (lf 126455514972206))) (node (node (lf 96216999387275) (lf 8855301943827497320616) (lf 16443482325) (lf 3227913)) (node (lf 118209782145159) (lf 1116998273120780456) (lf 139103322218709) (lf 3162451)) (node (lf 18144022470673) (lf 118211393167559) (lf 129758144512170) (lf 136349106503696)) (node (lf 102816082665643) (lf 114912858267791) (lf 1693419988130267192) (lf 113262180548666))))) (node (node (node (node (node (lf 155655) (lf 128655343566906) (lf 155655) (lf 155655)) (lf 129205167055019) (lf 114363102445710) (lf 16712016089)) (node (lf 96217938927759) (lf 32439284441139) (lf 1540279456911474710) (lf 3244315)) (node (lf 963870386419851398) (lf 4094124059) (lf 8265136760400524181660) (lf 3490135)) (node (lf 53330676293663) (lf 118211393151111) (lf 13429788191944845393964) (lf 1490998))) (node (node (node (lf 11208351879) (lf 119860592590926) (lf 11208351879) (lf 11208351879)) (lf 11611234445) (lf 114912858316945) (lf 2072701)) (node (lf 82209907429036952849072140) (lf 3825639475) (lf 66526963769417) (lf 3309863)) (node (lf 102814874558611) (lf 35738222026781) (lf 133606435250403) (lf 3539303)) (node (lf 1417385) (lf 14564335817) (lf 1657386792259289136) (lf 105563585773596))) (node (node (node (lf 11476770955) (lf 133055537627226) (lf 11476770955) (lf 11476770955)) (lf 792729753094504590) (lf 63228026216531) (lf 2072825)) (node (lf 3422773267) (lf 1499191) (lf 121510733439131) (lf 3244349)) (node (lf 85837127663781805736280084) (lf 139101174472861) (lf 127558852591782) (lf 3375481)) (node (lf 127004935774343) (lf 129206509461643) (lf 134706483716307) (lf 123155906297886))) (node (node (node (lf 25840603766799) (lf 136355146301546) (lf 25840603766799) (lf 25840603766799)) (lf 106114751783085) (lf 7852433491) (lf 3252619)) (node (lf 47830836371475) (lf 35737953558569) (lf 68725987057693) (lf 3211591)) (node (lf 1288047087694561294) (lf 178126521466952) (lf 1117020816129196200) (lf 100065222246416)) (node (lf 15637749927) (lf 14832771277) (lf 139104664576213) (lf 113261912113206)))) (node (node (node (node (lf 1204363) (lf 138550948364346) (lf 1204363) (lf 1204363)) (lf 1053937981860438154) (lf 62127843434573) (lf 1121530463204868280)) (node (lf 113810124955787) (lf 11289920815357093109778) (lf 119311441748119) (lf 3440927)) (node (lf 32437673631771) (lf 103916399648939) (lf 1585320401323098144) (lf 3318163)) (node (lf 53330676293649) (lf 1035941177416278150) (lf 139104127639757) (lf 1753174))) (node (node (node (lf 13356032135) (lf 131955220676686) (lf 13356032135) (lf 13356032135)) (lf 12684992653) (lf 132506252353743) (lf 8389369917)) (node (lf 114909770817679) (lf 3825639445) (lf 136904298930391) (lf 3440943)) (node (lf 120409073885339) (lf 35738221912093) (lf 1892455) (lf 3342697)) (node (lf 1368103) (lf 14564270217) (lf 16175145169) (lf 126454307012636))) (node (node (node (lf 11476885643) (lf 128657893703776) (lf 11476885643) (lf 11476885643)) (lf 96218677297294) (lf 118211795902611) (lf 2040049)) (node (lf 12013707411) (lf 1396146124410372118) (lf 120960977551514) (lf 3408193)) (node (lf 103914386186381) (lf 1441187618913452080) (lf 62129454243881) (lf 3506553)) (node (lf 127005875298439) (lf 1053962173263995018) (lf 134156727894226) (lf 133051511095326))) (node (node (node (lf 43432789794827) (lf 138554572243056) (lf 43432789794827) (lf 43432789794827)) (lf 97318524493969) (lf 7852499029) (lf 3350935)) (node (lf 47832447049751) (lf 106115288719541) (lf 139103322218715) (lf 3342667)) (node (lf 88521357582479) (lf 14228750536) (lf 7315742795) (lf 117657408552976)) (node (lf 12416524425) (lf 8707854109071898132620) (lf 1117027414004367540) (lf 126456051843126)))) (node (node (node (node (lf 2617368583) (lf 123158187999296) (lf 2617368583) (lf 2617368583)) (lf 4094042157) (lf 53331750412305) (lf 1024059)) (node (lf 113811198697607) (lf 133602810945683) (lf 118761685827734) (lf 3178789)) (node (lf 32437673615371) (lf 103366643826858) (lf 15101305041) (lf 3490145)) (node (lf 106113677910161) (lf 7047028807) (lf 1080994218401956012) (lf 1917034))) (node (node (node (lf 1138699) (lf 126458199326806) (lf 1138699) (lf 1138699)) (lf 26941189316623) (lf 132505178579089) (lf 16980549853)) (node (lf 7674638247921714299016) (lf 12685058227) (lf 1117015867454554312) (lf 3162419)) (node (lf 120407194820747) (lf 106115557187757) (lf 1612345848116068390) (lf 3457393)) (node (lf 10846928735012546469894) (lf 58829979639883) (lf 1990771) (lf 138548935098396))) (node (node (node (lf 42333143965709) (lf 138553498501216) (lf 42333143965709) (lf 42333143965709)) (lf 35737416622097) (lf 120410953375891) (lf 1974465)) (node (lf 12013756563) (lf 828762948696850582) (lf 53332555817037) (lf 3522881)) (node (lf 8117288054694580748428) (lf 12953559225) (lf 13282196222757367775272) (lf 3342715)) (node (lf 3288670247) (lf 7315529805) (lf 2007157) (lf 105564793733166))) (node (node (lf 43433863536647) (lf 132503030849681) (lf 14832836821) (lf 3547567)) (node (lf 100615985488007) (lf 136901614297257) (lf 139103053766861) (lf 3490127)) (node (lf 87971601760398) (lf 56630687948871) (lf 130307900137643) (lf 128652524994576)) (node (lf 32438747504683) (lf 1504246261309030414) (lf 66528306077785) (lf 136351656640566)))) (node (node (node (node (lf 10134560903) (lf 133053792796736) (lf 10134560903) (lf 10134560903)) (lf 7315365933) (lf 62128917192721) (lf 876635)) (node (lf 7600842263877932630150) (lf 133603213598867) (lf 53332287348809) (lf 3309861)) (node (lf 87421711769747) (lf 102816283967642) (lf 15101206689) (lf 3359079)) (node (lf 1008911880453079196) (lf 5973286921) (lf 62129454063665) (lf 2064508))) (node (node (node (lf 5033287691) (lf 123159932829786) (lf 5033287691) (lf 5033287691)) (lf 1360112928808026126) (lf 8855446076609906933904) (lf 16980353213)) (node (lf 1204243) (lf 12416622741) (lf 51133398212635) (lf 3424567)) (node (lf 6862900449933387776138) (lf 139100906021045) (lf 128108608413863) (lf 3178869)) (node (lf 96218610196615) (lf 129207314784459) (lf 64329148424243) (lf 105563719991326))) (node (node (node (lf 918828891648401546) (lf 136354877866086) (lf 918828891648401546) (lf 918828891648401546)) (lf 62126769446957) (lf 1089988771796639890) (lf 3187075)) (node (lf 116560313360530) (lf 101167352037526) (lf 68725987057749) (lf 3227973)) (node (lf 1302559) (lf 12953526433) (lf 136904835915945) (lf 1179664)) (node (lf 7046897705) (lf 14027432139) (lf 13724936101522781667380) (lf 131953073193006))) (node (node (lf 113809185431691) (lf 8855301943827497320592) (lf 1761367) (lf 3244301)) (node (lf 819742003734659206) (lf 1116998273120764072) (lf 139103322218701) (lf 3342675)) (node (lf 35736342749213) (lf 127007486189767) (lf 129758144315562) (lf 138548129792016)) (node (lf 129204361732267) (lf 113813078204559) (lf 1693419988130136120) (lf 117660227125306))))) (node (node (node (node (node (lf 141838208024582) (lf 131953878499386) (lf 141838208024582) (lf 141838208024582)) (lf 129204361715851) (lf 113813011087502) (lf 16712016057)) (node (lf 113810124972175) (lf 63225610018867) (lf 1540279456911376406) (lf 3391773)) (node (lf 1269787) (lf 3959840811) (lf 9298167940976408625308) (lf 3539287)) (node (lf 35736342732817) (lf 127007486173319) (lf 139104396091627) (lf 1523770))) (node (node (node (lf 13355835527) (lf 123159127523406) (lf 13355835527) (lf 13355835527)) (lf 15906218155) (lf 123709085573321) (lf 8389566557)) (node (lf 82209907429036952849072136) (lf 4094074931) (lf 123709622509781) (lf 3162411)) (node (lf 120407060603027) (lf 68723839311931) (lf 15705358563) (lf 3178857)) (node (lf 1482921) (lf 15638077641) (lf 132507057856689) (lf 113260167282716))) (node (node (node (lf 10403045515) (lf 136354072559706) (lf 10403045515) (lf 10403045515)) (lf 96768768688294) (lf 12470512453668838203410) (lf 2072817)) (node (lf 5570256915) (lf 1396146674501828646) (lf 120410684874907) (lf 3277117)) (node (lf 85837127663781805736280076) (lf 9298023808193998979228) (lf 127008761233574) (lf 3424633)) (node (lf 100617059360903) (lf 129207314768011) (lf 134706483716275) (lf 126454441230366))) (node (node (node (lf 43432789811215) (lf 138554169589866) (lf 43432789811215) (lf 43432789811215)) (lf 97318524526737) (lf 6241853525) (lf 3285391)) (node (lf 47832446984211) (lf 66524816023607) (lf 105181121517887267174711324) (lf 3293511)) (node (lf 1288046537603203086) (lf 1679561) (lf 1117024664621220008) (lf 102264245534736)) (node (lf 12416589993) (lf 15906513101) (lf 139104664576181) (lf 117659958689846)))) (node (node (node (node (lf 9799024774) (lf 113262583201856) (lf 9799024774) (lf 9799024774)) (lf 1053944578930204810) (lf 53331750412361) (lf 1024115)) (node (lf 113811198697611) (lf 102816619602099) (lf 118211661586583) (lf 3473695)) (node (lf 50029859676187) (lf 103916399648923) (lf 1585320401323032608) (lf 3375457)) (node (lf 88521357631633) (lf 1035945575462789254) (lf 139104127639725) (lf 1785946))) (node (node (node (lf 7305658333200028598407) (lf 133054732320846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906349229) (lf 123709085573265) (lf 68727329366077)) (node (lf 114910844690577) (lf 7852204085) (lf 136903762043081) (lf 3457327)) (node (lf 102815008776339) (lf 68723839311901) (lf 57731273252903) (lf 3244397)) (node (lf 56628003282983) (lf 15638012041) (lf 16175145137) (lf 128653330300956))) (node (node (node (lf 13624369291) (lf 131956428636256) (lf 13624369291) (lf 13624369291)) (lf 1450033) (lf 133605361361107) (lf 2040033)) (node (lf 10403111059) (lf 101717107957911) (lf 120410617757850) (lf 3440961)) (node (lf 121506572230797) (lf 1441187618913452064) (lf 66527500755017) (lf 3539321)) (node (lf 819750800968704134) (lf 1679437) (lf 134156727894194) (lf 136350046027806))) (node (node (node (lf 43433863536651) (lf 136355683172466) (lf 43433863536651) (lf 43433863536651)) (lf 132503030849705) (lf 14564368595) (lf 3449251)) (node (lf 100615985488019) (lf 136901614297269) (lf 123709890977949) (lf 3359055)) (node (lf 720663361889681550) (lf 1630279) (lf 7315742763) (lf 119856431841296)) (node (lf 15637881001) (lf 1695823) (lf 1135041812513849524) (lf 128655075131446)))) (node (node (node (node (lf 4764852231) (lf 126456722931776) (lf 4764852231) (lf 4764852231)) (lf 3288702989) (lf 62127843434513) (lf 942187)) (node (lf 113811198828687) (lf 102816619585683) (lf 118211594469526) (lf 3195173)) (node (lf 50029859659787) (lf 103366643826842) (lf 15101304993) (lf 3514795)) (node (lf 123705863954577) (lf 5973352521) (lf 1135037413930401964) (lf 1966192))) (node (node (node (lf 2885787659) (lf 131955757547606) (lf 2885787659) (lf 2885787659)) (lf 1360113478899417126) (lf 123709085524113) (lf 16980549821)) (node (lf 7674638256168252850316) (lf 12148170901) (lf 1794139) (lf 3277107)) (node (lf 120409073901723) (lf 106115557187741) (lf 1612345298024710182) (lf 3482023)) (node (lf 10847144907794660253702) (lf 12175328519691929477130) (lf 7852679267) (lf 95668115193886))) (node (node (node (lf 9887797121271134789642) (lf 128658296356966) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 62126769446959) (lf 133605092909203) (lf 1843393)) (node (lf 14161240211) (lf 101167352135846) (lf 68725987057755) (lf 3547567)) (node (lf 8117414157133615939732) (lf 12953559217) (lf 132506789404873) (lf 3391869)) (node (lf 3825541159) (lf 5436448781) (lf 66528306159701) (lf 119858445107246))) (node (node (lf 43433863667727) (lf 106114751766673) (lf 16443449557) (lf 3383707)) (node (lf 118208171532423) (lf 1116998273120780468) (lf 121510733389981) (lf 3539279)) (node (lf 87421510402190) (lf 12027736546106405347334) (lf 129207851638955) (lf 131951059927056)) (node (lf 58827831894059) (lf 1504245711217672206) (lf 66527500640313) (lf 138550679928886)))) (node (node (node (node (lf 11208302727) (lf 136352327729216) (lf 11208302727) (lf 11208302727)) (lf 7315234829) (lf 101553901283135817486237712) (lf 876603)) (node (lf 7600842271574581174410) (lf 837769598330101906) (lf 66526963769431) (lf 3326245)) (node (lf 87421711769739) (lf 1548349) (lf 1013430876934635680) (lf 3424615)) (node (lf 1008911880453062800) (lf 14027399367) (lf 1657386792527921232) (lf 86871887822876))) (node (node (node (lf 2885902347) (lf 126458467762266) (lf 2885902347) (lf 2885902347)) (lf 97318524510375) (lf 8855446076609772716176) (lf 139104664395965)) (node (lf 1812127763) (lf 16443187381) (lf 6241869851) (lf 3473719)) (node (lf 8043492070650799079562) (lf 103916399599773) (lf 127008828350631) (lf 3309941)) (node (lf 127005338443943) (lf 120410282221707) (lf 7718330451) (lf 113260301500446))) (node (node (node (lf 918828892453707914) (lf 138553901154406) (lf 918828892453707914) (lf 918828892453707914)) (lf 35737416572945) (lf 1089990970819895442) (lf 3195139)) (node (lf 116560313417877) (lf 100617260679318) (lf 53332555767837) (lf 3293509)) (node (lf 17044242358287) (lf 12953460897) (lf 128108608430249) (lf 85771570872336)) (node (lf 11879653543) (lf 14832738507) (lf 139104933028083) (lf 136351119769646))) (node (node (lf 87420906365063) (lf 8855301943827497287824) (lf 48934106488855) (lf 3457297)) (node (lf 963857191810515078) (lf 1531963) (lf 139103322218653) (lf 3359063)) (node (lf 53328528793629) (lf 113812943986823) (lf 129207784521898) (lf 1277980)) (node (lf 102815948431499) (lf 114363102478534) (lf 1693419987324829752) (lf 119859250413626))))) (node (node (node (node (node (lf 1138823) (lf 133053390143546) (lf 1138823) (lf 1138823)) (lf 129205167022219) (lf 1712209) (lf 16711884985)) (node (lf 113811198713999) (lf 32439284424723) (lf 1540278906820018198) (lf 3359007)) (node (lf 17044376608787) (lf 3959840795) (lf 1843297) (lf 3359067)) (node (lf 53328528777233) (lf 127008023044231) (lf 132507057873101) (lf 1572928))) (node (node (node (lf 11208417415) (lf 126457662455886) (lf 11208417415) (lf 11208417415)) (lf 12685025453) (lf 132505178595529) (lf 8389566525)) (node (lf 82209907429036952849055752) (lf 7852171315) (lf 136903762043093) (lf 3309867)) (node (lf 102814874558603) (lf 35738221977629) (lf 16242229475) (lf 3211625)) (node (lf 1482925) (lf 14027399305) (lf 16175177937) (lf 119857237147676))) (node (node (node (lf 11476787339) (lf 138553095848026) (lf 11476787339) (lf 11476787339)) (lf 96768768688270) (lf 120410953392339) (lf 2072801)) (node (lf 5570453523) (lf 1396146674501828630) (lf 120960977617098) (lf 3350935)) (node (lf 103914654638235) (lf 1581121) (lf 1908841) (lf 3449251)) (node (lf 127005875364007) (lf 981897982156300426) (lf 134706483585203) (lf 128653464518686))) (node (node (node (lf 43433863553039) (lf 133057014022256) (lf 43433863553039) (lf 43433863553039)) (lf 132503030849709) (lf 7852466261) (lf 3293443)) (node (lf 30238650327047) (lf 66524816023605) (lf 123709890978005) (lf 3342663)) (node (lf 88521357615255) (lf 1745097) (lf 1925227) (lf 105562780467216)) (node (lf 11879653513) (lf 15906611405) (lf 134706483601589) (lf 119858981978166)))) (node (node (node (node (lf 1105927) (lf 117660629778496) (lf 1105927) (lf 1105927)) (lf 4094009387) (lf 62127843434569) (lf 1024107)) (node (lf 96217938911367) (lf 133602945179827) (lf 118761685926086) (lf 3490079)) (node (lf 32437673615379) (lf 103916399583387) (lf 1585320401054597152) (lf 3440993)) (node (lf 106113677910173) (lf 1646665) (lf 130307900154029) (lf 1835104))) (node (node (node (lf 1188989886728839174) (lf 136353267253326) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 15906218125) (lf 132505178595473) (lf 14020088509751603462204)) (node (lf 6493974569610265067656) (lf 7852236853) (lf 1117015867454570708) (lf 3506479)) (node (lf 120407194820755) (lf 95509714816837451367415836) (lf 1612345848116297798) (lf 3375473)) (node (lf 56628540203047) (lf 8560262142083443769480) (lf 16174948529) (lf 131951865233436))) (node (node (node (lf 13624500363) (lf 133055940280416) (lf 13624500363) (lf 13624500363)) (lf 35737416622125) (lf 133604958691475) (lf 2040001)) (node (lf 12013723795) (lf 101717107859607) (lf 1810525) (lf 3473729)) (node (lf 103914654638229) (lf 1441187618913386528) (lf 66528037642313) (lf 3187075)) (node (lf 1035923583082487942) (lf 7315497035) (lf 134156727763122) (lf 138549069316126))) (node (node (node (lf 25840603750407) (lf 138554706460786) (lf 25840603750407) (lf 25840603750407)) (lf 106114751783057) (lf 14832804051) (lf 3482023)) (node (lf 118208171532435) (lf 106115288719529) (lf 139103053766869) (lf 3440975)) (node (lf 87971601793174) (lf 47834058006599) (lf 130307900334283) (lf 123154966773776)) (node (lf 8560118009301034123400) (lf 1504246261309063238) (lf 1135043461982617780) (lf 131953610063926)))) (node (node (node (node (lf 2617434119) (lf 128655746220096) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 62128917192781) (lf 942171)) (node (lf 6420178585566483398790) (lf 133603213631667) (lf 1777753) (lf 3227941)) (node (lf 50031738740763) (lf 103366643761306) (lf 15101272273) (lf 3539297)) (node (lf 123708011454623) (lf 7047094345) (lf 1135039063399170220) (lf 1982578))) (node (node (node (lf 1812062219) (lf 133055269191766) (lf 1812062219) (lf 1812062219)) (lf 1360113478899417102) (lf 132505178546321) (lf 16980484317)) (node (lf 7674638256168252850312) (lf 16443154611) (lf 6241869907) (lf 3309875)) (node (lf 120409073868947) (lf 139101174472891) (lf 128108608643271) (lf 3506545)) (node (lf 10847144912192706764806) (lf 120410416455883) (lf 7852679251) (lf 100066161770526))) (node (node (node (lf 95118293082253) (lf 131956831289446) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688721) (lf 133605361344659) (lf 1135043461647171776)) (node (lf 14161436819) (lf 101167352135830) (lf 53332555816989) (lf 3178821)) (node (lf 8117414157133615939724) (lf 12953559201) (lf 132506789404841) (lf 3416479)) (node (lf 3825606697) (lf 7315628109) (lf 66528306159669) (lf 123156980039726))) (node (node (lf 87420906365067) (lf 106114751733905) (lf 14564368533) (lf 3211529)) (node (lf 118209782210711) (lf 1116994424628740264) (lf 139103053766813) (lf 3211601)) (node (lf 1318945) (lf 12027736550504451858438) (lf 129758144512202) (lf 133050571571216)) (node (lf 10994736881380184383498) (lf 114912858300559) (lf 1693419988130267224) (lf 105565599039546)))) (node (node (node (node (lf 13355786375) (lf 138551351017536) (lf 13355786375) (lf 13355786375)) (lf 11879686315) (lf 123709085573325) (lf 745531)) (node (lf 7600842271574581174406) (lf 1089971177462849682) (lf 66526426882121) (lf 3162407)) (node (lf 102815008792731) (lf 35738222026805) (lf 1859683) (lf 3457383)) (node (lf 368681) (lf 14564270279) (lf 1657386792527921200) (lf 100066027552796))) (node (node (node (lf 9597722763) (lf 128657491050586) (lf 9597722763) (lf 9597722763)) (lf 97318524477583) (lf 1728595) (lf 139104127525053)) (node (lf 3422740499) (lf 12685058197) (lf 12765561280206010400794) (lf 3506487)) (node (lf 1286173) (lf 139100906021037) (lf 127558852821190) (lf 3342709)) (node (lf 100616656707719) (lf 129207314800843) (lf 7718330419) (lf 117658348077086))) (node (node (node (lf 1171471) (lf 131957099724906) (lf 1171471) (lf 1171471)) (lf 62126769446953) (lf 1089990970954113170) (lf 3219847)) (node (lf 1237015) (lf 1515577) (lf 68725987057741) (lf 3342661)) (node (lf 1288047087694594070) (lf 869298094524989600) (lf 1117024664621465800) (lf 86871082516496)) (node (lf 12416524455) (lf 15906480331) (lf 136905641320661) (lf 102266795671606))) (node (node (lf 96216999387271) (lf 8855301943827363070096) (lf 1540279456911474758) (lf 3490065)) (node (lf 963870386419851410) (lf 4094124083) (lf 139103053717661) (lf 3424599)) (node (lf 35736342749201) (lf 127008023060679) (lf 1941613) (lf 1294366)) (node (lf 129205167038635) (lf 936862535504150670) (lf 16712114393) (lf 123157785346106))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f5e3b782570fad 0x1f4e12b82610fa5 0x1f4c3b082550ecd 0x168c10b85828fa7) (w 0x10441f748738b3a 0x21de1d1836a90eb 0x21e620284030772 0xee443984070801)) (q (w 0xe742004873879a 0x9843bc487b880a 0x21f620384290b46 0x21f4201836d0a5d) (w 0x1ccc38f887306d6 0x21f63e985a290e7 0x8da43fc52f10b5 0x1f143ec877100c6))) (q (q (w 0x19d4354871b0a5e 0x22063e985a30e5e 0x1b24441c7590e35 0x94c1a88535110b) (w 0x1dd42fa8183035e 0x21343f787c90fb6 0x1a1a443c86910ae 0x222e36488898eb2)) (q (w 0x45c1a8888d82be 0x20f43e288010306 0x1aaa447c5f50a92 0x14d411a871d0e8e) (w 0x216c3f987dd035e 0x152444788489123 0x221e44387d31122 0x5c40ac84230339)))) (q (q (q (w 0x10c07d80db0802 0x223e00580470096 0x88c1f58423110d 0x3bc06683150412) (w 0x37c0f8888f001a 0x21242a488508447 0x224e2a48790910f 0xd3a44ac7590d91)) (q (w 0x45c191815f1116 0x1f3440487b10306 0x1f4c4438893108a 0x10c20081590846) (w 0x34023804b040e 0x88c07880f701b6 0xee42bb851f0af6 0x57a0acc79501be))) (q (q (w 0x1f344048183022e 0x11c04b4223908a 0x2266103800c912f 0x225c20084071101) (w 0x19143ca81f10c92 0x3bc447800c9103 0x33418a488f81ee 0x1640068209112f)) (q (w 0x108c20083eb008e 0x191432181591102 0x15ec44785770a3e 0x16632386490772) (w 0x56604384230801 0x1c7c2fc866f0e91 0x1fa429782e51103 0x1b4a44dc84910a2))))) (q (q (q (q (w 0x22761a886d38ce6 0x60c17282610e46 0x1dfc3c1875b0a5e 0x1d1c345489f8f22) (w 0x227c43f82230e3a 0x19c4368487f9136 0x1e6244fc68f06a2 0x5643c8887f0a92)) (q (w 0x814101800d01e2 0x37c3ca888f00b2 0x170c2e28491098e 0xee42bd85770a3e) (w 0xe041bc838306d6 0x191432185d306da 0x18cc31886490c8e 0x125c2f285e30c6a))) (q (q (w 0x5663a3874480b3 0xd442fc887f8d9a 0x1d6c0c182e504c2 0x1e642a4877f0f06) (w 0x1d143a387309143 0x9842fc88a38b46 0x1fa43b7888705ca 0x101c21488a110a2)) (q (w 0x3d42a284030f22 0x1e5401380f90042 0xf0c1dc800d06d6 0x124c22a85c30aee) (w 0x174c24b8059091e 0x18c432386450c86 0xe8c25940598bc6 0xff42e1848f1143)))) (q (q (q (w 0x18c432386430aee 0x148c29f48a58bc6 0x8422a800c914f 0xea4201848f0926) (w 0x191c3c748a9874a 0x22b63ac86a89157 0x15242fb82370e86 0x1f4c3cc87910f02)) (q (w 0x22c64448742915f 0x24c04088af0f29 0x22be2e9887900be 0x1d14459c7470e1d) (w 0x22de2fd850f116b 0x1fbc3e482e50306 0x60c28748b990d2 0x152413085a29177))) (q (q (w 0x1cc445d87c50ebe 0x15242fb48bd8e1e 0x20f408b8800917f 0x57c0828315117e) (w 0x22ec38686750d0e 0x19b43a2877f0306 0x10a445c8799117a 0x3e407a83af080e)) (q (w 0x22bc24980df0036 0x174c22a85c7001a 0x18d432486450c86 0x14fc1df88ab00b2) (w 0x178c1dc836b1152 0x15e40f888a50786 0x8400641178c62 0x21e4454c0cf075f)))))) (q (q (q (q (q (w 0x45c24784950ba2 0x45e45283c30bc6 0x58c457c8890e19 0x21c12a87b49183) (w 0x1cc445e88bb0b46 0x22fc3a2866d0e1e 0x187c40447b58a92 0x22fc462c8451187)) (q (w 0x1fbc17285fa918f 0x19d43a188c710d2 0x1dfc0c181630d0e 0x3bc07888c78f22) (w 0x37c02f8021001a 0x123c24a831310f2 0x148c2e185c50aea 0x22ac1e183bf022e))) (q (q (w 0x191432185d3114a 0x45e02c85e30c6a 0x1d1443cc8bf0f21 0x22e43cc88bd0cda) (w 0x17c20084070846 0x124406f888f118e 0x17ea452c4c70966 0x1c3245ec66d0e8a)) (q (w 0x22bc45d48c78eb2 0x1d0a111c7cd0446 0x152445f852f1106 0x1f2420d875e9193) (w 0x190c2e988a49197 0x18d432486470c8a 0x18c42bd83830702 0xde41b583b90c66)))) (q (q (q (w 0x17ec43f8350914b 0x1f1417282550306 0x215c42d87eb0fb2 0x2336337871e8fb3) (w 0x17ec0d787490a6a 0x1d2646482e50fb6 0x21a43ee82551121 0x23243a487ee919f)) (q (w 0x4b43ec88cf0e93 0xc541018207001a 0x191432185d3114a 0xe0c1c0836d0c6a) (w 0x15dc28f857b03e2 0x18c41bc836b0772 0xb740ef82d68fb3 0x81c0d4800d01e2))) (q (q (w 0x7ec0e748a583fe 0xb7416b81df0352 0x1e54464879091a3 0x11c20084070446) (w 0x37c44780f1001a 0x174c3ec88a511a2 0x192432386450c86 0xe0c1c0836d0c6a)) (q (w 0x18c42bb851f0af6 0xdac1dc8633098e 0x2324424422386f2 0x1714111884d10a2) (w 0xee42bb851f0b86 0xdb41c0837906d6 0x190c2e98059022e 0x178c31886470c8a))))) (q (q (q (q (w 0xa6400640598bca 0x100c0fd8023039a 0x14fc0f183a50352 0x1aa208bc37b0a8a) (w 0x1643c54223912a 0x101402383ae80b3 0xefc26343af8aea 0x220644085308fb3)) (q (w 0x1592447c3a50ac9 0x22961d2889583c6 0x100a02cc0590f25 0xf6c43b48d38042) (w 0x1cba46bc40311ab 0x10a41b548d98eb2 0xb7246ec42311b7 0x237e14c85d10a7a))) (q (q (w 0xe32470c3650ac9 0x148c471c40510f6 0xf0c2bd8577008e 0xb9445b48e5800e) (w 0x1dc43f588e78316 0x1fbc473877491d3 0x239e24e88e91192 0x226e42688871135)) (q (w 0xb7444d88e70f31 0x147c2e284070846 0xdac1dc85770802 0xdf40158029004a) (w 0x190c2e9836d070a 0x342f186470c8a 0x108e318847b11ca 0x10140f880931121)))) (q (q (q (w 0xe9c01648918af6 0x19cc34843a787ee 0x15d418988c28d23 0x190c2e187d9108a) (w 0x15e244dc6350c66 0x24c467889b03e2 0xee41b583a70806 0x9842f186311122)) (q (w 0x190c16e864510d2 0x100c1dc88da874f 0x1cb2448c081080a 0x160c34b889b8e82) (w 0x226c36d48c38342 0x86c44dc3630b06 0x14342d0849909a6 0x1c34397834f0a1e))) (q (q (w 0x1c5433f48cf8d92 0x1684053867f8e6e 0x67c10d8219005e 0xd441a782a9065e) (w 0x874053421984c2 0x16842a58583005e 0x19bc33e873310e6 0x1b0c39682190d9e)) (q (w 0x1b6c32f86630cee 0x134c26b83630db2 0x187c287850d0932 0x8660c582610836) (w 0x160c029802f014d 0x19dc361872d065e 0x1a5434b865f0cc6 0x152c154821b0342))))))) (q (q (q (q (q (q (w 0x168c2d08351069e 0x19c433e87330da2 0x86438887130cde 0x62c130841b0c3e) (w 0x866101824a814f 0x1fcc10ec1af0469 0x7c410182970fba 0x147c35485790ba2)) (q (w 0x3c46780a70cea 0x98420d861f1012 0x7c418b40a78316 0x1aa40b08237020a) (w 0x1f7446786750d0e 0x17c04880930f9a 0xe3c30f8809014e 0xee422c884506d6))) (q (q (w 0x11ec472800d077e 0x29e20d82610316 0xdc411b88ad119d 0x1f641d387dd108a) (w 0x171402f80930046 0x7c41d7851f0b86 0x29c2bd8577080a 0x1de40c582610836)) (q (w 0x188c434885b10a2 0x18cc32386450c86 0x3421188910c6a 0x18c402c847b11ca) (w 0x22fa053c5e30f26 0x1524130841b1146 0xe9e14b82d686e3 0x19142e983710f29)))) (q (q (q (w 0x15da1d7c791093a 0xefc2a5c4c70b86 0x1cba2c1c6330c62 0xebc3c7465f915a) (w 0x41418b43af8c8e 0x1d7c0f8818302c2 0x100c02f8091046e 0x1f4c3b085a3080e)) (q (w 0x15e42e283128cc7 0x187c3b286630406 0x1dbc31a86310c92 0x1db432287750c8e) (w 0x1a1c35487310b06 0x1d0c3a286750cda 0x1dc424e85490bee 0x29c1d7876f0eea))) (q (q (w 0x224432386450ba6 0x11ec472800d0846 0x178c3c9863100b2 0x78c08b8564814f) (w 0x14fc2a285790ba2 0x108c22c80a70a46 0x17942f186450c86 0x11ec3c988e50b06)) (q (w 0xd42053c63100b2 0x135c3d743af84aa 0xbec16b44239082 0x3440d481fb039a) (w 0x14fc2a285d103c6 0xee41b5837b022e 0x192432185230aee 0x11ec47285e50bc6))))) (q (q (q (q (w 0x1e4408bc0090c62 0x33418a87848cc7 0x1e0c004829911a2 0x160c3c686350c3e) (w 0x19de08b82e50bca 0x19f635687350d19 0x19de32186770f31 0x22e234bc6430f31)) (q (w 0x10141fe84070f6a 0x1d22361c6450c86 0x147c2ba86c306da 0x33409685d111a2) (w 0xa6c101831501aa 0x179431a86450ba6 0x187c3c646c38012 0x21c1b684028e5b))) (q (q (w 0x95425b87d108fe 0x22ec1a8850b080e 0x1ff43b287b90306 0xdb423f47318e5a) (w 0x142c20384b70806 0x3340b844b78a1e 0x12dc0bb874982e6 0x12de3fe8765010a)) (q (w 0x6341a683230f4d 0x1db4042874902ee 0xdc439884b70c3e 0x1b3438786c30f2a) (w 0x1d1433a866d0dfa 0x1a5c24e85fb0e86 0x160c32285d30cee 0x191c3c78663022e)))) (q (q (q (w 0x2142148402822f 0xdc41b68765096f 0x2024402849d1192 0x191432187ff1002) (w 0x12dc3b646638c8e 0x23241b8836d0c3e 0x74225bc49d0f22 0x19de123824b03ba)) (q (w 0x12dc361c61f1089 0x187c42044b78ba6 0x20ea25bc4b70e63 0x198c25b87498c3e) (w 0x191c32286430ba6 0xc4c31885790a3e 0x37c16b44b78c6a 0x1d8630f883c8cc7))) (q (q (w 0x1f541848255046d 0x100c02f808702c2 0x1db43e084290306 0xdc4464836d0c3e) (w 0x19d434386a90ec2 0x1b0c24e88790e86 0x191432187490f2a 0x12f40b046a98c8e)) (q (w 0x1a1c387805f0a16 0x19d433684290806 0x1d0c3a2876506da 0x60c2fb83711192) (w 0x20143dc8549093a 0x1ffc40088090ffa 0xc4c1b584b70d52 0x147c29185c50772)))))) (q (q (q (q (q (w 0x29c08b85790af6 0x191c32286430ba6 0x18c402c85e30c6a 0x19243c387930b06) (w 0x186c30e87fc80b3 0x45e09784c8814f 0x132a1b8c8d70809 0x12de1e08405008a)) (q (w 0x7042a181ed05a9 0x19d62a4887c8b07 0x1a1e0c1817f0edd 0x5dc287849d0f15) (w 0x143c2fa85a28d53 0x1b24386872f06a2 0x1b0e0e485428beb 0x100a3a2c29b0019))) (q (q (w 0x6540b947b5885a 0x1ace3a786b28fa3 0xb123eac0f702e9 0xaf42f747dd85ca) (w 0xe741d1849290e7 0x21f646c871a90f3 0x224612380490af5 0xa72451c67d02c1)) (q (w 0xd6c0b948b98562 0x199434c81a0919f 0x204c275881e91a3 0x16142bd48d79022) (w 0xd0e1a1815691b7 0x150246ac46d11a9 0x17742e748e5838e 0x23a62c2857691cf)))) (q (q (q (w 0xd3c475c88b02c5 0x23be100800c91db 0x5c2478c3410629 0x1c5438948f3812a) (w 0x1bc247bc6d111eb 0x1c5437946f18e6a 0x1aea39ac6af0de7 0x22bc28646bb8cda)) (q (w 0x494094800c91f3 0x48c093800c91f7 0x1c1e3ac870691fb 0x23fe3fe86111015) (w 0x23ee47e88fb0ff9 0x1a741b1866b0dbd 0x240e212836a9203 0x240a482c38107f9))) (q (q (w 0x13e41b5490389d2 0xedc26544f989f6 0x114424744fb89e6 0x242622b800c920f) (w 0x8e4356c66f0d59 0x107c1b5490b8d9e 0x243e099800c921b 0x17ea488c7590d71)) (q (w 0x2444364491390fe 0x245e33886be922b 0x1bfa48cc68f0592 0x2476345891b8e8e) (w 0x1d6437e491f890a 0x1a2a490c7430dfb 0x19cc39c49238d76 0x245c16549258b46))))) (q (q (q (q (w 0x19cc35849178d1e 0xb72493c2390ce7 0x13cc1b54929838e 0x1f9424e87f29257) (w 0x1bf438647e58fd2 0x1d563ab8754925b 0x2142338c6710d1d 0x1a3e3f4881305ca)) (q (w 0xcc4497c2690351 0x4c404581709263 0x24d613181a89267 0x1a6414586650d69) (w 0x1a6636b83628ccb 0x19ae0d0866b0d39 0xaae1b182ab0dbe 0x5c234ec3c10995))) (q (q (w 0x4e418b46b58112 0x24d61348934926f 0xc4a34ac6950341 0x1c3249cc3150096) (w 0xd3a49dc239115a 0x4d40ba493d91ee 0x25062298490927f 0x250e098812d0019)) (q (w 0x5d24a2c2030489 0x252609889478112 0x5d24a5c2030af5 0x34c006494d812a) (w 0x254614b8796929f 0x17324a9c3c10019 0xa5400649558bba 0x2566291857892af)))) (q (q (q (w 0x5ba4adc90b069d 0x4bc006495d825e 0x1d663ac86ec92bf 0x258e1f989618e1a) (w 0x14ca4b2c5230ba1 0x1bc434649678e3a 0x19b6336896692d3 0x259e0de85570a85)) (q (w 0x100c1fe8049012d 0x200c30f883e92d7 0xf04263496d814e 0x25c60e3854292df) (w 0x1ee24b9c1c70495 0x183430987cb052e 0xc8c3d949758f9e 0xc8c3d54325864a))) (q (q (w 0x152429949779002 0x25ee44f816292f3 0x25f611c867d02c5 0x20043e2810b0f55) (w 0xcc4146831292ff 0x260e33787329303 0x2616026857b0a51 0x1ea442984d91075)) (q (w 0x884116857a89b3 0x26261f28596930f 0x262e1b383690879 0xbd24c6c3850805) (w 0xa7a17ac2f9034a 0xbe6189831701a6 0x2ba4c7c3db0795 0xf22021c043008e)))))))) (q (q (q (q (q (q (q (w 0x264626484cd07ba 0x324c9c2950629 0x6bc41e49958122 0xe0c20249978fce) (w 0x266e077800c9333 0xae418a499d81ea 0x87c0d4499f8562 0x7e40f281a89343)) (q (w 0x82a4d1c2490496 0x269618a831b0442 0x1a4c4d3c74f0cb1 0x1db24d4c1a1000a) (w 0x26ae09a894300fa 0xd3a4d6c0950f01 0x88c1a749af8d92 0x196400249b1846e))) (q (q (w 0x3b400646598cb6 0xa4201465b81e6 0x92410f820c9367 0x11bc282420d8496) (w 0x26de18e834c936b 0x13224dcc2e50f31 0xacc14f49bb826a 0x26fe213836a937b)) (q (w 0x14d24e0c0cd0019 0x2440b949c3835e 0x1af633786bc938b 0x271e025804d0af9) (w 0x15f24e4c3bf0809 0x17f24e5c0470092 0x16142bc49cd8a92 0x1bb646c86ec939f)))) (q (q (q (w 0x19be399866f0d9d 0x73a399c2e50f75 0x23c00648d983ba 0x24ae277892a93a3) (w 0x114c26649d3898e 0x275e00689d5826e 0xb1a4ecc0d102dd 0x6a24edc34d122a)) (q (w 0x277e19d89dd867e 0x91a4f0c1370991 0x91a4f1c221044e 0x1af438f49e583ba) (w 0x1c7e22684c68d7b 0x100a4f3c47108b5 0x197c11b49e9884e 0x27ae09a831a8cbf))) (q (q (w 0x1b5c37cc74f0df1 0x27be2e985fa93db 0x240a374c74f0dd1 0x26dc18a490389ce) (w 0x1f6c1298774936f 0x27c611882550fb7 0x1cba3edc7d30fb5 0x17bc2e649f38dfa)) (q (w 0x27de1cf838a93eb 0x324fcc4950922 0xaf417d49fb81aa 0x27fe22884cc93fb) (w 0x12422c0c5810b41 0x1d1c38e45118a22 0x1d1e15082d68e3b 0xdaa500c3810809))))) (q (q (q (q (w 0xac24a4a0389d2 0x11cc1b54a05804e 0xf8c43c8491140f 0x282e1bc83fc9413) (w 0x9fa288c5110991 0x23542494a0d834e 0x1294254836a91ab 0x28461c18494941f)) (q (w 0x280a509c1a305f5 0x68c13d4a1589ce 0x14540b8427b84fa 0x1456488872e84fb) (w 0x9f613e804d0801 0x285e29986bd0591 0x243250cc2050495 0x197c2d04425884a))) (q (q (w 0x243604a84048cbf 0x73a358c9250d61 0x286e16b892583be 0x269c36b4a1d85ba) (w 0x17ba36bc363000a 0x287e31e89a78582 0x1732510c07702e1 0xa5c16e4a238a3e)) (q (w 0x10d621a836a944b 0xc5a513c2970635 0x24040d04a298666 0x28ae0d787909203) (w 0x28b603b819502e1 0x28be31e82c10689 0xe22518c0d10201 0x24f42854a33873e)))) (q (q (q (w 0x28de20d850e946b 0x6a251cc7150e6d 0x11442484a3b83be 0x28fe23c85ca947b) (w 0x32520c44d0992 0x29160228a438046 0x1242523c3bf07f9 0x682524c495073e)) (q (w 0xa9c2dc86658cca 0xf8c1f480b29497 0x293648e848287d3 0x3e40064a4f82be) (w 0x91c3ed4a5181e2 0x22bc2854a53849a 0xf742644a5582be 0xa5c2e84a57899a))) (q (q (w 0xe941ce854294b3 0x131c02683c894b7 0x248c0b14a5d8992 0xcb41a64a5f858e) (w 0xadc2e385ea94c3 0x244e489834c8bd7 0xc6a531c1350629 0x299609a84cd0aea)) (q (w 0x10441f889610a11 0x29a6496850e94cf 0xb041894a6b890a 0x22bc2874a6d856e) (w 0x1df2538c16114df 0x1252539c75b02f2 0x1642e74a758702 0x27964f2824a94ef)))))) (q (q (q (q (q (w 0x29e632a86470689 0x29ee201802312d5 0x29f602680450801 0x1c4a53fc58b0aed) (w 0xa5c2e647139472 0x2a0609081709473 0x2a0e287896107dd 0xb1a542c31d062d)) (q (w 0x22cc2854a879246 0x29bc0af46ff8dfe 0x29be208859c9167 0x3ac48fc91f02bd) (w 0x2a2e1038a269513 0x2a360e085570a81 0x822547c40d0a1d 0xb7c4894a91844a))) (q (q (w 0x1b7e36f83629527 0x15f235cc8c70d71 0x1c0a54ac597044a 0x81c3a247038e2a) (w 0xa7400582088e2b 0x1c5c3698a60952f 0x2a6e0bb81709533 0x1242360c6d50d81)) (q (w 0xff254ec48f0052 0x101254fc401004a 0x2a8650883830042 0x2a8e2ce87130a11) (w 0x1672552c42b153d 0x2a9e20888750dda 0x123a554c1a70b2d 0xe32555ca9d0716)))) (q (q (q (w 0x1682556c3fd153e 0x9c0e74aaf8822 0x11fa558c2d505ae 0xdcc2ce8ab393e6) (w 0xab42ed4ab58822 0x2ade075815e855b 0x1cf255cc2f30351 0xd8c2ed86dd0e16)) (q (w 0x2af62a4852e9577 0x120a55fc1e505b5 0xb52560c70f1236 0x34416b4ac385de) (w 0x2b1e0e08540958b 0x2b262f0828f0b99 0xe2236dc6db06c5 0x14fc565c5410056))) (q (q (w 0x2b3e1c28544959b 0x225629f88950a89 0x2ab2568c0230805 0xdac2128ad38772) (w 0xeec27484c695ab 0x15860f1856095af 0x142256cc03b0769 0xd8a56dc485125a)) (q (w 0xadc2f746dd8dba 0x226a56ec5cb0ba2 0x22d42fb4217842e 0xfc44b0850c95bf) (w 0xd8a571c06515c3 0x4e426649ed93da 0x2b9e07582c695cb 0xf1a54cca990a15))))) (q (q (q (q (w 0x2ba62bc8577009e 0x2bae2fe887f0699 0x1f6238dc8c70e35 0xcd418a48c789ce) (w 0x21d2577c11f15db 0x33c0064af186e6 0x2bd61c0848e95e7 0xfca57bc06502c1)) (q (w 0xd1c3ed4af986da 0x287e23c8a1e8fb7 0x294a50cc0891431 0x22c13e4a53868e) (w 0x199e333800484fb 0x12334c6690009 0x1984002465d8cba 0x198634981a0800b))) (q (q (w 0xd8a0d0c69b0341 0x1d4c31043638db2 0x1a163ab86848c43 0x1b82340c6d50d01) (w 0x1d3c34f46938e9e 0x1a7e3a786a48d37 0x1a5232ec7510cb9 0x1d441b146958ea2)) (q (w 0x19e63a0867886c7 0x1b6a002c7410009 0x1c2c37246a58e82 0x199e38586668dab) (w 0x19a236cc70b0db9 0x11c42f546698d8e 0x1b1e02589848bd7 0x3236dc5e10351)))) (q (q (q (w 0xb3445c46dd8056 0x1b8601182dc859b 0xd32372c2270351 0x84080470b8646) (w 0x1d3e025820a8e83 0x1d4600480d11439 0x1d4e00580d51349 0x1d5e1a7866f0b41)) (q (w 0x2ab235bc6670d6d 0x11bc51f4985876e 0x173423885d0947f 0x2bf64b4816095f7) (w 0x100c1fe80490795 0x2c0608f831495ff 0x32581c1310019 0x260c2d04b058396))) (q (q (w 0x2c2606b8458960f 0x1592585c5ef0b9d 0x11c1054b0d83da 0xd4443f85fc961f) (w 0x2bf657e83f090ff 0x288a588c065082a 0x3b416b4a238502 0xe1c0064b138532)) (q (w 0x2c5e1c38494962b 0x6a258cc6d30699 0x15fc2bb427584ea 0x2c7611285969637) (w 0x124a58fca950aed 0x1c9c2a84b2181be 0xefc2654b238d2a 0x2c9e03e8172964b))))))) (q (q (q (q (q (q (w 0x131453e8a9f0019 0x2cae08284c89653 0x131a596c1050995 0x2c7a597c43f0762) (w 0x41455b4b1f877e 0xd4433785a29663 0x1d4606b87509667 0x28d259ac0250929)) (q (w 0x24b423f4b378312 0x2cee00a83769673 0xdaa59ec1db0aa1 0x12ca59fc4ff0a02) (w 0x155429f4b4186d2 0xdfc29f4b4386fe 0x2d0e2918b42968b 0x2cee1f88b3b07dd))) (q (q (w 0x15da5a3c52315b9 0xab42fe4b498a46 0x178c22485ca855b 0xab615685f69697) (w 0x17325a6c37f0a85 0x443344b4f8bca 0x461f983ef0076 0x11fc24280c10889)) (q (w 0x111400886fa96a3 0x30623f84850182 0x17ea5a9c3df0791 0x3259ec5f7167a) (w 0x4940064b5581a2 0x1a9438484e496af 0x161c1dd857689cb 0xfcc56c83ee8d4b)))) (q (q (q (w 0x2b6607c8b168e13 0x11d458bc39f0965 0x2d6607885cf092a 0x16742d183d7042d) (w 0x19ac39542178a92 0x2d6e09489fe8e57 0x4e45aec3c50995 0x2d8615b81a896bf)) (q (w 0x2d8e2a283a10a81 0x2d9618d833f0415 0xc525b3c337062d 0x2b042854b698c7a) (w 0x2dae09583149583 0x2ba259bc323166d 0x2db62918b4907ba 0xc5a5b7c3870925))) (q (q (w 0x2dc618d89bd937a 0x57a5a0c3651681 0x49c18b4b7391f2 0x116a5bbc20716eb) (w 0x2b5c5bcc4cb01aa 0x2dee1b484e90776 0x11fa5bec0d305ad 0x35c3a94b7f86e6)) (q (w 0x15dc0ff85968ea7 0xae451d4b818afa 0x2e1614b82d49707 0xdaa5c3c0f50019) (w 0x2c725c4c4f509e2 0x2c762bb857d07ce 0x1a625c5c0f516dd 0x7325c6c7090dd2))))) (q (q (q (q (w 0x2e3e2a0853f0056 0xb7416d82b10541 0x124c02f8af89723 0x161c2bb4af982ea) (w 0x12b4253836a9727 0x163c0258208895b 0x2d122c7c5770afa 0x3e45b74b458ab2)) (q (w 0x14fc1cf8acc972b 0x2cae5958ab6959b 0x21de23983e310ed 0x13225bccb79098d) (w 0xeec53f4b97824a 0x2e6609b800c94ff 0x2c6a5cdc6690dd5 0x264c0064b1b8762))) (q (q (w 0x2e7614a82dc9327 0x325cfc2c10bd9 0xa340d44ba1808a 0x17425d2c1c11747) (w 0xc7458c4ba788ae 0xf9c1ef84c69633 0x2eae1f1836a9753 0xc5a5d6c2970629)) (q (w 0x2c242e64baf930e 0xa5c5584b098b96 0x2140c681709763 0x2ece23687d8810b) (w 0x124a5dac3b906d5 0x32469c38311a6 0x1f625dbc08100f6 0xc52238c47908e2)))) (q (q (q (w 0x1c4c2d04bb98582 0x11fc00c83749777 0x11c2004bbd8906 0x2f061e1857d177f) (w 0x19025d9c4731765 0xee45c94bc38bd6 0x132c06a8b289727 0x142a594c3bf0fb2)) (q (w 0xd9c28148b5916a 0x96c12f866a978b 0x2f260758162978f 0x4dc5e5c1390019) (w 0x2f3e1ee8a06979b 0x12425e8c3c30801 0x172a5e9c45501e2 0x2f5622485df8bbe))) (q (q (w 0x2f5e22b81370999 0x26fa5ecc3b907f9 0x115424844218842 0x2b4e1b28ad2937f) (w 0x2f6e202804d02e1 0xc6a5eec5d30b9d 0x1b6439e4bdf8536 0x2f8e389850e97c3)) (q (w 0x12742874be58b3a 0x2e5e22b8b9697cf 0x2fa60e583850a85 0x2bd25f5c46d08b9) (w 0x2fb61c0849301a2 0x2fbe06a80cd14e9 0x2fc629f83a91129 0xdaa56fcadf0a1d)))))) (q (q (q (q (q (w 0x1c4c2d14bf387ca 0x2fde20d8a3717eb 0x120a5fcc37d0805 0x15242d144438886) (w 0x2ff63a2831497f7 0x123a5ffc0ed02dd 0x6a2600c45106f2 0x7a42b24c038662)) (q (w 0x148c44a4c058752 0x18c455485ee980f 0x2aa60138b548c63 0x80c12481c90a49) (w 0x302e07a81749813 0x7da606c3830925 0x1482607c6610d3e 0x1fb22b4c5b50ad2))) (q (q (w 0x16a41234c118c36 0x11a41554c138af6 0x50c0eb821507aa 0x115c2664143828a) (w 0x138c54c4145877e 0x190c32387e483af 0xaae101831a842b 0xdc21eac5230af9)) (q (w 0x28441c1849308da 0x2a66103831a88d3 0x100260ac6130fbd 0x88c11b4c17811a) (w 0x240625089009833 0x306e19e83390351 0x307608781130cd1 0xca617383290699)))) (q (q (q (w 0x307e12782510cc1 0x682610c5750495 0xc6a611c24f04a2 0x309e18b8c258566) (w 0x172a614c12b062d 0xc5a615c47508da 0x1fc1244c2d8682 0x30c60de8542985f)) (q (w 0x30aa619c203062d 0x2342024c358a46 0x30e649688ba986f 0x280a61dc02b0495) (w 0x3542634a0388e6 0x6f42a04c3d8996 0x47c0c88170987f 0x310e04a84029883))) (q (q (w 0xf1a622c2910625 0x15f4623c57907be 0x25864b083f09893 0x12be25783670961) (w 0xc52258cbe10559 0x152443f4be18536 0x148c54a487f84aa 0xea41b54a959692)) (q (w 0x2b362918c35159a 0x178614885e10b99 0x300a625c1bd0489 0x34c1894c038666) (w 0x8ac02d4c4d862e 0x167202dc15302aa 0x1bcc20583ef079e 0xf3e441872f0e42))))) (q (q (q (q (w 0x1e72627c0cd1741 0x2042014c51830e 0x24ac2644c538706 0x21f643e853098ab) (w 0x315e2478aa90925 0x1322358c6b10471 0x5d262cc36b08e6 0xd1262dc0ef025e)) (q (w 0x317e1138c5d8566 0x2eaa630cbeb0925 0x2eae26684cb08de 0x17442e582b70539) (w 0x263e4c7840298c7 0x8940d44c65921a 0x31a6025820c98cf 0x243446ac8d50805))) (q (q (w 0x2572486c3831422 0x11442e8495d81de 0x172c15b85d098d7 0x83c4d44c6d88a2) (w 0x31b414e85d098df 0x8045b84c7188a2 0x316652b8c5898e7 0x243263ac1c705b5)) (q (w 0x2f6a486c09501ea 0x78c0e64bdb8116 0xd3a63bc53f0a8a 0x124a63cc323030a) (w 0x31ee1c18a1108da 0x94c426842f0edd 0xf9c2cb4c7d84aa 0x15f4548857698ff)))) (q (q (q (w 0x3206077816e9523 0x1512641c3a90a85 0xe745d54c858702 0x5c21cec4050802) (w 0xdfc1b54c878266 0x322e1c08c769913 0x1d1a646c3bf0af9 0x2e440e781a503be)) (q (w 0x6c40d689a88e8f 0x323e12b87649353 0x29d2648c57f0af5 0x23561c08a0111aa) (w 0x150a111c2230469 0xe842494c938702 0x24441624c958752 0x18f45cf4c978d92))) (q (q (w 0x8941178050973f 0x124401289f6845f 0xd343c349f7892a 0x326e11685969933) (w 0x327601180250a89 0x1254248837f18b1 0x327e1bf849298b3 0x157a650c2551361)) (q (w 0x13ec1b5455f992a 0x112c23984909947 0x48427b84ca8897 0x329e0148544994b) (w 0x32a6003800b0201 0x132a5b2cb650629 0x32ae572845b08de 0x196c0ba4cad8782))))))))) (q (q (q (q (q (q (q (q (w 0x32c62e988be995f 0xb6c16a80f315e5 0x32d6237845a9967 0x173a65bc1af1091) (w 0xdf44f44cb981a2 0xdac2268c5493d3 0x32f6048898c9977 0x244a65fc39f0719)) (q (w 0xf7c2be4cc18ba6 0x1d43af43df8af2 0x18c3b44cc380ce 0x20ea661ccc30f7a) (w 0x331e4298cc58c22 0x168a664c37307e5 0x10445f24ccb882a 0x21ac308884097cb))) (q (q (w 0x333e3088810999b 0x143a65bccb70fd1 0x120a4b0c41112c2 0x184442e4cd181d6) (w 0x6043b3483d907a 0x132a669c8130f76 0x5ba66ac3bb09d2 0x42c3d24cd7823e)) (q (w 0x142a66cc7f90f7a 0x16242bc4cdb89c6 0x337e308878c99bb 0x1e6a670c41b0eb5) (w 0x3ac52f4cdf99be 0x1f3c30887c099c7 0x339e20883f099cb 0xc5a674c2551019)))) (q (q (q (w 0x33ae1ef85791936 0x2bc4336c66d0ddd 0x1d43dd4ced86e6 0x16f42974cef901a) (w 0xdcc37e888308fe 0x91c522824499e3 0x33ce18b8c4d148b 0x6a267ac1a903f2)) (q (w 0x2bec4394cf783f2 0x2244e84cf98b9a 0x22d645a85fa99f7 0x5cc4e28095039d) (w 0x33fe06b84cc99fb 0x1512680cb630711 0xdcc4074d038a46 0x148c2a04d05902a))) (q (q (w 0x342615c83129a0f 0x342e0f281df0489 0x92a686c8830a61 0xcfc17c4c6998d2) (w 0x344623784589a1f 0x15e2689c0d305b9 0x345e0fd8d158b1a 0x34660fc89e3062d)) (q (w 0x90a684c2b11a11 0x20aa68dc1e503be 0x1eca68ec4130836 0x1ffa68fc4d509ae) (w 0x2b644fb4d219286 0x349617581a89a47 0x3202693cc950ac5 0x11544fc4d298236))))) (q (q (q (q (w 0x32060968c809a57 0x34b6502802b18c1 0x5d2697c33d0351 0xb72698c0f5011e) (w 0x31846914d33838a 0x4d40068091004a 0x4d418b4c618262 0x34961778d249a47)) (q (w 0x347c3d384e3108d 0x5c402383169a3f 0x30ac56e4d358262 0x5c445483149a6f) (w 0x26860f289a09153 0x110a69cc3730fc5 0x34d445444438dfe 0x22a602489fe8dff))) (q (q (w 0x28ea69ac33b0625 0x80c6244a3b933e 0x34ee101857c9893 0x264269ecd0b0351) (w 0x13624ecc00b13b2 0x3542e744d99a3e 0x130c6884d3f97c2 0x124454e80fa9a83)) (q (w 0x35160e482489a87 0x90a6a3c1bb185d 0x352613581bb00fe 0x922218c4310869) (w 0x6a221ac021004e 0x35361368d4b84ce 0x132a6a7c1fb19b9 0x15da6a8c3c50252)))) (q (q (q (w 0x10ea6a9c579009e 0x143221cc43906ca 0x15242cf443b8822 0x355e1a08c289aab) (w 0xdaa6acc04d0275 0x4ac2644437886e 0x7b41d485649ab7 0xe7c45346098c12)) (q (w 0x156c2a04d5d8752 0x35862b28b8e9abf 0x11626b1c1a303f6 0x326b2c3890012) (w 0x1cd411c4d67878a 0x35ae30282da9ad3 0xdaa6b6c369078d 0x10026b7c5870aaa))) (q (q (w 0x184c3e74d71877e 0x12743c74d738f72 0x344c5ff4d758f32 0x35d43c54d1381da) (w 0x35e61d988649aef 0x2aaa6bdc0f10019 0x9126bec48f0742 0x6e40d44d7f808e)) (q (w 0x224610288909b03 0x9226bfcd7f0491 0x1f526c1c1e903c6 0x16bc1234d859286) (w 0x21ea2d7ca7d0096 0xb5a6c3c3650796 0x2bca6c4c0ed052a 0x362e18a83170402)))))) (q (q (q (q (q (w 0x363626784c909b1 0x1a1c3af818b0f85 0x1fbc20887e28d0f 0x55e1f081569b1f) (w 0x143a1f0c0750fc5 0x12a45014d918822 0x2e7e23c8b9e9407 0x9f2343c68719a5)) (q (w 0x3e4699427d8a26 0x276609789d88a27 0x27a4c2c3651309 0x40a04ec09d000e) (w 0x34fa04fc0ff0012 0x2c63940ff8536 0x319604a8c648207 0xfca639c2250b25))) (q (q (w 0x334e1b9841300ce 0x34ce429817d0f65 0x2cd24facafb13e9 0x2409d4b358042) (w 0x133c2644d3f800e 0x229c2918aca9b27 0x36561df839c9597 0x365e41884130ef5)) (q (w 0x36663ae84130f49 0x2172299c3730a65 0xb5a6cdc83106e6 0x143c3e14d9d8566) (w 0x2ae61768ab89b3f 0xb7208dc11b17fd 0x29126d0c0ed0532 0x2d8c2b24da38096)))) (q (q (q (w 0x2df45ff4da58a82 0x17242934b7d81da 0x36a62038b289b4f 0x15e42bb804f0411) (w 0x1cae39585529b57 0x32ce65981c50019 0x36b63b784151049 0x323e8c0830fa1)) (q (w 0xf7c2cb4daf811a 0x15244314db18af2 0x34042a24db390aa 0x1c1e188e29a03) (w 0x14a42e484cc9b6b 0x36e6066813c9b6f 0x326ddc1fb0489 0x11404c4dbd9afe))) (q (q (w 0x3706091800c9b7f 0x26043a7c74f0629 0x33e24c0c331034e 0x7042924dc3852e) (w 0x7745c24dc593ea 0x19fc0524dc79762 0x1b1646886c48cff 0x17e2468cc9d0019)) (q (w 0x33fc18a4dc98a92 0x80c6794cff826e 0x373622885ca9b97 0x19a26e7c4511539) (w 0x132a083c109020e 0xf145724dd18256 0xc5c19e8ba29ba7 0x1fc1254dd58636))))) (q (q (q (q (w 0x376614b83129baf 0xb5a6edc02905b5 0x377614b8b85004e 0x9c0df8ba305ad) (w 0x37865e386de9bbf 0x281a627c021189d 0x281e2488495073e 0xb6a6bdc5131af5)) (q (w 0x278a6f1c0230042 0x92a6f2c31b008a 0x37941894de7838a 0x37a619f8d809bcb) (w 0x15e26f5c9cb0431 0x1d7a6f6cdb10452 0x3c416b4def84ae 0x37ce0e382d49be3))) (q (q (w 0xb6a6c9c43f1b25 0x34025d2c2d7174a 0x3e416d4df58382 0x37e61348c4a9bef) (w 0x1ef26fdc1371489 0xdcc0604dfd86e6 0x37fe1018df88183 0xc5269ecd091a79)) (q (w 0x2ee451c4e018676 0x12c02789fe9773 0x2fb65f6800c9c07 0x31323a9c7530b9d) (w 0x6bc3f14e0583f2 0x18544034e07904e 0x1e0a704c7930c3a 0x18743c94e0b81d6)))) (q (q (q (w 0x185c3cb4e0d8f0a 0x18544014e0f8f1a 0x186442c4e118c32 0x3856075878a9c27) (w 0x1d6a50bc1af142d 0x38543c14187830e 0x385e0d7897c9c2b 0x1cd611b873507e1)) (q (w 0x38663f981af10b5 0x114452b8a070991 0xe841d489069c37 0x341e08d7c9c3b) (w 0x241c2e78537019e 0x2f3c23c8a3f1b9e 0x386c4ff8e1d06d6 0x14de22884c914ae))) (q (q (w 0x2f3e21d80751181 0xdcc6bec07507e9 0x387e07582c89c3b 0x8e411a803918dd) (w 0x15ec31b84c68073 0x38862288e03078a 0x133431b804b0af5 0x132a711c3c5098e)) (q (w 0x11c022857b0c6e 0x369c18d4e25878a 0x2b9409c82070afa 0x17e42da85309b4f) (w 0x14c42e98a228b6b 0x1aec38e85f90fba 0xa445a74a2382b2 0x34560ff8d149c4f))))))) (q (q (q (q (q (q (w 0x115c18d857514b1 0x28e2714c13717ae 0x3762715cdc30c02 0x222c55b4e2d83fe) (w 0x1af635e85309c5f 0x114459a8a050431 0x38ce010816e9c63 0x9541a74e3582e2)) (q (w 0x15e42d48dec9c6f 0x5d41ad8de28b53 0x233a71cc0f31c6a 0x3cc16b82dd0046) (w 0x38ee6ef82da919f 0xb5a143c2870595 0x32e271ec2991972 0x1d44124cb995e6))) (q (q (w 0x390603a897c9c7f 0x390e129806312f5 0x27c64f887d31031 0x9e2722c1e504f1) (w 0x2d605a80b103ce 0x9e619981fd1bb1 0x1242723c2970b9d 0x69c5094e49819e)) (q (w 0x392e4f287809427 0x1b62726c1bb0491 0x1bfc0b744db89b6 0x393e14d8ba68dff) (w 0x3946132826b0351 0x29b2729c3c50af9 0x2e144fa8aa9040e 0x28e414b8a59074e)))) (q (q (q (w 0x128c54743a79b86 0x136e26f84da94db 0x137e1b581ab16c5 0x36f2547c1c9159d) (w 0x2b3e63a81c7086a 0x6da395c1db0e55 0x36f611a82370026 0xb5272ac557187d)) (q (w 0x2b3e5678c75019e 0x71c6d281e903da 0x360c6d24e5791ca 0x8046f24e598a82) (w 0x24e46e083149bcb 0x2c960958b249cb7 0x18b62fc862d0b3d 0x36f272ec05f1ae1))) (q (q (w 0x57a6dec6610d36 0x81c49b4e5f81be 0x398622b89e0926f 0x5c2731c0811319) (w 0xf5c44d4e658106 0x399e10282469137 0x13542864e699396 0x39b664e8d009cd7)) (q (w 0x2702737c6e706ed 0x369a738c3151272 0x7141244da7878a 0x39ca73ac0931ce7) (w 0x4745104e739bc6 0x39e61df8a9e9cef 0x100273dccdd0351 0x33ca73ec07b0782))))) (q (q (q (q (w 0x173a73fc35706ba 0x44c32c4e8188ae 0x2a961df8aa49d07 0x332a6afc1bd1abd) (w 0x2bec22c4e8584c2 0x1c3421d4e878ba2 0x107c4c24e899112 0x3a360d582429d17)) (q (w 0x1f72735c41b1cd5 0x105c6f04e8f8356 0x2224183815e9bc3 0x20de30c88369d23) (w 0x1422741c10f1d05 0x6c0574e938946 0x7ce0f982349d2b 0xb5a74bc67d046d))) (q (q (w 0x148c6804e9999f2 0x272c025839c9d37 0x7ec2bd4e9d8afa 0x87c114857a9d3f) (w 0x10ce21984369d43 0x2b1a21bc1c7159d 0xa3c5a74ac783da 0x176a751c523159f)) (q (w 0x119e2fc85fd08ce 0xace15982b905a9 0x20fa5d3c299174d 0x207a752c60f0c22) (w 0xb943cf4ccf999e 0x3aa630688429d4f 0x143a35bc6b70515 0x8045ba48c19182)))) (q (q (q (w 0x1274209882e96eb 0xd12755c50b0a1a 0x3ab618a831b0442 0x1600286830231) (w 0x4660b1867d0475 0x1e0233ec0930491 0x30c35b46838492 0x1ade0498d448187)) (q (w 0xb8c6a2c25d06a1 0x3ac5438ab69d5f 0xcbe362832e950f 0x23b2362c08d13c9) (w 0x18447544eb180c6 0x183c30688609d53 0x3ad619687a49d67 0x375a75bc3731385))) (q (q (w 0x10345354dd78406 0x92a1b7c36f0936 0x94c7584eb98126 0x142c24e87789d63) (w 0x36645f34eab9d56 0x365c5f34d998f62 0x3aac6cc84e310e2 0x1da420887749b2f)) (q (w 0x185c4374d1d9a3a 0x29526cccea9108e 0x183c4254a55821a 0x3aae2ad85429d53) (w 0x91a75dc60f0fe9 0x1eda75ec1f904ca 0x26e43c143e187c2 0x3b064dc87869d7f)))))) (q (q (q (q (q (w 0x11ec70ace150efd 0x3b160ff8cdc9d87 0x2182763c07502c5 0x15da430c6170c36) (w 0x34343864ec9976a 0x3b2e0e18b629a1b 0xba4173832b0341 0x3b3612a83af069e)) (q (w 0x3b3e3ba85850ee5 0x2952768c2a70185 0x18544164a5589ae 0x1d3c1894ed39052) (w 0x208c30d88288e9f 0x1de417287629dab 0x2c1e583868c9daf 0x2d4e027857316a5))) (q (q (w 0x15ea557c255155d 0x19c3b34ed9878a 0x1c4c5374edb901a 0x9546774edd8876) (w 0x10445fa843a9dbf 0x1ebc196886a97eb 0x10ec47b83ae9dc3 0x138426e86de9dc7)) (q (w 0x3b9e267850c9dcb 0x3322774c6691dc9 0x211a6b4c1af1ad2 0x19e433d4eeb8c26) (w 0x6ac16f82da8cf3 0x198233dc23906a2 0x18944894eed8656 0x1854421462b8c56)))) (q (q (q (w 0x4f241fc861107e 0x3b82430c0070012 0x3802777c34d075e 0x2012778c1a91746) (w 0x20b2779c86b0c26 0x187c7754ef58c32 0x3bde1c385429dd7 0x15ea77cc2a50185)) (q (w 0x2c1277dc9870b2e 0x10347494b05825a 0x1d6437e80c09d27 0x14ce0d785329dfb) (w 0x3bfe435860f10bd 0x3a94423861b10c9 0xb9424e85fc9d4b 0x217c30d88409e03))) (q (q (w 0x3c1614883149e07 0x20ba753cea70f61 0x3b22783c7e305ca 0xb2a764c36b0b16) (w 0x5f43d14f098502 0x3c3626b87a29e17 0x3c3e3de8cc90f89 0x20a2788c61510c9)) (q (w 0x2022789c7f90c3a 0x3c5640088051b92 0x3c5e404861d10c5 0x3c663e3861d0f71) (w 0x3c6e0be81810eb9 0x3c76431861b1089 0x1d640b08f0f0f7d 0x1efe38b870d0d22))))) (q (q (q (q (w 0x21c26f7cdef0f91 0x3c7e4048f0f8c26 0x202a401c6131005 0x1f3a790c61d0c1e) (w 0x18743f64d339a66 0x7d442f4f238fbe 0x183c3e74f25900a 0x31443af4f278f8e)) (q (w 0x1d43dc4c519e36 0x323c4024f1b8ff2 0x23fe77588fe991f 0x3bae3dc861f0f81) (w 0x3ca630c861310dd 0x3ca4405860d100d 0x1dec308876c9e53 0x7c42bf865e9e57))) (q (q (w 0x3cb60bc87a88cbf 0x3cbe3ff861310a5 0x3cc618a89390279 0x201e30b861f100d) (w 0x210a799c1830f0d 0x201e40387fd0c32 0x1e12421c1830efd 0x1d6a79ac78d0c3e)) (q (w 0x1e4a13ac18104ea 0x3ce63c68f378c36 0x1dfc79dc17d0ef9 0x3cfe1b988569e7b) (w 0x1d927a0cd1d0a1d 0x1df27a1c76d0c3e 0x152440a4187830e 0x3d1e30987849e8b)))) (q (q (q (w 0x138c3d84f498f36 0x1e1430c87969e97 0x3d3e03a87889e9b 0x21c27a8c6110f35) (w 0x183c3c94f4b9e96 0x1dfa7aac79b1ea7 0xcd47a44f5782c6 0x1e2420887949eb3)) (q (w 0x6043bf4f5b8a1a 0x19c3b64f5d8eb6 0x95c11c4f5f9046 0x3d7e420876d1ebe) (w 0x200a7b0c11f062d 0x187440248039e42 0x148c1d34f6390be 0x3d961998e2c874f))) (q (q (w 0x21ba7b3c0211449 0x2c72437ceb31e22 0x3ace26584cd0b92 0x2196790880310c9) (w 0x3c46400861d10a9 0xb6c24a802b13f1 0x57c4578f5a9e43 0x13342638105099e)) (q (w 0x3dae23888729ed3 0x1252238c4710bdd 0x2fc42494f6d8a7a 0x3dbe53a83810b92) (w 0x10144c5848d1615 0x2b0a585c3c317a2 0x3472561c1a51b8a 0x13645b980af1616)))))))) (q (q (q (q (q (q (q (w 0x41409c8041008a 0x6940f08357066a 0x2ac46e389391516 0x193c6f883a7001a) (w 0x377416b80df0f16 0x194c7b28d25170a 0x2582585c2970a0e 0x223c2014dc580ea)) (q (w 0x2e4401587469b8f 0x104446047478ea2 0xa344c048c180ea 0x3d961c084929723) (w 0x1e927b8c2070af9 0x108c208882314aa 0x1fe430f88229ee7 0x124458b84949047))) (q (q (w 0x3dd61c08370962f 0x320ccc19902a9 0x14946e14f77972a 0x33c43864f799c5a) (w 0x2112678c4110a1e 0x73a7bdc8710c22 0x106c2c04f7d8056 0x3e063248f489eff)) (q (w 0x1e5a7c1c25717ed 0x193c3cc4f858c1a 0x3e2613c81a89f0f 0x3e1414b8ddd1cb5) (w 0x3d4a72dcf81066a 0x3e1c2f88f81074e 0x3e2e3cd8f850f36 0x35d4298871b0a15)))) (q (q (q (w 0x2b0c4fa8b0b0a3e 0x2e145d881ab034a 0x138c7c28507052e 0x1e542a48e5b0efa) (w 0x8c47c587910ca6 0x1e6c7c385f11f02 0x2c2e7bc8f848e37 0xbbc0d483331f16)) (q (w 0x17c47c0871b05d6 0x3a5238dc79b1f0e 0x15c0e58a250042 0x48c13a81a9001a) (w 0xc545c88ac3024e 0x1d6c0bb8297074e 0x3e1479d83350302 0x6a202bc79b0be2))) (q (q (w 0x396c17582ef1616 0x1c6c79d833500ae 0x17c47c082310f36 0x3e2400640579f0e) (w 0xa5c1d38ac31302 0x7040f48540874f 0x228e45182368e37 0x260626589b50999)) (q (w 0x2de24dac60d1071 0x2c2e1b483bb163a 0x1e5a5bcc6150f25 0x192402b4b918c2a) (w 0x100c68e40578efe 0x1dc6434e5b880e 0x3a560798b26990f 0x3a5408d8e770019))))) (q (q (q (q (w 0x3e1e0998e1a9e77 0x20ba7c4c12f17fd 0x5d27c5c77900ce 0x188c4014f8d8116) (w 0x27c611889f09007 0x39da761c2c31d85 0x33c44b4e77831a 0x2ee61468bb8912f)) (q (w 0x32e2714c29b1c51 0x9d47994cb98012 0x367615c8d9c84eb 0x3ac23a9c29b0ea5) (w 0x5fc7214eb182fe 0x3e3e29185ca9c87 0x16ba7c8c18f1501 0x5f452a45af811a))) (q (q (w 0x75e0c481d694ab 0x32aa585c6a51615 0x4d46cc4f938092 0x5bc63081729f2b) (w 0xd5c18a4c619902 0xd6c14b82d702ce 0xc5c44c886e82cf 0xd5c18a82951c72)) (q (w 0x3e5402b8f4902ce 0x59e02b8f4902ce 0x2ffc0108f930019 0x366409a817102de) (w 0x38e602b8f4902ce 0x2ec40988a8b1585 0x377414b83a7001a 0x8c471c864f1626)))) (q (q (q (w 0x321d3cf4900ae 0x9e437f812d119e 0x38e414b8d250666 0x3d2402b8167074e) (w 0x11c1ab831682cf 0xb5c14a8de3001a 0x36121abc7d501ee 0x3dc0b481351a5a)) (q (w 0xb6c16b829506ae 0x3d2402b835b01ee 0x3dc7a48c6102ce 0xc521abc05702ce) (w 0xccc13c8f79160a 0x289416b8d2505e2 0x59c07b8357052e 0x1d7202bc0571e92))) (q (q (w 0x2fda0b3c76d09ae 0x1d9412b82798a92 0xbc640288011012 0x33221abc64900ad) (w 0xd5c3c743a78dda 0x233e306879a86af 0xdb45234ac38f2e 0x2bb60958aec960b)) (q (w 0x1fe2630cdfd0f89 0x332a692c80106e6 0xdb44e443a7874e 0x1ddc30c87649a5b) (w 0x38e630c87849bfb 0x7d479282570ee5 0x3c9607989c483eb 0x213c7bcc60d10a5)))))) (q (q (q (q (q (w 0x29ce539877e9f27 0xd5a614c3351851 0x18643ff43578caa 0x13ac403484f909e) (w 0x3e5e20a8cc89f2b 0x3e66425861d0ffd 0x36c21d3c415074d 0x3e2c7cb4f9b845a)) (q (w 0x9a43c04f8b8ef2 0x25160dc89449f3b 0x1ffa7cfc1c71b49 0x1e023fdc7fb093a) (w 0x10dc3c04f9f9f3e 0x1dbc79687c29f43 0x2346da4c5198a2 0x3e8e49a87809e5b))) (q (q (w 0x20e27d2c5490f29 0x367a7d3c853093a 0x1d2c34888f502c6 0x18344354d9f8e9a) (w 0x3eae30688709f53 0x377c0064fad90da 0x2c861b68b209f5f 0x114456b8a0f1555)) (q (w 0x3ece22884c69f63 0x214a7dac0631145 0x18743b94ea99d52 0x3ee630687ce9f6f) (w 0x20027ddc61d1095 0x1d243ff47618ec2 0x3bd677a87f88e93 0x1f343e182790ebd)))) (q (q (q (w 0x219c30c880484f3 0x20d424e884c90cf 0x1864404483590d2 0x20dc3fd486d90da) (w 0x20de427886d093a 0x3ef61b9841114d5 0x212a7dfc7ff0ff2 0x3efc30e88291f7a)) (q (w 0x3efe3fd88089f7b 0x1e02258c1590961 0x60451b435786ae 0x39cc4778e7e9f83) (w 0x362a1adc35d06b6 0x33d21aec0fd019a 0xd4c177835905d6 0xb5411e831285d7))) (q (q (w 0x9a613182691746 0xd6c14a8e7105ad 0x9a6134835f1ce6 0x35fc16a8af305b5) (w 0xd546018e730372 0x9a61ab82eb04d2 0xbae22883c51ed1 0x2242134c2691f01)) (q (w 0xa646f842ef8afe 0x91c52288a886a7 0x1e473343559c06 0x2f4c14c8b5886af) (w 0x3c44a0435988aa 0x22a62088cc886b7 0x250679988430f75 0x8ea5acc1e1039d))))) (q (q (q (q (w 0x27d2601c2351dbe 0xa5c54585251772 0xa5c50d8a2499eb 0x141c13486569aff) (w 0xb640d281ce9be3 0x344a238cf6b08e2 0x345becb7d124a 0x5cc04181869a27)) (q (w 0x3c450e4e678236 0xefc61e4e71852a 0x3b7e03d8db49ce7 0x132a50dca1b1739) (w 0x28e47b4ce870c7a 0xc5418d8525009e 0xcfc7784fc39516 0x135c2214fc5862e))) (q (q (w 0xc6c7008cf68887 0x3f2613487869f8f 0xb440ce8e510485 0x6727e5c3410676) (w 0x346c5c24fcd8106 0xcfc02281a90372 0x8046ec831b0676 0x18d465c4d1b852e)) (q (w 0xa5c7e1435d86ba 0x24ac21483fe9f87 0xf0426684cb091a 0x7f47784fcf80f6) (w 0x3e0c3ad4ef19f8a 0x1e327e2c7910a92 0x33c42218789195a 0x110e3c5800b0f2e)))) (q (q (q (w 0x1df2656c00b1f85 0x32b43c885490886 0x37c07b8fc51cee 0x5d403b8fc48887) (w 0x110e3c08df10886 0x17d4678c88902c5 0x3f0e12a841100ea 0x295414b88f10ef9)) (q (w 0x1e247e7878d1c1e 0x3f1406f877f1f86 0x19027e8c00b01fa 0x2d7c3c94fd38afe) (w 0x95451a8615099e 0xc5c1038b789fab 0x1e5c7078fd5063a 0x1e042218fd11afe))) (q (q (w 0x1ef2221cfc91be2 0x2d402e8ad31ee6 0x3b4068819b13c2 0x101c267850701be) (w 0xbec0f580b6816b 0x5d4169819b1c8a 0x6ac2038411016a 0x22b447a82350a1e)) (q (w 0x26c436486d100be 0xd047e2834f146a 0xc540ff81f1063a 0x39c45b2831b1c02) (w 0x9a4221800d052a 0x3f2412a8df10a0e 0x29543c640b58f02 0x383a221c77f0efa))))))) (q (q (q (q (q (q (w 0x110c06f8a559afe 0x110e09881270272 0x34066813714a9 0x3cda05ac0b50886) (w 0x110e3c68e0f1516 0x1d6c2fa806319e1 0x110a52ac25519c2 0x29547e187891f9e)) (q (w 0x141c6bb80f70efe 0xc744d7444381be 0x57c7078dd91112 0x110c08281390096) (w 0x95406f80f70efe 0x672221c5071aee 0x5bc03b8047185a 0xde465149af82ea))) (q (q (w 0xfcc3ac85f495a7 0x2b4c3c4841100ea 0x26bc3bf8e0f088e 0x124c1b6849104aa) (w 0x26be24b85071aee 0x35fc4d781391c1d 0x35dc738800d0886 0x37c42838269016a)) (q (w 0x1bfa05acfc90f02 0x26be1a08443823e 0x5dc0c489410efa 0x3f246f88269016a) (w 0x7c418e89b0816b 0x2d9618d831515a7 0x3b34285846b0db1 0x564364870d117e)))) (q (q (q (w 0x1a2c44484170832 0x1e72616c15f1166 0x1e52651c131024e 0x88c1a740b5816a) (w 0x10446828a6a8447 0x187440b8db5101a 0x15247c1876700ee 0x37c3c088150fee)) (q (w 0x2d72670c0f70f16 0x1df459b8e0d099e 0x39dc79a82550f0a 0x3dc6bb8ce11f8a) (w 0x2d43c0850704d2 0x3f3c7e1878899c3 0x3cd406f877f14aa 0x9a467080fd0f0e))) (q (q (w 0x2c05a87811be2 0x13dc59b875c94ab 0x1da41e084cb099e 0x133c5604ce18eca) (w 0x2b0626684cb087e 0x33c63fb861f1021 0x19d440a8977069d 0x1c5c38886d31306)) (q (w 0x329426584cf0a1a 0x1243e98d1d1e6a 0x9a40ba80770116 0x2f8e5f185a2994b) (w 0x3d0c5e8c07b17a1 0x3b364b684070836 0x1efa79bc0b51e69 0x142c3d184110216))))) (q (q (q (q (w 0x133c27b8cef101a 0xf1470d84cb1dbe 0x187430c88171036 0x1efe3dd8f830ece) (w 0x386c7b9c6191035 0x15243df849d0f16 0x1e2a3dfc8150fee 0xdb44ff850b1672)) (q (w 0xffc704843f099e 0x1ec5e884cd0996 0x2cdc3d243ff8782 0xf1426584cf09ee) (w 0xffc3fc861d1052 0x2f8c203841119c2 0xffe2a482551f06 0x124424984510e8d))) (q (q (w 0x125c24e878b0e8f 0x28d21ffc78107fe 0x2f4626784f712ee 0xf04670cdc5104d) (w 0x9545e884cb0762 0x12442288e129f87 0x3f0c24b849d0f16 0x1efc1ff88010f8a)) (q (w 0x9a452a8ca51e6e 0xffe05a87811be2 0x62c4a08a210eb5 0x9a41ff81770f0e) (w 0x1efe5ff894087ff 0x2f4c0064a5582ee 0x3d3424b849d0f16 0x3d340a28e0c994b)))) (q (q (q (w 0x2a420a2c00d0f12 0x149c7048e13877e 0x10440a28f349e6f 0x1e042a4825517c6) (w 0xffc05a8791194a 0x1efc00641459f92 0x9a41ff814502ee 0xffe78587ba828b)) (q (w 0x37c3bf8c2d0ef9 0x18746b887728f7f 0x2ca178c2f10ed2 0xb6246cc8d916b2) (w 0x133c2be84c70b92 0x186459b8829105a 0x10043fc87a50c3a 0x10443df82f111b2))) (q (q (w 0x3e0c5f182df080e 0x954082854910fe 0x4cc0258041009a 0x1e1c0228f350252) (w 0x5141348781016a 0x58403a882685e3 0x1b2422888891b6a 0x18641a784c710b2)) (q (w 0x3c443e2897717a2 0x95408282f11002 0x3cd40948133009a 0x1e0405a8787008a) (w 0xbc60a282691be2 0xbac2288c0113a5 0x37c3bf8f4d1c1a 0x125c24e878b0e8e)))))) (q (q (q (q (q (w 0x13479a813305e2 0xbae6f880b5028a 0x125c24e84910f15 0x174c58288c885e3) (w 0x17442e7851f0a4a 0x12c436647479e6e 0xc8c59b834f09ba 0x1d1c3fc87a50c32)) (q (w 0x152409d80d301aa 0x105c20c895f16ae 0x15245f184070822 0x338209dc2550c46) (w 0x30f43ec87c50762 0x3c445e880d5025e 0x1e0412a813b001a 0x27044fd82f08277))) (q (q (w 0x1e1c1758f350276 0x9a46f880b5028a 0xbae08e877c8277 0xbac77581290f39) (w 0x34092879c85d7 0x60c1758d131dd6 0x1e1c09d81770312 0x1e5405a8269028a)) (q (w 0x362c7e5831a816b 0x3ef4788413b8402 0x3cd456083c50782 0x37c6bb813b0f16) (w 0x2240ba87d502e2 0x2d46f8850704d2 0x37ac30a88168277 0x149c0d4881b0372)))) (q (q (q (w 0x516100831b052e 0xbae6f581b91de1 0x98412180790eb5 0xc5c18e834f049a) (w 0x12412542438402 0x23d421d84cf0996 0x1b1476982430da2 0xbac41f8ef10372)) (q (w 0xcfc14b8527028a 0x80418b831b0676 0x18dc2bd414584d2 0x90e1e284cb040a) (w 0x187c30e8811102e 0x3b3441142eb8fee 0x93417744178822 0x1c444c185a30b3a))) (q (q (w 0x1d842a484170a1e 0xf047de42ef92da 0x105e2838ac1078a 0x3552258c2431e31) (w 0x6cc12d85310ad2 0xb9c33086a10e32 0x196432e866905d2 0x260c0ac88bf0bfa)) (q (w 0x1c34388870f1106 0xf0478945698a92 0x104426784cb078a 0x15a232ec50f0a16) (w 0xcc20b80e901c6 0x388470644178cba 0x105c3c5865d9e9a 0x3c4220bc2310586))))) (q (q (q (q (w 0xbbc25884170486 0x814729424385d6 0x1e2c32e8f3485d7 0x4ec0a28243093a) (w 0x4ee05a8df104d2 0x101c2088a7d104d 0x90e22485ce828b 0x346c41f85270af9)) (q (w 0xbbe025804d0272 0x10fc24e8ab51019 0x3884711880f11c6 0x205c40d857b0afe) (w 0x187c30e86191022 0x11402682ef0fee 0x3d0220bc5490096 0x38c0d4856904ca))) (q (q (w 0x38247de8acf01d2 0x141c16185251e32 0x21f42cf44b18462 0x15ec2be857f0a3e) (w 0x9340d581b90962 0x1e2c522824b11c6 0x220c2fa44b18a92 0x29f41b6840712f2)) (q (w 0x15a6022804d080a 0x114463582d113f1 0x149a32ec5251c12 0x15a432e857d1c42) (w 0x2914125824d0356 0x12c022804d0016 0x2d417784171e6a 0x15a609d82691be2)))) (q (q (q (w 0x15a43c5849d0961 0x9a420b8f350266 0x11402680330016 0x2d409d82ef0096) (w 0x9343ab44179be2 0x4a4522857f12ee 0x3c443b081450af6 0x12c1778417102a)) (q (w 0x9a4005813b009a 0xc6a09dc0b51be2 0xbbe1018145852a 0x29640688d811739) (w 0x12c65c88792882f 0x3804292833f082e 0x15a614a82ef1326 0x132432ec6330b9d))) (q (q (w 0x1d1e14c86c588ae 0x1efe2928ba71c11 0x1c343ac8af11de9 0xec41df84cf0a16) (w 0x35c14c84cd0992 0x37f420d8aa29037 0x15dc26780870afe 0x149c1df8c3d11c6)) (q (w 0x2f9458d8a82905b 0x20b477a841106e6 0x206c362882d8a4e 0x1e2c24e8f350f7e) (w 0x37a22b4c5490ad2 0xa544c98b9d1c02 0x29dc4fc46c581e2 0x201c053829908aa)))))))))) (q (q (q (q (q (q (w 0xefc4fc40a781e2 0x29c22987bf099a 0x2162053c0f10d8a 0x215419f8615082e) (w 0xbbc4c98e010a4a 0x1d1c42c4417852a 0x105c40087610c32 0x37c400680a70ad2)) (q (w 0x2042053c13b016a 0x342c16944179e1a 0xcec19f81a90372 0x15a641f8203189a) (w 0x149410186351899 0x4dc2b48a591c8e 0x15a606a80cd01a6 0x6ac16f851f1101))) (q (q (w 0xb7416b85d10ba6 0x20b43c546158b9e 0x15da362ce09100e 0x27e41df87d90c6e) (w 0x149c4038e090d8a 0x185617885490c2a 0x173c16b85d31525 0x1864092885912ee)) (q (w 0x185440a88010ec2 0x33406a856905e2 0x4ec053800d01a6 0x29e05a8df104d2) (w 0xffc0c481830f39 0x20340c187bc824b 0xffe27b84c88277 0x15a60bb86b51281)))) (q (q (q (w 0x185640a81830f89 0x29522b4c5690019 0x2d4134856904d2 0x6243be4569814e) (w 0x1d1e3c3811d0d8b 0x33473347bf9282 0x1efe3df8177001a 0x9a405a80a70ad2)) (q (w 0x15a66e08124816b 0x29c13480b51281 0x2d60c18cf0814f 0x1e52398c7311009) (w 0x1ec2053c799014e 0x3b44a6480789ee 0x6e415d82fa9037 0x11541a982dd01b2))) (q (q (w 0x2efa15dc0f10532 0xa5450d4353809e 0x5bc7e68174905b 0x2166177800c907f) (w 0x39a243ec2e91a89 0x32440c2050b52 0x6e412242bb8576 0x19147a848bf84da)) (q (w 0x6a2464c78d014e 0x359c26648d99a32 0x125c24e878b06b6 0x257e06b8ac486b7) (w 0x20324bbccf50019 0x287c72349fb9a0a 0xa5c4bb831508ae 0x173c23c88729437))))) (q (q (q (q (w 0x2b0a52ac2991626 0x29a549c0a70c8a 0x115c4bb4aa38c8a 0x2a8c292886515ba) (w 0x149454988c91482 0x25dc50d8e609547 0x17bc0d28ab092ef 0xa642e7847910e6)) (q (w 0x132426683c5001a 0x286e4648a931546 0x3492558c42107f9 0x2ac455acd9b0c26) (w 0x1c3437e847f06da 0x127426584cf0a16 0x1134006878b078a 0x2b1621f845708a2))) (q (q (w 0x121423c88730cc5 0xa6455a86fd0b9e 0xaec006878b0e1a 0x133c1e283bf0a16) (w 0x1324266835b1436 0x29c1348977158a 0x19145518a931192 0x2e646cc42bb814e)) (q (w 0x21bc29382bb138e 0x114471435b9e52 0x19141ad4663809a 0x3542e8435b814e) (w 0x2f2c15d486f81a6 0x133c26348c99e72 0x1c3423f850b087e 0x58434588891236)))) (q (q (q (w 0x286e322886492ef 0x149443780a71192 0x2ec2464c2bb06b6 0x261c1a281a51a12) (w 0x13402581271272 0x2a4e14b8645001a 0x12c2bd858511fd 0x9a4549800d009a)) (q (w 0xd6c46480a70576 0x33441688fe9547 0x29c32282bb1546 0x1140258c129547) (w 0xfdc1e34ac5809a 0x7ec12385b10af6 0x6a42b182670b12 0x21cc0dc836706d2))) (q (q (w 0xb5c16e85cf057a 0x3406980cd01aa 0xaec5518645158a 0xfde1ad88c9014e) (w 0x1d4551c6131061 0x25dc582cd731e36 0x36d424e8ab51ae6 0x169c6b849778f16)) (q (w 0x14141b384731556 0x161c4bb8451098e 0x4cc094857b0b0a 0x3402680450096) (w 0x141c1348a930f02 0x232405382bb020a 0x27b22d3c3f706b6 0xe5c230844507a2)))))) (q (q (w 0x17dc23f850b0a1e 0x22240ac891b0e1a 0x35cc58281610d16 0x1e0425a8471156a) (w 0x11c44fc878b0ba6 0x4bc2e782f10c8a 0x34c06680d5026e 0x41405385a70176)) (w 0xd6c46485b30576 0x3f787ee 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,27202970889757340920266758),(8,123624987840968476690931730),(28,6125438744705404038538038238920710),(33,6494024117452704669832),(43,1135013221251162159),(44,1139545412208287850),(45,544755278406032920444406988938),(66,932332544577454225),(78,927837191354318991),(79,117659959279767),(83,9150666050926625734753),(90,8043645209526910853151),(96,56831271426894235342291427456484769871),(97,34456525915544701768908806),(127,1099011912359174291),(129,8929066404873044705419),(131,1841989291971141638),(139,990912328638914707),(140,14206428078128464511811598),(141,824246703410618515),(146,864778000343506977),(157,7600923336364719194145),(161,386576056749472643801173466243810168381466),(162,842273747041992851),(171,66498484158208914712928410),(172,3449209),(179,8043483056850581823504),(195,85771571437601),(204,66498041368780108440174737),(208,222104838832168),(235,4612122915974116999197),(249,11142099159290017587238),(250,594281947880267333963476230187),(262,8633913992245169733770),(266,1139528365683449910),(267,61147003124512628533347499552801423432),(268,1058448728514674830),(270,11142297321521979711530),(273,19647258394225192691089440),(279,8744666513181148037259),(289,1099011914171326642),(308,1581239),(314,6641625096034969722911),(316,41210611520316187947307356373102362654),(317,1080969475564880016),(318,1013431426086068363),(323,11437247068317056942099),(341,1058448728716075162),(342,931043344219167655751412547668),(345,103916131229862),(349,614087779472378416523222196256),(358,837771247530205330),(373,1058470171944280203),(375,8670811988390866796691),(376,945838393240854617),(378,136352328261814),(380,8929070911221921120426),(402,1134992872366907451),(404,11806479223652350337056),(407,37478951172067865624117276),(417,76472675527300427052957836),(425,114363102224523),(426,73450324183863695800156299),(427,1058442681200550027),(428,9150679558429120848019),(429,614091407983961807728637911072),(430,42041764522126512389777736596632715398),(433,216059672625224),(439,3579060206902842753046),(440,977397681265098894),(462,986402131404865678),(467,279805884750227058271423963150),(471,11806425149669892284448),(487,13245271208861257801798),(490,1094503917571096746),(495,129207784546474),(496,7600878300365559554063),(500,8154384215269987958920),(507,614087779472468488515769606176),(511,1139531116342124698),(523,8043645193034236928064),(528,132505379938511),(529,8855419025868775497821),(530,123709286916303),(536,123709286916241),(537,132505379938449),(538,96768768532615),(539,1040432681274704047),(540,1080987069898670224),(541,12987016787981905813536),(545,846779545021571229),(549,995413729444282515),(563,931043344219167655751412285492),(564,968387729405624455),(598,136903762043084),(599,136354476007638),(600,1982698),(603,990912328437907595),(620,1135030266030686301),(621,1824026575072108616),(623,1040455772965273639),(626,37480131907821365445066780),(636,139103322218696),(637,1139531116141191322),(648,68010157995616555272192150),(649,968374537145409671),(650,3023159),(665,108202698242195238399959087),(667,1094502817254269082),(677,74055672631994579234283722),(687,9150666052579047956630),(688,1080992019110232231),(692,475425498197522270584937652257),(704,13577366650333239574576),(705,1040440377856114857),(711,71032730754029767500349595),(724,1135036313881682090),(727,1085481321395085451),(730,931039112868091513011654033446),(751,1121529913046376658),(752,1121529913046163637),(757,136355885244595),(762,1020099166546597742856454406176),(772,131957033476281),(778,8486367051903113371681),(784,15053101673180065120314),(789,37783396393906147640672288),(790,7627097172625338603273428251639856),(792,9150688574425945243852),(812,213856219643910),(813,100615985488010),(814,1139544311220289714),(815,71635164107590728847581198),(816,213308745809960),(817,8486466158036507517062),(818,34456525915544702910005266),(819,222652312666118),(820,224851335921670),(821,224853617901608),(822,1508763056686546982),(823,3023169),(824,3514655),(825,3547439),(826,911181903773496907051444265040),(827,8486322025257252274310),(828,2203913),(829,6491118844266153468700924303376398),(830,932341891634348167),(831,111526358554691710335696904),(832,3547409),(833,96768164479022),(834,3416349),(835,1008911880251637793),(839,9150593972441799458873),(840,3547423),(841,3187015),(842,216057524879400),(843,2072696),(844,213310893555784),(845,3186983),(846,990912328437547147),(847,3186987),(850,1085496717980950733),(852,12987471686730588627024),(854,3481903),(856,34155991687194967395319822),(857,3186995),(858,788217906391629963),(859,1040445325188653191),(860,2892087),(861,3449143),(862,1400676665629884454),(864,3547447),(865,1044962120431952007),(866,85768417058849),(867,1090000867430719627),(873,3547457),(874,3318087),(875,3099395317538511470598),(876,222656742391880),(877,1121531013698519208),(878,109412615340170),(879,224306009833544),(880,824256598411174023),(882,103915929870504),(884,3187019),(886,3023183),(888,3481935),(889,3514703),(892,3187027),(894,3383639),(895,846779545021571226),(897,3514711),(899,3383643),(900,827043686533867342118183862342),(901,11806208973589243494429),(905,3023201),(906,8966176068551625236614),(909,1040455771018895529),(910,3449191),(911,1094495670428672202),(917,36271648864101102483046444),(918,1785915),(920,131956026589296),(921,7084261359569871495198),(922,24181431311148993462222862),(928,963870385950048399),(930,1094477525801844870),(931,7084265881866699808801),(932,123159933567072),(935,8633923006042299809964),(936,1035943925054292115),(937,9003105611335123452051),(938,3416445),(939,34156139261156903793066016),(940,3383631),(944,126458468450406),(986,1013423728900579470),(991,475424289898909978206246019105),(1000,1013406134097330321),(1001,864786795631353905),(1002,968374535870169230),(1003,8264925050529462878257),(1004,1058466873409683663),(1005,1080959577744744497),(1006,11437526296992653131814),(1010,9150593984536427307062),(1021,8265105217604838694970),(1025,15704998013),(1027,9335169515515353694236),(1037,7637776301465502171283),(1041,119860593377358),(1046,69520134534379144305860742),(1050,9150666047630171045977),(1051,9150675054829426393177),(1054,138553901924454),(1055,67706930236360894685855894),(1057,86867928686625),(1063,133055940870240),(1068,71031291808897980798419078),(1072,981871590655615111),(1074,16913350842),(1075,133057014612080),(1078,136355683713144),(1079,133605830647955),(1081,1135043461982617785),(1082,12322934001327489499206),(1083,14832836817),(1084,118211527385238),(1085,113813011112078),(1086,11806461178465904492561),(1087,299615645461891771489036132384),(1088,1135036313881665675),(1089,3383655),(1090,2941249),(1091,9150621011627119288416),(1092,3383583),(1093,2629919),(1094,1445673074652561430),(1095,1117024664621293736),(1096,1062978716488294539),(1097,126451958292585),(1098,9150666051479267770566),(1099,103366643605651),(1100,1058448728246075526),(1101,37480722275694266527842348),(1102,1950094376537817120),(1103,1292568830941724704),(1104,1117015867454554321),(1105,14508844018487257410519054),(1106,1117024664621293735),(1107,1094503917638443206),(1108,100949475365906288218857486),(1109,2072672),(1110,3383599),(1111,2892063),(1112,3088671),(1113,29319698112917294823981078),(1114,36574286124867380446691360),(1115,36574286124865180886564896),(1116,837771247731761298),(1117,12986944725439260139551),(1118,1896081971361808440),(1119,1085468127255675049),(1120,279803768576604364068803043350),(1121,37480722275684918531293224),(1122,136354073100408),(1123,8670983144970466771151),(1124,614088990132322578470288498720),(1125,8855148803293056737310),(1126,3481959),(1127,2064499),(1128,1040455768535589002),(1129,972895730972352647),(1130,1040449725315334286),(1131,8154325639884241059904),(1132,6899893027718841974926),(1133,1139543212648120490),(1134,116562259992721),(1135,73450766883216111613165715),(1136,1117024664621260968),(1137,8486466158039661658246),(1138,1044962122311065775),(1139,1139547611231568050),(1140,1139543212648317130),(1141,1445673074652528654),(1142,19647258394216945615552526),(1143,842269349062525062),(1144,1139513522008596634),(1145,932341340871843994),(1146,3514721),(1147,2892097),(1148,1292586425543950368),(1149,707150362641645626),(1150,102814874558598),(1151,16913219770),(1152,299610809242050439560963653672),(1153,1013431426891784399),(1154,1040449725382910154),(1155,1094495120471548102),(1156,1094495120135372934),(1157,1445681871819423758),(1158,968387731083485319),(1159,986375739971616902),(1160,3383607),(1161,36574286084320138514333728),(1162,2629943),(1163,1292563332980850710),(1164,1292563883072208918),(1165,3449175),(1166,2810143),(1167,26599578080260235488083990),(1168,3088727),(1169,2547999),(1170,1035929630799093894),(1171,1950085030084919310),(1172,1040432131183337622),(1173,139103053766856),(1174,2892119),(1175,869293696008708268),(1176,7121294495597676847276),(1177,932347937941610635),(1178,106114953126063),(1179,1058466321573306507),(1180,103366643826827),(1181,1589797059895279630),(1182,1589806406616612896),(1183,986391133402873998),(1184,105563720261665),(1185,102815008776326),(1186,8670811988390934077609),(1187,788217356300238987),(1188,842269348257251467),(1189,1062978718233223343),(1190,932341340804694166),(1191,98416693690502),(1192,102816619585650),(1193,986402131471908998),(1194,1139547611231699122),(1195,842273747645841542),(1196,1094504467595583658),(1197,19647258394225192422604814),(1198,986406526632845459),(1199,116010826260627),(1200,34155733468823776722681870),(1201,1589814654229069838),(1202,1094503917571162290),(1203,1085494517078286505),(1204,2744607),(1205,62871780463815627174445190),(1206,15705260218),(1207,990912328639307915),(1208,1044962120432017583),(1209,1040432130981970062),(1210,1135007723425087518),(1212,13208413754460270542886),(1213,19647110820264355939139598),(1214,14508844000472858901004302),(1215,8486340030308973068315),(1216,76170591763467142023053466),(1217,3481969),(1218,8486488679886492393677),(1219,129206173802669),(1220,1135039063399211180),(1221,1080987070167130256),(1222,1040445877024571527),(1223,70730204160228680669446282),(1224,8634062630277010899082),(1225,6936818045460759527558),(1226,932332543839166602),(1227,8486484158686758821927),(1228,968387732895285383),(1229,968361341193633926),(1230,118208171532426),(1231,102816753819802),(1232,101716906614955),(1233,6899915548466227757198),(1234,8633918497494601515146),(1235,1135043461982617789),(1236,31131758528153741401669642),(1237,6899798441129872670736),(1238,113810124955694),(1239,1139513520800653469),(1240,19647258394225192691040270),(1241,936862532081139847),(1242,138552827338838),(1243,96720965453179301778620448),(1244,136343804387383),(1245,990912328639144095),(1246,73146911988722182323912850),(1247,1094493471136465043),(1248,85222285721734),(1249,13208332681418425950255),(1250,932333094467453063),(1251,129207784136843),(1252,1058466322848465038),(1253,129207784038539),(1254,13872496541113814548536),(1255,1139543212648317098),(1256,788217355763310730),(1257,1139531116342493384),(1258,986406529451647123),(1259,8080642289267893158022),(1260,8634062628074900676755),(1261,19647258430258388293386262),(1262,1139514622124392616),(1263,139100906021032),(1264,990912328639144083),(1265,103915594293390),(1266,96218677321870),(1267,1103514963975757970),(1268,1085481323139809415),(1269,986391134678106271),(1271,1693488158186602552),(1272,1080969473349263407),(1273,3023191),(1274,9298276039463032750258),(1275,8486470663288824971407),(1276,8486470663288824971398),(1277,8486466157489234174016),(1278,1117027410648703144),(1279,1094495120404332698),(1280,1040449725315760270),(1281,1013431426891849943),(1282,118211594215559),(1283,995413729243398294),(1284,995413729243439254),(1285,968388282987135177),(1286,8855301946026721869968),(1287,123709622509772),(1288,968389382498336903),(1289,136352328261805),(1290,123709890977992),(1291,31435871654542306642878486),(1292,1058442130840871051),(1293,16175153338),(1294,8486326530506415587462),(1295,136355885326525),(1296,720663361889640587),(1297,8539496118570289373311757392994342),(1298,1094477526070509718),(1299,1094477526070542490),(1300,869297544030929050),(1301,126447528566823),(1302,1013397337668722827),(1303,9039899997201130422428),(1304,963886330949066886),(1305,977398780709625990),(1306,29319845722916825407553568),(1307,12987016787981636993041),(1308,1099011914909311159),(1309,842274846687944858),(1310,1094495120471548054),(1311,133605831188693),(1312,1094498968963555482),(1313,91819019985034),(1314,792729753094414482),(1315,1058466322915647686),(1316,118211594494102),(1317,4316799350066922192914),(1318,1292581477406097430),(1319,26599578134303431016529942),(1320,118209782145162),(1321,8855202846491604951089),(1322,623996742166760796359484498067),(1323,120410617782426),(1324,1094498968359362743),(1325,127007620407462),(1326,8634067138824709456076),(1327,16926990841650492131688462),(1328,11806479192865420607517),(1329,986391685037965471),(1330,71032767710572707816292511),(1331,34155733486843123370377230),(1332,1544788004408262688),(1333,29319698144468883111936022),(1334,12987052816778052313120),(1335,13577312604388730871887),(1336,29319698112917294823981070),(1337,86871888756769),(1338,1040449725517127830),(1339,9335146991469098057834),(1340,1013413832088191132),(1341,62871780463815627778539664),(1342,114363102093451),(1343,1139539913509396685),(1344,986376289995956366),(1345,29319698112943136233275424),(1346,102815746965565),(1347,26296202859679909463449626),(1348,26599578080272879938953242),(1349,8966176068551893532811),(1350,1085494518957400233),(1351,1040455772629491847),(1352,8670987639222433071242),(1354,76171292834334579537576138),(1355,56221766037669437796352171),(1356,1058448728715903115),(1357,87421510336545),(1358,118761685926023),(1359,114363102478471),(1360,968389382498762887),(1361,138552290164795),(1362,8892389113150192607367),(1363,34156139369260888311283782),(1364,116009685147786),(1365,8486475169637500305608),(1366,8486466158589753508040),(1367,111225344855148633803726895),(1368,1085484072322023622),(1369,1661876646850478150),(1371,10551929453568162258970),(1372,136901614297260),(1373,37481017459623294560436276),(1374,13208413754460270772294),(1375,824256049930616982),(1376,542278793642921171429886263318),(1377,2064626),(1378,1085496714557874315),(1379,1040455771153162409),(1380,1121529913046130869),(1381,73450914556265487358607560),(1382,73450914551754191149842636),(1383,1139544311555612853),(1384,936862535235461255),(1385,57128054056024804384047118),(1386,71032878418060948539039944),(1387,1058469622188753101),(1388,1040449725516931207),(1389,29319845722928921377816598),(1390,9298276039463033012434),(1391,36574286156395326617550880),(1392,29319845686895725909377038),(1393,240188175867049786649616834577),(1394,986403780672577675),(1395,11437373169657520209951),(1396,8707921672962785788108),(1397,36573843362462369485094944),(1398,986394433817034909),(1399,869297544366383261),(1400,100949475365906288218857546),(1401,98416425255046),(1402,1040450275608510671),(1403,10551893412126692425745),(1404,827009236169709322316370542671),(1405,133605831123122),(1406,24181431311140196295327758),(1407,8634058125577939419334),(1408,846779546229530781),(1409,842260551895761030),(1411,1292595222710714416),(1412,9003105606939157643476),(1413,76171255918323485374070989),(1414,1117024664621220025),(1415,1053937981860438159),(1416,34155069322960886986653713),(1418,1040449724778430602),(1419,9150593985088197378198),(1420,1950162546862784544),(1422,9298240006267967611082),(1423,76171182131347190535807180),(1424,118761684787223),(1425,33853797224871843798024232),(1426,8670960626971927077021),(1427,720663361621205127),(1428,1058466873409667279),(1429,708168201471936029885886365727),(1430,120960977551387),(1431,120960976576587),(1432,10552235715936553009183),(1433,34155991687204313848217632),(1434,118211594018951),(1436,1589819052812550214),(1437,827042477460455760500823244872),(1438,931039717331005828323848421448),(1439,139103053611165),(1440,136354476007629),(1441,8966203116541158547657),(1442,1121523315976626377),(1443,76171477315286115515269330),(1444,1094504467595583690),(1445,1139544311555875029),(1446,1044962121573015718),(1447,1139544311555596466),(1448,846853145309220565352855535686),(1449,130305953980587),(1450,116008611299462),(1453,8966104026352293486731),(1454,1058466873409224843),(1455,1058466873409495179),(1456,134702188298408),(1457,127008761258150),(1458,463043377573595008880301309966),(1459,1139516821147566234),(1460,9335156004714324574362),(1461,986391685037965469),(1462,73450951463264434129682638),(1463,1040450275608019079),(1464,8929066404872709161106),(1465,29319845686869884500394006),(1466,846779546028187787),(1467,1058449279075721355),(1468,1917043),(1469,8929282601297611768013),(1470,69519986919886462005698694),(1471,12618036865563303231567),(1472,76171182131347189529133243),(1473,103916265373863),(1474,1094477526137757862),(1475,968361341193699466),(1476,121510733349021),(1477,1040450275608092807),(1478,6774587278111916776881606179225670),(1479,8560329705972183711912),(1481,1085496717980852429),(1482,1040450275608289415),(1483,1094495670428213395),(1484,986391133134340230),(1485,181970382438406),(1486,842273746773524627),(1487,134706416558269),(1488,85221950218374),(1489,842273747646120104),(1490,8523238036351483216022),(1491,1094498968963309715),(1492,130306826453197),(1493,986403230916870298),(1494,1094478076094898330),(1495,8670879544584166523034),(1496,73450729886136926427529384),(1497,1058466323519676623),(1498,1058462474557808840),(1499,113809252556943),(1500,8966135536155247419546),(1501,1589832798117167152),(1502,846849518089030855946956030024),(1504,1058470171206344843),(1505,76473708738656327737770163),(1506,8265136760399987286172),(1507,1842034374364004401),(1508,10551929453568162258958),(1509,986391133134405766),(1510,120409073868934),(1511,279803768724178316658479456278),(1513,1094493471136735379),(1514,1121529913046393045),(1515,1094495119531794579),(1516,1058460275534569670),(1517,932353985255563403),(1518,133604757094517),(1519,1094477525197996179),(1520,1094478076094660755),(1521,34155991763778153507848224),(1522,34156139369260888915304480),(1523,12987052816778589241376),(1524,1044962121035997319),(1525,1089990971155439762),(1526,8523368657784717525126),(1527,1040449725315375251),(1528,9150666051479267909830),(1529,130306356682952),(1530,34155991763780352463994912),(1531,34155991763778151360233489),(1532,936862535436583047),(1533,13577348635934461657136),(1534,8965964399367460831366),(1535,824246703410593939),(1536,8966104026902922125513),(1537,747778050492341194612722188326),(1538,1117024664621359281),(1539,74962367014719950362837190),(1540,68613440138143526198296711),(1541,968361341394993287),(1542,972895730904776839),(1543,32038674276311596202786826),(1544,128655075008566),(1546,102266796220470),(1547,936862535503962251),(1548,1445681871819456526),(1549,103916399558813),(1550,1842004685268148230),(1551,1747432393037717551),(1552,8670992143371077992590),(1553,1819489987075645487),(1554,851283146058317978),(1555,102816485294234),(1556,986394433816969373),(1557,133605831155925),(1559,792729752825897095),(1560,1044962120431952041),(1561,1058449279075868826),(1562,1094503917571219669),(1563,932356186829086859),(1564,12654903332112488210463),(1565,896312544523829383),(1566,120960977551507),(1567,1044962122311000233),(1568,1013412731167154318),(1569,936862535235526815),(1570,1094478076094881962),(1571,71032730812578762820239498),(1572,71032730812578761746538634),(1573,1040428282691272873),(1574,103366643761299),(1575,10403111055),(1576,1008893188419747873),(1577,968388282986668167),(1578,1139531116342476954),(1579,972895730300936330),(1580,8523382168583801094294),(1581,986406526565638286),(1582,9298023808193931870364),(1583,9298023808193931911324),(1584,8486430102296889712670),(1585,8966135548799832473746),(1586,70730204160225930347012234),(1587,130304208887976),(1588,8633913992245169840270),(1589,1094498968963571890),(1590,1094498968963571893),(1591,18438037404183536125165574),(1592,73450582456316567458594962),(1593,1080994218401956011),(1594,1040432681274695830),(1595,8523413684433464967302),(1596,11806208973588706598929),(1597,968391031765778567),(1598,67707557569739948162424879),(1599,1135039063399309484),(1600,968376734960574611),(1601,1040450824424702118),(1602,1040455773166624934),(1603,986376289995858059),(1604,1040449725651321031),(1605,69823804979453883109982342),(1606,1058470171944542378),(1607,8855274904080005603375),(1608,129206173646957),(1609,1044962121573064870),(1610,128107534688406),(1611,1445686270402904102),(1612,1441257437901815840),(1613,1135039063399170237),(1614,127008760782983),(1615,1040450275608436886),(1616,34154552751084675411476494),(1617,842258351797813276),(1619,1040455769877831815),(1620,117659959222411),(1621,599229175598864247485581377675),(1622,626471110608410154864590667915),(1623,824246153319137418),(1624,13873054991866326212696),(1625,6789226074074862731402),(1626,1089992620221554834),(1627,8486511180284925698087),(1628,1099011909875818634),(1629,9335146996416699236506),(1630,1040445877024710791),(1631,1035947225669755014),(1632,74051170959814380025741344),(1633,927828394320977935),(1634,123159933067360),(1635,138553499271264),(1636,12322888959833724805134),(1637,13577312602188029493265),(1638,138554573013104),(1639,138553096405056),(1640,12617969311018801094687),(1641,100949106403997718168330257),(1642,1058469622188712090),(1643,842261101920100502),(1644,7600896314770914394139),(1645,12987070831177165439005),(1646,1085496717980573866),(1647,2064602),(1649,26296202859679909463449614),(1650,138553096126494),(1651,12322934001327489499150),(1652,7600923311624432263215),(1653,76171182131347188388020378),(1654,279805884750272098667825020966),(1655,7600923336362504347663),(1656,119859653853248),(1657,846779546095444138),(1659,842272098110234792),(1660,9298276039463032791218),(1661,96217938935951),(1662,69520872336584250657857686),(1663,986399381686542483),(1664,8523413693231168536710),(1665,1094503917571063974),(1667,1094503917638443174),(1668,102816753819818),(1669,101716571013289),(1670,1589827849979445286),(1671,76473487157030168680571050),(1672,995415378779332754),(1673,69519986919886462005624966),(1674,1139539913509134509),(1675,1139539913509036205),(1676,842269349196808334),(1677,9335146978823103701131),(1678,1080977169931051089),(1679,1135026963334570077),(1680,8264857502583775559738),(1681,986391685037899935),(1683,9150634525731381903510),(1684,968361891486474387),(1685,73450730012249808406995078),(1686,1058466322848006215),(1687,851283145991192733),(1688,968370137823658119),(1689,9298167906338033598497),(1690,1139513522210095274),(1691,9298276039463033053394),(1692,7600878270131204579382),(1693,1058470170803527855),(1694,842274846889312426),(1695,837756402579759239),(1696,995413179554291858),(1697,7969961829223346978962),(1699,792729753027223687),(1700,788223404620783751),(1701,1085466478122492072),(1702,132503232192687),(1703,1085496717980590253),(1704,1058466873409249419),(1705,129758144512139),(1706,13577348635934797389872),(1707,1139531114798727325),(1708,7490215850328657715346),(1709,990912328639144093),(1710,1094503917571219657),(1711,1121523315976298665),(1712,614090803558139179633424580776),(1713,5030631863957386563715866889134251),(1714,65894353330339971014918343),(1715,1058466322579603590),(1716,255041945181199821217651351566),(1717,1121524412602171542),(1718,981901830581215370),(1719,8892398125847945208020),(1720,1058466322915647630),(1721,138550948642846),(1722,136354474958935),(1723,136354475982937),(1724,9298212923638247186507),(1725,7932924208295196156042),(1726,12322780866295170981919),(1727,73450729886136376067539078),(1729,128104850071694),(1730,7932942225441410891910),(1731,8634058125027780444298),(1732,842274297670262931),(1733,6936818041062713122950),(1734,9298167934925336166493),(1735,8855364996965891448886),(1736,12987016787981637378080),(1737,120406858768467),(1738,1058466322848104590),(1739,7140032177226189398194071995605024),(1741,9298194954321929101383),(1742,103916131229846),(1743,933474495296642634549762899982),(1744,1094475325906346131),(1745,792729752087707787),(1746,9150666051479267508390),(1747,1058472370967634059),(1748,1058466873409658961),(1749,8707921672960638042284),(1750,8265069165717538734161),(1751,932341339932188806),(1752,9298240006267967209642),(1753,9150639029324163661929),(1754,8671005660219421343883),(1755,8634098664021563957402),(1756,8043492070650799120522),(1757,1058442681200779430),(1758,6125540256393235927987932551790632),(1759,7600770212331275804806),(1760,842259452384067718),(1761,76171477315281164759933111),(1762,279803768576604378913216659487),(1763,74962256302714915336290446),(1764,13872496542763753201720),(1765,1058449279075877039),(1766,1099011914909573335),(1767,1094495120471548039),(1768,990912328102273181),(1769,1058466323049701515),(1770,6899906535768945041562),(1771,8670811983992216232071),(1772,1094478076094898346),(1773,896317493198766215),(1774,1094477526137757831),(1775,6899911046515666509959),(1776,279803768429039432424491483185),(1777,101167351849095),(1778,842270998598623371),(1779,824254950485901447),(1782,9298240006267967250602),(1783,8855148803289835233310),(1785,1040432681274720431),(1786,69823804974949733793865862),(1787,968375087236694151),(1788,1040437628540108969),(1789,8080516174183870578843),(1790,133053390389264),(1791,8671010152272834715817),(1792,1139513522210095258),(1793,1094495120404078731),(1794,846779546028318867),(1795,8486430115490425069607),(1797,100061396852759),(1798,1917114),(1799,1982682),(1800,15704998003),(1801,71032730817082911062605962),(1802,117659959279639),(1803,255032272593907155633241767950),(1804,9150620988537844391975),(1805,1094495120403939478),(1806,100949106358957323512569887),(1807,11437373169657520111647),(1810,1139539913039011979),(1811,1139544311555645621),(1812,8966176086144348250259),(1813,9298253512116429856951),(1814,8966176069101918019757),(1815,11843201538727830872090),(1816,73450914497709894297575559),(1817,720663361889624199),(1818,87971601793159),(1819,11806425149670160719904),(1820,1523827),(1821,6899911046515666370695),(1822,1099011912090706067),(1823,8265069139324829949967),(1824,23878056036510077672480790),(1825,2398328957001978265617),(1826,8855301948225745174700),(1827,1099011913835569335),(1828,972895731106341011),(1829,93469830922286),(1830,792729753027199111),(1831,1094498968963342483),(1832,98967926202513),(1834,1085494518957334697),(1835,9150666051479267631279),(1836,74962256293718159898493070),(1837,8855328947281171587153),(1838,1058466322915647503),(1839,1288112508703596570),(1840,1094495670428459155),(1841,1040445877024596103),(1842,788217906391629969),(1844,1058470169058599051),(1845,106390084321065885076029457),(1846,8523413693231168536719),(1847,15053002578592818323462),(1848,69521167570066619963170950),(1849,1058466873409659027),(1850,932345739992227975),(1851,87421711687819),(1852,1058466322915647623),(1853,8892389113697330872488),(1854,986402681496150155),(1855,869297544165146785),(1856,1099011914439475347),(1857,1751932692720738310),(1858,13577312602188029632529),(1859,8966135553199758000274),(1860,10588940058399664103456),(1861,8486515704233438339277),(1862,792729753094307879),(1863,11437733493362508881970),(1864,15237276345301798739990),(1865,12987052816778924777545),(1866,824246703410520199),(1867,1292559484488859662),(1868,76171477315281164491440278),(1869,73450914551752541345202310),(1870,8670987648569691422859),(1871,1062978718233125037),(1872,129206173704365),(1873,9335147005214604058805),(1874,16913350874),(1875,9150404801458388541468),(1876,138554170409056),(1877,1121523314097201318),(1878,76169411027718040785748122),(1879,11806208971389213605905),(1880,2398346971400487747601),(1881,623995230898868868974619549850),(1882,7600761188634916823101),(1883,108202661326189092844003375),(1884,932341341542989959),(1885,138550679789622),(1886,842269349196734606),(1887,136351656190009),(1888,136352327213111),(1889,86867257516055),(1890,1085496717980688557),(1891,10551893420373096783894),(1892,9335110971468507898056),(1893,1040455772226789511),(1895,9335119933581074186256),(1896,35365286342613526883942406),(1898,128657491869774),(1899,9150404794861318774800),(1900,1062978719373934731),(1901,7600923328665922953231),(1902,34156139369260889183739936),(1903,8671005660219421368459),(1904,9298239962829606625341),(1905,279803768724178326555694850080),(1906,1837521980522823709),(1907,1585388571379499040),(1908,29319882544327584760545286),(1909,119859250970654),(1910,14314966168712985772061),(1911,792357796324418850233786949664),(1912,9334894775043940892811),(1913,138554572750960),(1915,1044962121572728967),(1916,34456636623030741790441478),(1917,76171182131335094766903466),(1918,8376917447770257617167462351634511),(1919,138554573144176),(1920,113643491624268673533354039),(1921,131957100593264),(1922,1094478076094881946),(1923,9150512902143969075257),(1924,1396214294466838550),(1927,138555109081147),(1929,128656686399566),(1930,931005871798895159290219675704),(1931,136355146842232),(1932,128655343992862),(1933,7600896314764337471503),(1934,136355147104376),(1935,138555109621880),(1936,69521167673662056447795350),(1937,128655344189494),(1938,932345738918355079),(1939,138554169868318),(1940,16913416378),(1941,138553096011792),(1942,8671005660219421614219),(1943,138553499009120),(1944,65893393987040002270527634),(1945,105559626096671),(1946,1786042),(1948,1917146),(1949,824246703410618513),(1950,86871888371745),(1951,8855473044873370263623),(1953,119859250855952),(1954,8486367031562886520896),(1955,1523837),(1956,2064570),(1957,9298275991627162722397),(1958,1982650),(1959,113252852031503),(1960,2064475),(1961,1917053),(1962,2064618),(1963,1288116356994220046),(1964,138551418658973),(1965,12987588805058301231136),(1966,86871083065377),(1967,747788327321254800621033611302),(1968,846779545692659869),(1969,131957100331120),(1970,1040450275608486038),(1971,8965959893569615552647),(1972,42041805158758030437456100095488639122),(1973,76171477324293313964662969),(1974,8523418197380820164758),(1975,614091710584567810178229362838),(1976,1058470170803527819),(1977,133053792387131),(1978,8523373161384681005198),(1979,8523368657783106977930),(1980,138553498427488),(1981,138555109884024),(1982,1035937327380496551),(1983,111225787599529899735777297),(1984,1581242),(1986,1982589),(1987,8966104026349407748235),(1988,986388934446801043),(1989,55500299371676765250809424672625123375),(1990,932332544376094859),(1991,1099011915513651410),(1992,986394431937814670),(1993,138554707279968),(1994,1139543761733001402),(1995,100949475365900790123339790),(1996,128657894359136),(1997,76171182140359338062487722),(1998,106114751733806),(1999,74962256293718160435380270),(2000,1040432681274703918),(2001,106114953125934),(2002,131949516365927),(2003,9298167937122211668057),(2004,138554572169328),(2005,138555109081203),(2006,138555110080632),(2007,56524071293056340049674378),(2008,601709891971112877298493800648),(2009,1094495670428688586),(2010,14508844018487257410519057),(2011,128652524609552),(2012,138549069242398),(2013,128657893621819),(2015,9150593984536695742522),(2016,12987016787981636984849),(2019,9334894772295631700122),(2020,1499200),(2025,1139544860908814445)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546950,get4 s2546950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162445b84070b61 0xd9c0d4856304ce 0xb7c15e88730372 0xb5c16e82f10ba6) (w 0x34c06680d50b9e 0xfdc3228ac5001a 0x29c15d835b1192 0x62e0c5875a8577)) (q (w 0x340bb87871442 0x9a44a0817717fe 0x49c2b442f18576 0x2d4775435b824a) (w 0x9a43a38d12816b 0x9a4178894102ee 0x1efc4a043f78576 0xfdc15d826905e2))) (q (q (w 0x39f2178c7990577 0x6440b943f7885e 0x11c6191877c888b 0xdaa2b1c2b905a5) (w 0x370c6ee456997f2 0x17de3238b1e8b4f 0xa823a3c02b0925 0x6940d182d9174a)) (q (w 0x2842150c5650c12 0xb660048c7b08ba 0xc6a304c1331f19 0x178c12147bf8402) (w 0x232602484028487 0x1cbc3a1862d0695 0x18b639188830da6 0x25de00581391955)))) (q (q (q (w 0x1e024f6c3bd098d 0x4cc34e4a21848e 0xf0453e84ca9527 0xebc12a890a956b) (w 0x2c1622989e09217 0x10924f6c9ed14b9 0x80c3c04b13888e 0x2cde1db8a0e9637)) (q (w 0x25da5abc24d0d05 0xe1400649778782 0x2e460d787dc96b3 0x1d6a37fc1350dfd) (w 0x3d45934ba5830a 0x1fbc5c88856964f 0x2efe640800c9723 0x1df24dfc0ef137d))) (q (q (w 0x32a40ba4ba5974a 0x2ffe22b811697a3 0x1e025aec13316b9 0x32244834c139886) (w 0xc961928784985b 0x5d2644c2010ced 0xe144e44ca58122 0x33861f285769957)) (q (w 0x1f8267ac9730f01 0x842494d059d82 0x9543ca4d13804a 0x3516309881e9a4b) (w 0x36060bf817b0eb9 0x20926cccf5d0f1d 0x60c40b413b8276 0x60c4084dc39096))))) (q (q (q (q (w 0x37ae4a0878e9bd3 0x1f1a6f4cde90f81 0x5ec3d34df19b86 0x3d45794e098f82) (w 0x388e13387809c43 0x20ea0c5c18b0f1d 0x5fc3ad4de99bd2 0xb3606782cc9ca7)) (q (w 0x1da2733c17b0ef9 0x39f640687bd02fe 0x204c3d4817b0f85 0x24640af4125824a) (w 0xf9c5a585029d9b 0x2f12769cb6d0a46 0x10443e44bc586ca 0xb9c3304eeb8f7a))) (q (q (w 0x3c2e0c587869deb 0x3c36425861b1075 0xd42788cabd0f89 0x3d063c38f379d7e) (w 0x399e3c38e670efd 0x35fa75aceb51061 0x256a3a3ca250e8e 0xa4467b4f5d835e)) (q (w 0x104e2098ae29f07 0x2dba571ce491a85 0x2dd45fe4e49886a 0xc5c7c1831497fb) (w 0x30be0e48c2e9f07 0x3ef60e580f91449 0x37645d6804b1b81 0xcd40c784429f87)))) (q (q (q (w 0x2dd46e08bfc831f 0x37061c386c297fb 0x3f0a755c1bd1d55 0x9545fa4fc59f7a) (w 0x3f2e47a843a97eb 0x302a209c1810825 0x47c6984c0b823e 0x93418e8cf29f9b)) (q (w 0xf744a54fcf869a 0xb945114fd187ce 0x11bc2398aaa9447 0x3f5625987469557) (w 0x3f5e23784791c8d 0x225a7ecc0750efd 0x5c40ba800d02a2 0x1fba605c11f1816))) (q (q (w 0x3b1a7edc857035e 0x30443f349199232 0x194130897a9823 0x2fc25086d69fbb) (w 0x1534285807300da 0x23d411c87dd0592 0x1b4445689111446 0x6bc1a886c90d9a)) (q (w 0x191c769454d85ca 0x288c36646d799be 0x15243f18e07075e 0x19c3584fdf904e) (w 0x20643b389f1082a 0x1e740c2875e8d63 0x3f8e3238cde9fc3 0x20bc7838fdf1055)))))) (q (q (q (q (q (w 0x3a4c19389009fbf 0x1b34387834d0a16 0x7c68983e89203 0x17ea00fc4930716) (w 0x2fc00f84971496 0x1aec5c882c901be 0x944127890102b2 0x6bc2a6824d13e2)) (q (w 0x1ebc42b884d05ca 0x3f7c1e684cf10d2 0x1b340d78a22817f 0x3b8c1d78849110e) (w 0x3b0477143cd85ca 0x133c05f83cd10a2 0x2fe7ef8bc50e5a 0x1fac3f7854917e9))) (q (q (w 0x2fc3f983e98fd2 0x3f3c1a840bf9fbe 0x1b16362878e8a9b 0x191436284cf017d) (w 0x2aac2818fd10f02 0x337c36b8fe3178a 0x7a05fcf351e72 0x14241268497133a)) (q (w 0x19cc47a82351806 0x1ac429887230e42 0x20640d785490822 0x205440e87e11026) (w 0x81c28f80bf101a 0x15ec2bb878103e2 0x2aac28183dd1fa2 0x337c26786450c6e)))) (q (q (q (w 0x2f1479c86d71e6a 0x3b8c781401f9fc6 0xf343ca40bf85ca 0x1d449d43cd899e) (w 0x38643e682550876 0xfa2358c86910a2 0x1f321e6c6b1079a 0x37aa1f4c8510306)) (q (w 0x3cd41a081770886 0x534058827e8d63 0x3e0c125821f0292 0x15741d68d131c92) (w 0x7246e08a5b0752 0x3b8c43440b197fa 0x3c343c48ec1017e 0x133c59f80b10f02))) (q (q (w 0x18dc5b684fd0682 0x3cd43c18cdf0c8a 0x17244fb40b1803e 0x110c605831502d6) (w 0x1e047ef83cd023e 0x2ddc57483c71296 0x140426780b11e72 0x7c27e8f350682)) (q (w 0x1ac466f86370c8a 0x7e66f801f09fa 0x2dd431b83c71295 0x3432058c3410a02) (w 0x7c3c340bf8a3e 0x337c3218cdf0c92 0x2eb40258dd8803f 0x11547de800c843f))))) (q (q (q (q (w 0x24e451c8e470a4a 0x3cd414b863b0c66 0x38da1d6c01f19be 0x3dc7ea43cd9116) (w 0x140618e88ec8887 0x1f0c10f825500ea 0x29c0068813109a 0x1e243a380df01f2)) (q (w 0x110c3c083590966 0x1ac619f8e2c86b3 0x3f44221812506b1 0x3f8c5e28ed30a06) (w 0xeb466f86451fae 0x1f221acc01f1e6a 0x27c445187c504f2 0x125c05786871986))) (q (q (w 0x1d1c722801d0046 0x37740f88781144a 0x47c0a4814d01f2 0x2eb47e18dd9020a) (w 0x13f41a080b11f8a 0x3cd4358864506b2 0x192466f801f075a 0x7666f864319be)) (q (w 0xb7200fcd811fc1 0x8412540b19af6 0x52614a82d1001a 0x1e420a6c0211bcd) (w 0x9c43c0427986e6 0xeb60158dda86b3 0x121a221c6db1611 0xdcc24344fd923a)))) (q (q (q (w 0x1b1601181d08a07 0x58a36bc06502c5 0x2c841f946db80c6 0x1d1e58c87168e5b) (w 0xd3416f824d1f41 0x14a2480c34f1c6e 0x30bc1228d0103f6 0x222c0b0493b84ca)) (q (w 0x2c660858c791557 0x3032590c07b0805 0x106c0524b3f81f2 0x2db60958dd4814b) (w 0x18c5bace9702c5 0x1c00580fc9723 0x2fd60ea8234978b 0xf400b81d518dd))) (q (q (w 0x58411c8237017a 0xaa4348867302c6 0x5c01e86689817 0x58411c8237017a) (w 0x1d444488ad1d8e 0x243a889f8802f 0x19a65fa8dbc817b 0x1b4c1a88c0b069d)) (q (w 0x1b4c339867a8ea3 0x2fd62a38f008cf7 0x368a54cc1311531 0x258c2874c0b8016) (w 0xc747e949638822 0x1b4c4c1834f155e 0x95428787170e22 0xcb471b4c0d8822))))))) (q (q (q (q (q (q (w 0x1a2c35d8e1e98df 0xe8c1cf8a469987 0x6a45d18d348747 0x335e0c88cd69a1b) (w 0x287269ac1350995 0x71410c46e18dc2 0x35ee75c8dae943b 0x360614a80cd0635)) (q (w 0x10120a6c14d01f9 0x3444c8498f931e 0x204a6d7c1371b47 0x27940d44dbd8a1e) (w 0x132a4f2c2011a32 0x32b4743834502a2 0x32b65d682970a4a 0xb5a6e0c6ed07e1))) (q (q (w 0x71c2a24ddb85e6 0xb5c1108b828a8b 0xa5c5128a27175a 0x15e42c48cea9707) (w 0x38b627e81649bcf 0x1e02722c40707dd 0xf741e34e4984da 0x3a4e122878087bb)) (q (w 0x1e0274bcd0905f1 0x92c3c04ed3948a 0x341675f8d049f87 0x1e02472c8e50f01) (w 0x33ec1064fc58432 0x3f4e6a687809f9f 0x2bde1f8896915ed 0x1bc42438b2f07e9)))) (q (q (q (w 0x3ac345868d1236 0x245470f4fd59792 0x3f8612a8b329fbf 0x2ef27f2cf071019) (w 0x14c4614fe78dce 0x1684154832b03aa 0xebc1a782390146 0x19cc340872f18de)) (q (w 0x61437a87590da6 0x6161df84cc80a7 0x104a7f4c4d50a15 0x166c28744138766) (w 0x1b2438685fd06a2 0x3fae345888902b2 0x2f427f6c335062d 0x33ca5e8c20b161e))) (q (q (w 0xcce0fc833304c6 0x3af42a6805f11d5 0x1d460c48eb83f2 0x91260cc255075e) (w 0x25ea362c2470d8a 0x35c14f4fef9c2a 0x3fce20d850c9fe3 0x1b4c1a682a50cc9)) (q (w 0x96c52585f90e9a 0x80c2a64ff584be 0x3fe60e48eb89fef 0x92a7bfc2611efd) (w 0x80c4e74d7b9af6 0x2c8e0ec8b22939f 0x173a592cb891649 0x6941488f831a82))))) (q (q (q (q (w 0x39c08340ff81fe 0x5826a0c16102c6 0x115c5214ffb80be 0x290e5d584cd14b6) (w 0x25c2e7847911b9 0x130c006812f01a6 0x290e1fe84051486 0x296c2a185ab0879)) (q (w 0x290c04080231206 0x290e1fe83e3080a 0x1abc3388bc91e31 0x8ec0fa8c8e9ffb) (w 0x36647fe41f58472 0x296c0d5831b03ea 0x36dc3c0878b084e 0x240c1ea89ff1756))) (q (q (w 0x1ec022878318ee 0x290c00380470116 0x7d6202805f07fa 0x2bda521cabd1029) (w 0x27343f54af780ca 0x18442ed49cd8fe6 0x11fc23185b716a2 0x1b7a231c73f0df6)) (q (w 0xa7a207c40f0816 0x1baa36fc45308a2 0xd8422087090022 0x1d6437e8efd08fe) (w 0x143c386861f0c3a 0x34147f7401186e6 0x96412e8ef486c3 0x132212cc34f069a)))) (q (q (q (w 0xd3212ec4c71ab2 0x1140a44441911a 0x29620a4c2d10496 0x2e140e38aa90a4a) (w 0x204237dc2010406 0xb943fb4c8f9c12 0x3ccc4094d599012 0x2a6410389bc9c13)) (q (w 0x3bd63628780937b 0x312a11ac2550469 0x3e547944efd84da 0x3fbe3378aae9f2b) (w 0x15f27fec31f0341 0x26c27ffc3c3040a 0xd3a4d8c8a30606 0xc041848aab9556))) (q (q (w 0x582800c0751362 0x2c1e031841b160e 0x3a72801c2552001 0xc041e64e9d877e) (w 0x401612a89b102c2 0x38da6e0cdc10b41 0xefc43d4fef9fde 0x143425c83f0a00f)) (q (w 0x402e3a88716a013 0x403603a82550876 0x80c12381dd0431 0x3d861a08f60a01f) (w 0x228a808c6170f19 0xc4c082901383e2 0x102c1da501596ca 0x10cc210809c8817)))))) (q (q (q (q (q (w 0xc741e681608867 0x9545b29015020a 0x2c061a08b00879b 0x20ea5b2c549142d) (w 0x18c4be50158a1a 0x1b6e0bf86daa02f 0x75410782a9181d 0x2dd44be88ed12f6)) (q (w 0x93412a8682981f 0x1c8c3a685b4a033 0x3ac27e8bc88b6b 0x22fc6a58244a037) (w 0x190c561428d851a 0x185c41d4d4b852e 0x22c100824aa03b 0x2064770834ea03f))) (q (q (w 0x21ac12a881e9dc3 0x33a6674882aa043 0x25a676389691af9 0x408e68e8dad1099) (w 0x1362812c5a31dc1 0x1dc2813c139024e 0x40a640a87c51d62 0x32815c2030af1)) (q (w 0x184c42e502d912e 0x104a818c801205f 0x366480b441389aa 0x13560ad876f0fae) (w 0x1a441d7815f0f91 0x9943c050338da6 0x40de20a83f2a06b 0x110a81cc3970e55)))) (q (q (q (w 0x3444af88731bb6 0x28e452c8e8715f6 0x3340b9503b852e 0x2b5281ec09511e6) (w 0x5c256ac42517f2 0x2e72656c04f195a 0x1c331503f8382 0x12c4b98662a083)) (q (w 0x410e0e387808cc7 0x411620283db0805 0x21343eb897d0f85 0x73c7be8ad08faf) (w 0x14ee29d8560839f 0x1586418860f1051 0xdb4414c43f08fd 0x10844648ab095a3))) (q (q (w 0xbc41c08af50892 0x125c6bb8bd3001a 0x62c53548c98c96 0x1e2c51280df0f0e) (w 0x280457d836d0a7a 0x101c2178421080a 0xa5c1a98047009e 0x289406f8ada9efb)) (q (w 0x2bec3c5836d0a7a 0x101c2108a01080a 0x29f4813804d008a 0x191414b8f7d0636) (w 0x391c0e089fc9efb 0x33406a82dd05ae 0x33024fec00d052e 0x32e416f87871086))))) (q (q (q (q (w 0x71c494881b170a 0x206e5d6831d052e 0x269471485232075 0x88414b847b1036) (w 0x125240dca27175a 0x40ee1c0845501e2 0x40ec3c5881b0f31 0x19147be800d13fa)) (q (w 0x192c17888c90c96 0xd4c53e831a9037 0x206e40d878e86a7 0x32e471e8a3b05b9) (w 0x2eb45138221052e 0x2632464ce4701aa 0x28942a180210b56 0x27124c6c1cb070a))) (q (q (w 0x5dc00386870cb6 0x27f474a894093fb 0xa4512494182ee 0x1d1c6ec4e3d8056) (w 0x101c2ba87478a1e 0x846bb8403080a 0x38f46ee82df01f2 0x15d424e87469efb)) (q (w 0x11a420284070f16 0x6fc0e28023039e 0x25043c38f7d05ba 0x377416f82970f32) (w 0x192c2d3898d0a4a 0x1e3c40d8e3d0c8a 0x169e13486510f12 0x150c52d86050ac9)))) (q (q (q (w 0x18d45d645838b06 0x29642e68e2b098a 0x1c14b83cb0a4a 0x2ae432b43cb9bba) (w 0xc6c6dc8341067a 0x272474385751bb2 0x411420285830796 0x3e407980210806)) (q (w 0x240038297004e 0x40523a3ce3d1bba 0x1b4438388f5097e 0x5dc777843f0d92) (w 0x18044e287871c8e 0xcf432b886109b2 0x342408281a90d62 0xb7c2ba8dd90636))) (q (q (w 0x7143c081bf1bba 0xb7401189c90762 0x38aa25fce3d052e 0x159c25f85cd00b2) (w 0x411420283cb080e 0x71401181cb039e 0xa5c3a382dd037e 0x21820e7ce3d1bba)) (q (w 0xb744e281bf1a5e 0x19d43e644bf852e 0x260c7958ccd0db6 0xd2c36486cf1112) (w 0x40a4667878113e2 0x37c079814d0f02 0xc6c684831d097e 0x272429185751bb2)))))))) (q (q (q (q (q (q (q (w 0xb7c71e8009052e 0x72c2c1414d9bba 0x145c59f814d0796 0x10143da84070a36) (w 0x38f414b8403208a 0x73c3238e2b0c9a 0x8c7b3414d9bba 0x284c4d1874e839f)) (q (w 0x38ac30085e50c6a 0x1e221a5c2970b9a 0x169c13481cf029a 0x36041108896829b) (w 0x1c344808dbc8797 0x120438286fd0da6 0x195c31a8e47087e 0x29e225fc31d1aea))) (q (q (w 0x1e2c5e284bf1882 0x37c1a585251402 0x2e1455c821f0566 0x2f1228bcf03097f) (w 0x149450085171536 0x10141b6839d0696 0x8841038047009e 0xa5c1a98407061e)) (q (w 0x2dca1a5c21f170a 0x207c323881309ae 0x1eec40887a30c22 0x1f3c19f84be8a2f) (w 0x15fc3e0857b0c22 0x1b2444485a102be 0xdb402683af04aa 0x4e428b90330e72)))) (q (q (q (w 0x37c082821f024e 0x11412587810262 0x2e1416f82970636 0xd3444687c8897f) (w 0x10147338517097e 0x4c409c804d008a 0xd2c18d8105024e 0x87c18e8b8505be)) (q (w 0x37c14b8353080e 0x38dc211850c8697 0x302c216878118fa 0x101c1a7824d14a6) (w 0x1c3436480450096 0x1f0c26b850c8847 0x184447a87cf0c8e 0x302c3c044bf8da2))) (q (q (w 0xd3c71b824d0b07 0x1f2465187c1097e 0x399c211888902be 0x414203821f063a) (w 0x108e09c8131024e 0x5e4092842d0ecd 0x108c3dd87a30a2e 0x41409381310272)) (q (w 0x37c14b8353080e 0x14942468a5886a7 0x6a2211c40511c6 0x108c0e0853d1772) (w 0x884023804f080a 0xd2c1a98a271516 0x88451d434b843e 0x18d47154353944e))))) (q (q (q (q (w 0x2492211c2970b9a 0x108c29e81a91bca 0xd4c0268045080a 0xb7416b81df0572) (w 0xd2e14b821f0696 0x232415e860105f5 0xb5c0ef834b001a 0x2e121a9c29705ba)) (q (w 0x108e52c84231552 0x23740548fd702a5 0x3ccc3c740a98156 0x193467281630157) (w 0x2a455683670bde 0x25c11d86af0ce2 0x38a42ba88e300be 0x6ac0e087810416))) (q (q (w 0x294406f8b850df6 0x36040f880c901da 0x18d475683cb0352 0x232416080cd052e) (w 0xd4c8168423001a 0x10b404b40a98696 0x148c2ba88e3155a 0x1b2464c41538416)) (q (w 0x5dc7ab84bf9112 0x268c043805f00b6 0x195c1b3836902a6 0xb3c3008a1f0bde) (w 0x18d475680a905be 0x3b406483cb0582 0x344648d81019a 0x40b418e842314a2)))) (q (q (q (w 0x1e241a5835301be 0x169c14b8269029a 0x2a640238cac80b7 0x2a60068a27052e) (w 0x37ea064c3af0f29 0x69c687414d861e 0xd2e0e48b6282a7 0x24c1c183b70809)) (q (w 0x3e42238a1086a7 0x145e03a83cc8847 0xc622d3cc97075d 0x142a0fec33f03fa) (w 0x1d43a84601893a 0x1bee6a582d48ce3 0x1c1e1b3844718a9 0x3f523a3c3731051))) (q (q (w 0x85c21d474f86e6 0x23c07981749037 0xbcc37d48c9826a 0x225c0ba4901837e) (w 0x34d40a88a80924b 0x3a941a2845101fa 0x4ac75240fd8962 0x87e10f902c9283)) (q (w 0x71c6c083cb0415 0x2aa452c8525001a 0x1d408c43cb8962 0x3bc43cd411982f6) (w 0xf2c258821f061e 0x2e143c9860f0382 0x26362588ddd05ae 0x5c402b819710a5)))))) (q (q (q (q (q (w 0x3a1c265863d0152 0x2ee42e6821f0faa 0x88400580fc80af 0x9a45dc8a59008e) (w 0xf2c027898d0a4a 0x377410f830f170a 0x16a054c4b105ae 0x1e9c40887c10232)) (q (w 0x2a41a0863d0996 0x14942e6805704d2 0x11c0278781131a 0x7c418782010442) (w 0x6ac3c9860f0c36 0xf2c005821f01be 0x12c46ee8b8505ae 0x2cc218819a80af))) (q (q (w 0x14943b68afb015e 0x7740f081c11d62 0x346c0d488110f02 0x1f0419d8337067e) (w 0x4e402280411d4a 0x15c513894311f6 0x37c10f831d0796 0x12c46ee8b8505ae)) (q (w 0x1063c9861b05fa 0x1f044088c8f0881 0x2f2c18e8ea5066e 0x41417e894311f6) (w 0xb7c25f815e80af 0xc7419b8e670efe 0x1043c9860f0f36 0x2a41a089408153)))) (q (q (q (w 0x3604082805701e6 0x186c2588dd9144e 0x37c02082df0f26 0x2a6307879a80af) (w 0x19042d288e10b25 0x149407f8c0912e2 0x17945a782ed0416 0x1c02081a5034e)) (q (w 0x2ce25881cf1c7a 0x10416789a30415 0x2cc25881cf000e 0x15c07c830f1eaa) (w 0x2cc1348a128167 0x2ce7aa86430082 0x2cc4cf89a31349 0xb3c2588007039e))) (q (q (w 0x3c41ae40b38082 0x12c40598201001a 0x10c3b640fd80ae 0x204472181e503d6) (w 0x2f1470187c10352 0x66c07e8781134a 0x37c16f87930c36 0x88418780410572)) (q (w 0x87c1a0833700ae 0x10e32384b10166 0x3ce207ecf690b99 0x12c42e1863d1376) (w 0x1bf4241878a81ff 0x2b0440941198d92 0x35dc08c834d101e 0x132c0b884eb02ee))))) (q (q (q (q (w 0x3fc723843f1e72 0x34023804f01fa 0xcdc02180f701da 0xc3c18e80df05be) (w 0xae411081a905e6 0x12c402b80b3043e 0x1e4c307879b0082 0x376468489dc8087)) (q (w 0x69c32182fa80af 0x3d5402b804b0416 0x2e0c0208a2503be 0x2d3a059c4b10086) (w 0x7e40e381a90a4a 0x12c40218a2503be 0x15c0598f550082 0x10c51281df1eaa))) (q (q (w 0x10613484b10082 0x10e3fb861d102d 0x3efa020c0411c19 0x17c43c5849d1f76) (w 0x11447b6852480af 0x11342e740b398d6 0x2c844b540ed8bc6 0x3fe1ff812481fb)) (q (w 0x100a08ccfb70ec9 0x2974082837b1ff6 0x18743d641978992 0xd045b541df8f42) (w 0x11c730800c83c3 0xc6c71a81710c76 0x7840928135062a 0x1d9a105c1770c92)))) (q (q (q (w 0x7c3d187bb02f2 0x12c4323820a82f3 0x82e7aa8f391c1a 0x183c40f818310a5) (w 0x2c65c42cf9b86 0xf2e2ee85ca86bb 0x20b225fc0091ce1 0x25bc4f645938012)) (q (w 0x170e0058dae8b4b 0x2df23eaca7f1615 0x5ec58c482d8012 0x526188814891c3) (w 0x3f2331c0450cc5 0x4c44f240fd800e 0x250600589bc91f7 0x2c1a4b5c1832019))) (q (q (w 0x80c123496f84ae 0xaee2f882ba931b 0x198a4d1c17f1fb9 0x2c1aa4663800e) (w 0x2f607880bc86ab 0x379a47dc08911f5 0xea415049a58406 0x18c1298aaa8543)) (q (w 0x12541c38524937b 0x1e2c06f845118d6 0x82c2588ab702be 0x173c24b89ee938b) (w 0x1fb24f2c4511b9e 0x287c26449ed9d76 0x4c76849ef862a 0xdc70f8ae70bf6))))))) (q (q (q (q (q (q (w 0x1401b8bc89427 0x28ee35b800c800b 0x1652528c2531721 0x19480d4595845a) (w 0x24c7264a5386e6 0x218c30788709537 0x9ac323819c90c7 0xc6c700824919ee)) (q (w 0x2c047aa8315066e 0x5d401381711eaa 0x5d4020847b0202 0x18f42648f38866f) (w 0x5d419b80d10b9e 0xcde7aa83150962 0x23c79c89091321 0x8042588337012a))) (q (q (w 0x4d479c43378636 0x2f4219bc3371213 0x4d4531831b067e 0x3d5402083371e72) (w 0xb219bce0d08f6 0x19247aa4aab813e 0x2ae63218f54955b 0x4e43df4b078f32)) (q (w 0x7a40498dc68f7f 0x1ade1c286c30d6e 0xe7451780470631 0x4e40fe83c10996) (w 0x28be2628a9e83fb 0x293c3698105136d 0x2c2e66880eb0e0a 0x2974006802306e1)))) (q (q (q (w 0xe7c1b285a51cc2 0x12c42e885250a86 0x3c74319839f0752 0x12c47aa85e311ce) (w 0xdb46188fc68753 0x22cc5358547020a 0x191440c841115be 0x1ccc3db45e3893a)) (q (w 0x2c660208d048e67 0x2c8658385f1155a 0x1e043a686911d8d 0x3ac24e85e30bf6) (w 0x2c8a2f1c7e11026 0x17ec1a68399054a 0x9540ac86c90bf2 0x338c3458889049e))) (q (q (w 0x3ac03a8ec712f6 0x2ec2a38ff496d7 0x344bd8ce30a86 0x924617805f0712) (w 0x23ac0d481bd04d6 0x127441a89a30ede 0xfb42f882fd08f6 0x1a4459840bb81d6)) (q (w 0x17ec18e874d062a 0x1efc32280bb1226 0x14ac2d98b6b0f02 0x104432287ee8177) (w 0x2ec3f287e9116e 0x2ee2f8847b0bc6 0x127445b86451dd5 0x10459080bb0f86))))) (q (q (q (q (w 0x14942e98aad0416 0x173c2f285d10c8e 0xcdc7068b0707da 0x297205dc4b11eaa) (w 0x2ee05d836507da 0x2ea2f1c24f1645 0x3d5425885cf0c66 0x23ae47b86008177)) (q (w 0x268e3dd87c3069a 0x406a281c0eb0a05 0x284c5e44a5d86e6 0x1a4436087431427) (w 0x120c52787050dfa 0x2cc602087829643 0x22aa4b3c9670f01 0x2c845838f55093a))) (q (q (w 0x12c42d98b3101d6 0x2c1c70682fd0416 0x1f0a05dc0bb087e 0x2ec3bf4b219b22) (w 0x2ab40208d05066e 0x1e1a05dcb070be2 0x1b0c4434b31955a 0x1b6c13087811666)) (q (w 0x101c46e83a50ede 0x17c4f4883517f2 0x2ab4347820b1792 0x1043f280eb093a) (w 0xdf423d8b070be2 0x222436489b68db7 0x11341e0800d0db6 0x13ec26484cb1976)))) (q (q (q (w 0x38347308b310416 0x12c47aa86470d1e 0x17c4020849d155a 0x14b41ba46db960e) (w 0xdd4063848686eb 0x1acc233828b018f 0x19ac33086d50e7e 0xa9419581d30342)) (q (w 0x246c364834d06a2 0x1a2c444800f02b2 0x2a1c766800d0f52 0x41409c812b156e) (w 0x1f9434780eb0db6 0x82c2d980410c8e 0x2ab423d8f550c46 0x2cc405d85f105fa))) (q (q (w 0x3984583849f093a 0x2ec3c484b11c1a 0x10fc7f58b2a86eb 0x20943228b0b1056) (w 0x1043f18f070c8e 0x17c47068f550416 0xdd459880bb160e 0x17ec4588ab68db7)) (q (w 0x173c26485d3020a 0x82c2588b0b087e 0xdd45988b071c1a 0xdac20381969163) (w 0x174c1db8525116e 0x1b6c2e784c70ba2 0x1fbc7f584b101da 0x3d5432280411162)))))) (q (q (q (q (q (w 0x82c5988b0706ea 0x342038a2e832f 0x18d40fe88b7062a 0x320fec1e10ba6) (w 0x106c55a87631cc6 0x153c7f349b7880e 0xd442fe8327178e 0x1b4c37e8159069a)) (q (w 0x22ec38b870d0e1e 0x1734292852b136e 0x1e7c0cb843f03fa 0x82c02088b10fde) (w 0x2cc405d8b07155a 0x191436d8e6106ea 0x3d5470681e10962 0x1adc3348780832f))) (q (q (w 0x24e4189800d03e2 0x14ac18e83490656 0x9343df8a3a83fb 0x7f471b834f0f02) (w 0x7f633986d30fde 0x14943f58cb10b99 0x1c5c387815903fa 0x3a9c173820b0962)) (q (w 0x1fbc2f88e0d03c2 0x19140208b0705ca 0x15a400641fd9eaa 0x1d8c55a8985176e) (w 0x143c7e08407136e 0x65c17287ef03fa 0x82c020864501da 0x2cc4583847b1eaa)))) (q (q (q (w 0x383436d8e6106ea 0xb9445840ed8962 0x1fa20cbcb31160e 0x10407681970c8e) (w 0xc9c77640ed9eaa 0x42443e865904b2 0x5843b180e901c6 0x2f5c02f8bb702c6)) (q (w 0x130432e410990f6 0x1c5c36986910212 0x1fa43cf892b0c02 0x82c02084b10fc6) (w 0x2cc405d8b071c1a 0x3b427b84eb099e 0x1b0450941099eaa 0x334452787050d22))) (q (q (w 0x17ec2e985cf087e 0xbf410584b10b66 0x42417280eb1c1a 0x3be20cbcb071662) (w 0x2b9c2428037002a 0x1bf41a68bc9156e 0x1d0c36986910d82 0x12c42d981970e9a)) (q (w 0x3ac70682fd0416 0x2c1c598810905ca 0xdc00980c2832f 0x2adc70f8ae7064e) (w 0x1a44360834d1792 0x2da42e740138da6 0x17c082887b0982 0x82c2588bc9156e))))) (q (q (q (q (w 0x3d5449581091c1a 0xc06341fd81da 0x1cfc35984670516 0x68433586610daa) (w 0xd440e982a50656 0x1b2470f8ae7069a 0x3ac34588890d76 0x1c143a681fd05ca)) (q (w 0x127424f87a90026 0x82c25885b3032e 0x2ec70682fd0c46 0x3d5407684f709d6) (w 0x2c1c598810905ca 0x180400987168007 0xb9400188250f4a 0x133c27584f70212))) (q (q (w 0x12c42d98b3101da 0x383417e8f550416 0x1f72001c0bb160e 0x14b41a68013922a) (w 0x176c5de8327054e 0x1be439e843f16a2 0x1b6427285cf0d26 0x11ac1cb85d30d32)) (q (w 0x143c2fe85fb07a2 0x1c1438b874d0c02 0x188c10584b10b66 0x1edc05d84b51eaa) (w 0x2ab400187330f76 0x2c1c24e8041066e 0x1bdc757841c818f 0x3b941b18bc70cd6)))) (q (q (q (w 0x1f22076c4dd07a2 0x143c07684190c8a 0x1f72076c49d0c02 0x2ef4072852d1496) (w 0x118c21f83930906 0x174c33585cf0dce 0x5642fe85fb03b2 0x3b4386870f0dfa)) (q (w 0xbf47aa84b1064e 0x127405d87b71c1a 0xd341a882130d82 0x1ccc3dd80c70da6) (w 0xcdc5568b070006 0x1f0a05dc20b0082 0x7843ce80bb0c8e 0x383419b8f550006))) (q (q (w 0x191c78640039e72 0x11442ed846b0a16 0x174c33585cf0e7e 0x1d0c2fe85fb03b2) (w 0x3d5431185b30e1a 0xd4425880030f16 0x115479840bb8416 0x149463585d112da)) (q (w 0xb1411981b50a56 0x16cc34a86650d42 0x31e25880030f16 0x3b67aa86451e05) (w 0x1e0407680b30491 0x17c063825f04a2 0x58406f80e101ce 0x2ec444891102be))))))))) (q (q (q (q (q (q (q (q (w 0xc74193832b049a 0x1e2c105834d06a2 0x56c09f84b10006 0x142c5368ee88167) (w 0x3b5403586471e1a 0x1734228852511aa 0x39c02f85d30b9e 0x5842fd80df01c2)) (q (w 0x22240ac88f502be 0x2cc36486cd0da2 0xc3c58f550416 0x2f3470d40b38962) (w 0x2ee4e2815f01be 0x25b4489845117b9 0x1e2c10582fd0646 0x2c52063c4b10006))) (q (q (w 0x386c24a8139026e 0x1d34348815f01be 0x173c29285d30bf6 0x1f7c608845118d6) (w 0x1e2c10580c70166 0x2ce25880410006 0x31544e983bd1381 0x1244292837f185a)) (q (w 0x11446358dcf120e 0xc3c58f550486 0x125c79c80c78962 0x360c61f40b38166) (w 0x17c458c40ed8352 0x298c3bf4109868e 0x12540978b14832f 0x6d62288f871c36)))) (q (q (q (w 0x244c18e81971c19 0x31c2e784970ba6 0xc3c5820b08a2 0x2ce08480b30962) (w 0x3ce20cbc8771209 0x186c3d340b38166 0x3d544b68b010f5a 0x7661ff81de83a7)) (q (w 0xc740068a630266 0x6d448980f501de 0x173c29284970ba6 0x74c2288c6b018e) (w 0xc3c58f550416 0x320dac1090962 0x271427b8b970b4a 0x3d547918f1903be))) (q (q (w 0x104001878b08a2 0x2ec3cf41d38962 0x1a440e981e10f3a 0x125c2e985fb0e9a) (w 0x82c22880c70b9e 0x104001878b1eaa 0x2cc0da81090962 0x2ee1298fb48167)) (q (w 0x314a059c0b31e71 0x34144f2410991ba 0x344e2868b02b2 0xc543dd8139026e) (w 0x12c4001878b14c6 0x17c479c8aad0fc2 0x22f20dac0b30082 0x344e2868b1a0a))))) (q (q (q (q (w 0x26ec2d28b050f76 0x125c7aa81b50c7a 0x11442e785d3018e 0x1f8425880030f16) (w 0x1042f88f39155a 0x12ca059ce0d0166 0x31c12183a90c8e 0x11444738f170b9e)) (q (w 0x12c47aa80030f16 0x315a059c0b31e72 0x32741c080071eea 0x1002063cc8b190a) (w 0x38320dac87b17e6 0x114447385cf13de 0x1e2c05981051e72 0x2ce2588f550006))) (q (q (w 0x11fa0e9c3b11c89 0xa5c4b641fd84f2 0x6e43c040418082 0x84e1d0853a8417) (w 0x8ce1b9866d1991 0x9e602280491755 0x403a145cf3d0f1d 0x91a19bcc491396)) (q (w 0x18443fa43759bda 0x7a462543938fce 0x3af43c043a1987e 0xef630987f88753) (w 0x6a20fdc1fb0d89 0xa6c2e8441d9202 0x77455f446388aa 0x24005809888cf)))) (q (q (q (w 0x14ee6bc884689bb 0x2072061c2a30185 0x1ccc3e642a387d2 0x153e6ac87de87d3) (w 0x1fbc40c82e510d1 0x19763648f408bb7 0x21343b78dad15ed 0x1e1a332c7c3104a)) (q (w 0xecc332466d9a4a 0xece41d88251096 0x1d7a1dec3bd1061 0x19963dd87c904c2) (w 0x1a8625e84b915f9 0x1b4431488f51fe5 0x1ace130834f0eae 0x6e44a281e51709))) (q (q (w 0x1b56809857a8373 0x20aa36dce3f0f85 0x3a02373c7c900ea 0xb944ed46f78536) (w 0x132c65a84cc8df3 0x1094481871e8e7b 0x15f238fca47077e 0x2dda39fc57718ce)) (q (w 0x1e761e182071df6 0x1b7610c812d0db9 0x1f123d6cf3f1055 0x1fc2423c7eb01d6) (w 0x1fda3f8c7df0c32 0x30543fa484b9ee6 0x22ee6a287849163 0x40c245ec6431e91)))))) (q (q (q (q (q (w 0x219428f85230a5e 0x2064208880c8a5f 0x24061e28b5a91cf 0x24563b286130ef5) (w 0xf1424889c10991 0x25167d98451153a 0x1e863d086130f65 0x25bc12b857f0da9)) (q (w 0x2443c08d730302 0x3bcc00689150126 0x2ac446e805f1e5e 0x23fc52384050e3e) (w 0x34e442346d590ca 0x3184241847f19a2 0x3554417496f88fe 0x26162d08411104e))) (q (q (w 0x26de6c8892d16fd 0x401a462c8bd1189 0x3dc3bf49c18126 0x50a4e2c2df05ae) (w 0x37746bf4143872a 0x12746e7878a872b 0x95c6b449e5892e 0x1c4c749e980ce)) (q (w 0x20545fd881c93df 0x312c3c04a139032 0x28ee4b88780945f 0x292e408817f0ed9) (w 0x1d42527cdcb0f01 0x20644f8877502fe 0x2c0671e8388957f 0x7045c281ed0a85)))) (q (q (q (w 0x2c2e8078780960f 0x1f3458acc611e21 0x9542d04b198f92 0x100c0248bec9657) (w 0x142a598c8d3120a 0xd3c1a6850d0286 0x222434286c90e1a 0x720a1c3230d12)) (q (w 0x24695468593fe 0x307c0f986608d13 0xa1a0f9c2e105c6 0xa4405940e581ca) (w 0x75429842878962 0x19fc2d141db83b6 0x24a21cdc3990736 0x21ba33fc299019a))) (q (q (w 0x2b1c6d24b518a46 0x1e3c0c48786958f 0x2a1c3e14b5b8efa 0xac4f74b698fd2) (w 0x27be04a824b0cee 0x2dae1d18a7f06d5 0x2dde5d983a306d5 0x2df63a28a650ba1)) (q (w 0x2cd25c8c0930f01 0x1d141554bb388a2 0x1ec46d89f0976f 0x2eba46dc049008e) (w 0x2c741f385970ae2 0x10b421589f0975f 0x2ef61988f049773 0x15f25e2c3311889))))) (q (q (q (q (w 0x15232fc5770cbe 0xd40a0802f0cf2 0x294051839b07b2 0x26ac18b402f841e) (w 0xc04197876509ae 0x83c01787510ebe 0x143c28682a9063a 0x1b4c3118351069e)) (q (w 0x6c439b88f50d02 0x1ce43398239035a 0xbe283818b00be 0x20643ba817f0f91) (w 0x1567298786806b 0x2fc2051c3c3186d 0xdaa052c53f0c06 0x1e020a0cc351aba))) (q (q (w 0x38cc54041ad8d86 0x3c946f541b18242 0x1f62197c26902ee 0x36542268d3f1712) (w 0x3cc652439b86ce 0x12c40498a1c87b3 0xf6226bc3ed00b6 0x16c25843d9826a)) (q (w 0x38c4d4467987da 0x19cc348823502be 0x1ce403483270656 0x1f4c2d083cd0eae) (w 0x1dc4306877b1d9e 0x1e043b587770eba 0x7c418880bb0afe 0x1e0429385770afa)))) (q (q (q (w 0x2c32034c1050ace 0x16ac0108de31ad6 0xe145f48a5b1392 0x2ee1df8a9f0396) (w 0x7c54f840700d1 0x1a61df873d0256 0x17c80385f70879 0x1f3c32287c90cbe)) (q (w 0x1d7c3e582530c1a 0x2ec29387d500d2 0x19e41df8a9f080e 0x3f2413484d70f02) (w 0x1a61ec83ed00b6 0xa42be831105b9 0x272439e85270056 0xfb402d83bf0176))) (q (q (w 0x16c00484b10102 0x1a6004806907da 0x383a195c6050df5 0x1a603483ed00b6) (w 0x27f21eccabf0f91 0x292c3e0443d84d2 0x216c5f3884889af 0x1543bf45f79066)) (q (w 0x1060208e0e80ab 0xb6c16e81ed1745 0x19e620d86b28c0b 0x22f21dcc3b91521) (w 0x844d9468180d2 0xb644e484b08d67 0xfb445e805b1bc6 0x181c340838301f2))))))) (q (q (q (q (q (q (w 0x11a216cc681167e 0x1144258460781f2 0x1b0e805850a8d03 0x1cde18483011379) (w 0xc24802475d9362 0x1f0c3ff89b10613 0xc2441a4765909a 0x19d2184c6c31f7e)) (q (w 0x232c3e48d73005e 0x7c418487cd0f8a 0x1e0402f87db0eca 0x20244d887cc805f) (w 0x8dc35788f50c02 0x202439b87cc8613 0xc043dc46758ef2 0x19d424e8a350d86))) (q (q (w 0x1d743ff46758612 0x11a2361c7c30ede 0x16c706475d9766 0xeb23b5c3ed0962) (w 0x1b4c4e4834d05be 0x34fc19287170122 0x1f6426784f10a1a 0x3f247978f29089a)) (q (w 0x10845d5842300d2 0x10bc213843d0c8a 0x2a941df8a9f080e 0x108e32288fe875b) (w 0xfb41d68e0f00b6 0xa5c70643ad8ed6 0x2f8a213c4b10166 0x39d43c0442f84aa)))) (q (q (q (w 0x260c2d1842f049a 0x284221ec50f0e22 0x2284257846d01f2 0x2fa43b044af85b2) (w 0x12ba3b5c5470a92 0x1dac39844af8c8e 0x10f23b5c8c5075a 0x23143a4876b093a)) (q (w 0x1e2c7e483ad0e62 0xb646bb443d865e 0x2caa3b5c4af167e 0x1dd63c082091922) (w 0x27042028ad113a5 0x1bf44c187750126 0x1dac287870d0e22 0xcbc3c580071f92))) (q (q (w 0x12bc59f843d077e 0x1e023bac427080e 0x10a402f809107b2 0x1b821ecd0071382) (w 0x272460385c90126 0xdac1b680df14fe 0x10fc226847f0906 0x1c3437e83d913a6)) (q (w 0x1dac3ba850f0e2e 0x1e3c1df878b05b2 0x2cfc1978407087a 0x9a41d68427095e) (w 0x152e2a5864087b3 0x17c04887db0ce9 0x133c49590070852 0x163473a87810a96))))) (q (q (q (q (w 0x1e3c1ec8ea1130e 0xb64197843d077e 0x3f242038427075a 0x191c2578b3f0f16) (w 0x39e479a432f9e9a 0x2daa197c427065e 0x16c22e80bb0a4e 0x2cfc07c8a1118f6)) (q (w 0x241f6832f00d2 0x109452340bb884e 0x31ec02d845d0cae 0x1a407c83831422) (w 0xb64004826907da 0xf6607c875c865f 0x262c2678b2d0da9 0x1c7c0bf86c30cea))) (q (q (w 0x24543ed8d730f02 0x2040488093004a 0x3ca4004800700be 0x10f647f8e79077e) (w 0x27241c28ad50cad 0xf647e4878b087a 0x23fc13482d91e52 0x109c05d83ad065e)) (q (w 0x1134463865687b3 0xcbc79488ff07b2 0xeb416c82690176 0x3445c140bb884e) (w 0xa5c52c8e8701aa 0xcbe1f6805a85b3 0x15ec31d8ab1175d 0x81c09c848d088e)))) (q (q (q (w 0xefc4bb8ae516be 0xf666c0800c875b 0xf641878b550999 0x383c1df80bb075a) (w 0x321d6c32f0962 0xeb444b83d98176 0x383c25883ad126e 0x1e7462e43ad865e)) (q (w 0xf9c482808d0866 0x365418d863b045a 0x111c2bd8527062e 0x81c7b881390c12) (w 0x9a44bb8ae516be 0x4dc0a24433877e 0x40fc2934145801a 0x13b415d8f92887b))) (q (q (w 0x2e041a28fad151a 0x10f42bb87d50c7e 0x35c6ce81a91bb6 0x132c4c9800d08a6) (w 0x5140ff8269099a 0x383c1df83ad0866 0x2f3419784b10176 0x51605d832f1c1e)) (q (w 0x1c5c13089270f01 0x14246fe89710356 0x101c46e83a514b6 0x20dc5588a4710ce) (w 0xaec02f8bed06f6 0x24ac42790070746 0x30f426784ef1f2a 0x21b442583bf001a)))))) (q (q (q (q (q (w 0x9a42588f291c1e 0xcbe0a288bd0176 0x115c059856714ed 0xb5a1d6c32f0532) (w 0x115c2e783ad1ed6 0xa640598145117a 0x51479a432f865e 0x2ec006832f075b)) (q (w 0x1147b2873c865f 0xf0400590070746 0x2cac41b8ab28867 0x1e2c1b687810c8e) (w 0x27244b9857f10ce 0x1b1c203864511aa 0x132c55a804b008a 0x10cc4e9892b087e))) (q (q (w 0x3ca44258e9d0a4e 0x51445e82690962 0x36d2219c32f0782 0x18c08c443d87aa) (w 0x15c20388dd14e2 0x5ec3238ab51f32 0x219478b8f1903be 0x1143c0843d0086)) (q (w 0x113408281290096 0x3ecc26384cb0cc6 0x51445e82691526 0x19d43c540578782) (w 0x22c7b787810fb6 0x2ac461b805f00f6 0x62415d837b10f6 0x13dc27581df1f32)))) (q (q (q (w 0x219478b84ef1256 0x2ec13480b30086 0x133c1e08145117a 0x5ee197843300ae) (w 0x7c3b2802f0611 0x13dc27588db0b0a 0x1ec02f84cf117a 0x15ec04687810116)) (q (w 0x7e3c583c1008e 0x11fc29785f30c5d 0x1b2c37e88830eaa 0xd3c404880b0d92) (w 0xdb43d0832511c2 0x19d4797871f09da 0x35cc48a825302fe 0x10fc3c5857f003e))) (q (q (w 0x1e042668e1b0af6 0x23402280470f0e 0x22f402f807b0116 0x3a7429184cf0782) (w 0x36d42618a08805f 0x148c0178d950802 0x9a402b817b1d3a 0x10cc19783c1028a)) (q (w 0x27cc243402f875a 0x344066818482f7 0xbc1d683d90313 0x1e1c600801e8613) (w 0x148c49590070746 0x1cdc607401f9d3a 0x94c6b9817f14a2 0x245402f808b0f0e))))) (q (q (q (q (w 0x3cb476f8db50f02 0x3a7429180330ace 0x94e5b98f2e8067 0x41453e84071206) (w 0x27fc4808d731cce 0x133c00f803301ee 0x37c0a2826900ae 0xc241d683bf005e)) (q (w 0xefc7128a00803f 0x10fc0bd8b2a8067 0x1e041b689d310ce 0x401c20386450afe) (w 0x29f436386631392 0xcc3c5873d008a 0x7c794884b0a4e 0xefc0c483091d3a))) (q (q (w 0xbc06f814504d2 0x296c1fe401f875a 0x13ac7cc82bb06f6 0x3c5c43280571256) (w 0x254c1688145117a 0xa641d680bb005e 0x3400f84b10166 0x7c25880b30532)) (q (w 0x234644401f8176 0xf9c2d8402f800e 0x99c122403387c6 0x30ca02bc1c503f2) (w 0x288205dc2ab18ba 0x28320a2c24d04aa 0x13418b417b834a 0x6264ac83d50c72)))) (q (q (q (w 0x406a184ca9d0f15 0x1502192c36d00be 0x72464e82490b5a 0x13243198adc865f) (w 0x21bc22b8a410b96 0x5dc0b78124875b 0xf9e69b8a9c87b3 0x3962219c027194d)) (q (w 0xb6a21ecc9d0392 0x369222ec1cb158e 0x283a0f6c54103da 0x237c24a44af95ae) (w 0x127418444c388aa 0xc441254309892e 0x23c0e2817505ba 0xebc47b8d908a5f))) (q (q (w 0x16167cd85788a97 0x1de08e807702d9 0x5b663b848d18c5 0x362c47d82011849) (w 0x1dcc13088168be7 0x18be822836a8c13 0x18ba03bc18d00ed 0x274410c462f8702)) (q (w 0x46a177c2ef1432 0x654732411b8322 0x19d61478e868cc7 0x24d41ba8bc50a4d) (w 0x9c6101898d04e2 0x37621bac6ed1995 0x34a400646c38682 0x372a363cb271cee)))))))) (q (q (q (q (q (q (q (w 0x1b2e10185851bda 0x1b5625881851c1d 0x39e2376c49d19b5 0x3a74709471f880e) (w 0x1d5627b8dd08e6f 0x1d761b9849d0909 0x13241d884cf15c1 0x3b9c2634765899a)) (q (w 0x2bf444483b10e1a 0x1dae3b2810502c2 0x1ad21e9c3d31185 0x8410c411d823a) (w 0x11f41f94775804e 0x12c46198f2888fb 0x1e7615889288eef 0xaea3d0c1c71739))) (q (q (w 0xed23e5c1c5038e 0x1ba41bb8b3b0002 0x85c34c8b8d0d26 0x143453684a109c2) (w 0x1d644c188f50a1e 0x104436486cf0da2 0x7c7f88184842f 0x321bbce0f0962)) (q (w 0x7742a143b59aa2 0x107c5ec41dd83d2 0x7246eb441f941e 0xc4c1138d3c89c3) (w 0x1a4e0e382451be6 0x35321bac375206d 0x10de6f98437051e 0x1e02002c00502bd)))) (q (q (q (w 0x191c3cd46e9847e 0x122456b8fe28fa7 0x1f563c48a0f17b2 0x13e479c8b371f65) (w 0x1e4c05487890952 0x1e2421287d50962 0x191c56140a9894a 0x13e47d88fe289f3)) (q (w 0x2a605483ed0952 0x3e146038489168d 0x129425484ab0c46 0x3d4c3e986510152) (w 0x373479c40a98fa6 0x11bc2e744a98f2e 0x1e847bb44ab88f2 0x2541ba878889f3))) (q (q (w 0x1e646c2854900be 0x13e43c8864d0a5e 0x1f441b6875b04c2 0x1e0c07b84931292) (w 0x1e1c32887950152 0x147c3658f5289f3 0x2a4249836d157a 0x13e476087870c5a)) (q (w 0x1e6c32687990a92 0x13e632887950c8e 0x3d43eac1310be5 0xaac3c947db933a) (w 0x3406b812d0c1e 0x98427c87911716 0x12444a487d10eb6 0x2a4323879b0fb6))))) (q (q (q (q (w 0x13e63c386510f2a 0x19c81b861b00a5 0xdb41c18789082a 0x1e54249878704aa) (w 0x1e04054878d0ca2 0x47c3be813509f2 0x186e4ce812d001a 0x383c1df84eb1a69)) (q (w 0x1e5c306879b0962 0x5d400489bf0136 0x13e44ce80a10c36 0x344c00640a18152) (w 0x2a430d81750142 0x2c9c5df40a1933a 0x286050875b032a 0x1aac18d86bb1e11))) (q (q (w 0x1e0c3c881af0472 0x27fc1ea8f388c37 0x3dc30d87db96e2 0x17c024804701be) (w 0x1e0412a817102de 0x19443ca878709f2 0x186e05081310016 0xc5c3c8831d1eb9)) (q (w 0x9543c187870fb6 0x2be23edc1770f0e 0x10543ed867b0dea 0x5ac04580470f12) (w 0x1e1c12a805f0092 0x5ae0bb81310016 0x309c18b822b14f1 0xf0c79c405180a2)))) (q (q (q (w 0x15b4029422b8782 0x19c1f88dc10e6a 0xec41158789082a 0x1e543c3825500a2) (w 0x12c2028c77d0ca2 0x1441038f391c06 0x1d6c30d819102d6 0x1e040508131145a)) (q (w 0x19443ca80a909f2 0x14e6ca878880a3 0x19e3c286130fa5 0x25643cb405180a2) (w 0x5ae80187888143 0x3cd47a484eb1289 0x13e67a680a91c1a 0x80c6e98dfb176d))) (q (q (w 0xd3c3c98781049a 0x2224364860f1c6e 0x13b406f8e6702be 0x2a46e78451147a) (w 0x1dfc3c386510f2a 0x1e6c66f84f900a2 0x186e3ba87808adb 0x337a2b6c56d1585)) (q (w 0x1efc006473589da 0xa5e6e78bd3052e 0x350c57182ab0b85 0x1e244b48781052e) (w 0xdb41bc80df0762 0x114451e8a1513fe 0x399c086878d120e 0x13e4028877f0efa)))))) (q (q (q (q (q (w 0x2b0c39a80a9020a 0x1cd43be40518ada 0x1e1c3cd8051065a 0x25143c940518c8e) (w 0x1e6c3078ac319be 0x14605480510c8e 0x1cb436b40a98caa 0x340c3cb410d80ca)) (q (w 0x13442698698852f 0x1de654807689f3 0x5dc79a89af19bd 0xd1c5ad878f1086) (w 0x170e6a487808adb 0x2122b6c4b50ad9 0x2d6c2b6878d0242 0x62c3c78843068e))) (q (q (w 0x1a666d1800c810b 0x1a643cb8b7d1e91 0xffc3cd80850c1a 0x1dc0d8800d01a2) (w 0x5dc0b7818b1e76 0x2d6c3c788430242 0x1b1c2b6878d068e 0xd1c0c5884316b6)) (q (w 0xd0a03bc78f02ee 0x31ac3cb408589ee 0xd0e0a089448317 0x5dc13a82f706bd) (w 0x2bb47a4427584d2 0x11d46a142b7856e 0x17a42f78451172e 0x1924134864f056e)))) (q (q (q (w 0x1dc3c381770d8e 0x193c15b85ee85ef 0x1e1c32482f709e2 0xa447a442b780ee) (w 0x192456184510b9e 0xbde03b8787056e 0x13c65cb8d5b1171 0xd7405b8bb301f5)) (q (w 0x13c427a8a0710ee 0x2b0c22885cf15c6 0x9d413b835f03d6 0x192413482f70c9e) (w 0x1e1c0bb86c70efe 0x3d6415b878f00ee 0x2de03b87870c92 0x12404289ff1585))) (q (q (w 0x3e44090800d007e 0x2dc6cc81b112ba 0x2160bb80770f0e 0x321c593895d0019) (w 0x5dc0428f3d030e 0x1943f140858f1e 0x19441740b78ec6 0x28ac4be42758ef2)) (q (w 0x28dc0b3850a84ef 0x3ac03187d682cf 0xade3f48cb70ede 0x21ac42e82571c2d) (w 0x2a43c542f780c6 0x13d627584c889e3 0x1e5a215c42b0801 0x147c2e0856d8ba2))))) (q (q (q (q (w 0x3ac27845c1887e 0x1960328f968ba3 0x1ad22f4c92f0f01 0x10544f446998266) (w 0x1b1e48b86d6882b 0x1b5e61389dd062d 0x80c613900f11b1 0x2cc3a284b08e6b)) (q (w 0x1e5a258c00b0012 0x1a243cb477997be 0x18d631a89a68d13 0x21bc2e68afb17c2) (w 0x183c40b47db8536 0xaac3c04833903e 0x366c3078854906f 0x1e1a421c56106e6))) (q (q (w 0x15143c0484b80ee 0x219e5218818909f 0x179e5a385e71f1d 0x131a436c2671b75) (w 0x21de1e08ab51626 0x9f41bc8c1701f9 0xf0443b8a151206 0x21de7ec878884fb)) (q (w 0x1e5a228c4510f2d 0xa443cb428f851e 0xa4e14987968523 0x1e5a2f2c5e50f2d) (w 0x172c3cb45cd8b9a 0x173e2e787968b97 0x17b2291c5230f2d 0x1d143cb45ed8b66)))) (q (q (q (w 0x14a62d985288e8b 0x1e5a2e2c5c50f2d 0x16cc14f45c98b92 0x17762ee8796853f) (w 0x1e5a02cc0590f2d 0x11343cb44498892 0x113e2278796889b 0x117a22dc5b308b5)) (q (w 0x115c3cb445f8b66 0x115622a879688af 0x1e5a2e3c5c70f2d 0xa643cb429b8536) (w 0x22e64ff87968533 0x149a461c5b313cd 0x29043cb45278b66 0x236656e879691ab))) (q (q (w 0x1e5a38ac7150f2d 0x28943cb48db9516 0x238653b879691bf 0x1e5a47bcb470f2d) (w 0x2d0c3cb49019696 0x229e4538796920b 0x1e5a483ca3f0f2d 0x2f543cb492795f6)) (q (w 0x24be5a487969253 0x1e5a49acb090f2d 0x2f5c3cb49379762 0x25662d98b7a92a7) (w 0x1e5a4aecc070f2d 0x30043cb49699856 0x25de5cb879692e3 0x1e5a4becc710f2d))))))) (w 0x2a543cb498798da 0x1327 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15704932439),(2,389297983337219435691833900675521799405574),(8,18943588268311194510422012578471608343),(9,11843354666614263267366),(11,124836680667673518697349151),(14,1094496220117393614),(15,1695927),(23,8486434621845811880075),(25,1085495068377850032),(26,8855301933380123099169),(28,6125438744705404038538038238920710),(32,15705260215),(33,128655746875456),(40,15101255872),(41,1058466319291236430),(42,105563720646689),(43,8892172917275381571719),(44,1139545409791606890),(45,133603213631566),(50,100949475365900790123454481),(51,1843386),(52,963884132261617799),(59,15032918049),(66,123160000913441),(78,927837191354318991),(79,117659959279767),(80,1062978720179241074),(81,1058459725174530187),(82,1080990919330308294),(83,9150666050926625734753),(84,1843415),(85,123158187483167),(88,7932924208295196278922),(89,1917106),(90,8043645209531005018145),(91,7600878292668978028559),(93,623992811276126011666770133146),(94,8486470661088258408595),(95,1589895470011703334),(96,56831271426894235342291427456484769871),(97,34456525938062699905761286),(99,69823804979456633566838958),(100,11806997106822568337440),(114,11437373171306787553299),(118,8523413674537390538894),(126,7674777888649368551563),(127,626465367804920604102992543777),(129,8929066404873044705419),(131,1841989291971141638),(132,968390482009923719),(134,6775032974612055878588697816588305),(139,990912328638914707),(140,128655343878160),(141,1013410532143898771),(142,788217906391654539),(146,1008911880251736097),(157,8265069192108837552161),(160,1094503917571219660),(161,710606902395427608525661249562),(162,765690009562390577),(164,6899906540717217112215),(166,8080525187430506422427),(169,9335142475223409205418),(171,66498484158208914712928410),(172,3449209),(179,871575679870109442291643645984),(181,62263848967080475382513695),(182,40379986168199147558125788063388024966),(188,864778000343892001),(189,1080969475833340048),(194,1058466323049865370),(195,85771571437601),(196,76473524266718036718076043),(197,1017933926738837618),(199,106115422740637),(203,8523391176882903441610),(204,66498041368780108440174737),(208,222104838832168),(214,1044962120431624238),(216,986376289995956359),(218,1067469673812541582),(220,8966176068551893704873),(231,1094477526070321287),(233,1504317188130594886),(235,4612122915974116999197),(236,76473192153255570968887324),(237,1612345298024603689),(238,127006882013353),(239,128655343976476),(240,1139531114798792861),(246,9150666051479267647654),(249,960732746783178471124440047654),(250,4929197528786737898674918973161646),(253,71032878224385271357874344),(254,12618608822715979284559),(261,100616656707630),(262,8633913992245169733770),(265,131957033328807),(266,1139528365683449910),(267,436943164614871021813846915700792884461597),(268,1058448728514674830),(270,11142297321521979711530),(271,8965964399369407094918),(273,19647258394225192691089440),(277,13893197963),(279,8744666513181148037259),(281,31435871731116696058249230),(282,11142342363015744405542),(289,1139544310817661106),(297,5111721873476265970493245769334806),(300,117277610963797497126060049),(302,66499000698567076326113426),(308,1581239),(312,76170997641370311213834382),(314,9150512881256066441231),(315,569469042572393745457619320846),(316,986403230782185611),(317,1080969475564880016),(318,1013430327111704715),(323,15705006261),(325,123155906789409),(326,72844680538322124993282214),(327,100617462112370),(328,102816485367922),(329,99517816004722),(331,1058472919313989746),(332,100617327632498),(333,102816350888050),(335,819754100241612915),(336,41210976806738123073608841993915646098),(337,9150593972440189042721),(341,1058448728716075162),(342,931043344219167655751412547668),(345,103916131229862),(347,2676402520823317751747073096962196836840636447),(349,1035928528602734689),(358,102266997989527),(359,9298212978620606193695),(364,8966135553199758074039),(373,1058470171944280203),(375,71031291808897981603897498),(376,1117019163707097185),(378,136352328261814),(379,41875550215019623198408184581956222993),(380,8929070911221921120426),(388,945830146903646297),(402,60149335686491133622616095),(404,11806479223652350337056),(405,1121524412870746278),(407,1085494518957334663),(409,106115422871725),(411,71032730812578761746538665),(417,73450914551755840752902348),(421,1040455772226838663),(425,8080642292017880490119),(426,8966104026350548803723),(427,1058442681200550027),(428,132504104607790),(429,58035339135439730027274273),(430,134156727279763),(432,41210408780411560557331122427602919438),(433,216059672625224),(439,3579060206902842753046),(440,977397681265098894),(442,34155991682703462462791694),(443,1089984921358196890),(457,138553096323126),(458,73450729886136926427529366),(461,4929207431702367910972120286478471),(462,986402131404865678),(464,1040455770481967273),(465,1058466323519627465),(467,279805884750227058271423963150),(468,842268247806033966),(470,1117026313419055251),(471,11806425149669892284448),(473,39881586512057762335782982190780121114),(474,8670960626968571297926),(476,71032730763038616022532234),(478,138552291049550),(485,1139547611231699154),(486,463043376060961994285355622414),(487,13245271208861257801798),(489,37480722275687667310362664),(490,1094503917571096746),(492,8265006121922577219617),(494,995415378242396298),(495,129207784546474),(496,7600878300365559554063),(499,76171477315281166639186055),(500,9150449851754554531870),(507,1085487920612253835),(511,1139531116342124698),(517,817074581993870206836018864138),(519,1837530776011939919),(521,37782879903088132489469969),(522,34155954825249060334985233),(523,8043645193034236928064),(526,9187320822455069933703),(527,8670983143871089336518),(528,132505379938511),(529,16175022266),(530,123709286916303),(531,1917111),(533,1085491219147604110),(535,279805884528870633537433624608),(536,123709286916241),(537,127008760848519),(538,96768768532615),(539,8966203114338980913327),(540,1080987069898670224),(541,12987016787981905813536),(542,9150666051479267565703),(544,19647258430245742634549270),(545,616567590146571189319584022696),(546,1013397337870090382),(548,118211795902578),(549,995413729444282515),(550,120410819158130),(551,117112149532786),(552,120410953375858),(554,118211661160562),(555,120410684416114),(557,963886882650996851),(558,74962256293718160435232903),(559,981902380672106611),(561,1094498968694907027),(563,100617193595030),(564,968387729405624455),(568,85766269542459),(574,100948589850123809736286222),(596,1099006967107215474),(597,133605495578802),(598,136903762043084),(599,8670983144970735247570),(600,15705006227),(603,990912328437907595),(607,8486470650642897944723),(609,8966158069546546806931),(618,4543690597877144389958563132596246),(619,8043645194136902647841),(620,1135030266030686301),(621,1824026575072108616),(622,927828394523099279),(623,1040455772965273639),(624,8671010148973494280327),(626,37480131907821365445066780),(632,1843286),(634,1139534415481421978),(636,1747449987975569480),(637,1139531116141191322),(638,1292580927314640918),(640,57124143269711187126960142),(641,103366957998188231465033759),(648,68010157995616555272192150),(649,968374537145409671),(650,3023159),(651,463043376061025054576750100511),(657,129208120270962),(659,15436898419),(660,15705333875),(663,6899906538517120073863),(665,108202698242195238399959087),(667,1094502817254269082),(669,9298212975317508284491),(674,1040455772025577647),(677,279803768576604373966018437152),(678,96720965439677298989531168),(679,9150449853955188408377),(687,9150666052579047956630),(688,138554170261582),(689,6973693518111768363158),(692,7822356349788487794823),(694,124258908258418),(704,13577366650333239574576),(705,96767426256942),(706,9298240006267967348906),(711,71032730754029767500349595),(713,8486344547653704138899),(714,1135037413930401981),(722,1053963273782313099),(723,279794095989347741577211330592),(724,1135036313881682090),(727,1085481321395085451),(730,130568453148416927244681254),(736,97863179329587),(737,765704855117422638),(738,134705409581170),(739,134704335839346),(740,124808731189362),(741,134155586912370),(742,134155586650226),(743,134154512908402),(744,123698749366295),(749,9150666030035837517881),(750,139104933027954),(751,1121529913046376658),(752,1121529913046163637),(753,277330306866150151540777033775),(754,139104664068210),(755,76171477315286115515252917),(756,869293696008683566),(757,136355885244595),(758,1135041810500321395),(761,56523739143566725542404230),(762,1020099166546597742856454406176),(763,871584749544235018415329902624),(768,12987052816778924843040),(770,8597025012095827361942),(771,968387731620216967),(772,8633940996796946661425),(778,8486367051903113371681),(781,1058448726903808046),(784,15053101673180065120314),(789,37783396393906147640672288),(790,888878731603387024313852297264),(791,8523364152535823220878),(792,9150688574425945243852),(794,136355885252797),(812,213856219643910),(813,100615985488010),(814,15201234115009588887584),(815,581900130225930512271197724686),(816,213308745809960),(817,1013406134097363089),(818,8855301933380122583070),(819,222652312666118),(820,6125540257300004097690147737665578),(821,224853617901608),(822,131954280636463),(823,3023169),(824,130869134851607621483626527),(825,3547439),(826,73450582451812417874075794),(827,8486322025257252274310),(828,37783101264002722077868049),(829,1072111387911702669827462397966),(830,932341891634348167),(831,8966158051953823932563),(832,128657559052499),(833,96768164479022),(834,8966113033551817031834),(835,1008911880251637793),(836,8486470661086043594866),(839,9150593972441799458873),(840,3547423),(841,8523238035801391882410),(842,216057524879400),(843,2072696),(844,986384536400289931),(845,3186983),(846,990912328437547147),(847,3186987),(848,28110882973792946496987150),(850,1085496717980950733),(852,12987471686730588627024),(854,3481903),(856,9335147005211651268781),(857,114363102060679),(858,788217906391629963),(859,9150666051477992497287),(860,2892087),(861,3449143),(862,1400676665629884454),(864,3547447),(865,9335146978823103660189),(866,8486322025807343861928),(867,195611150781955346336275677201),(869,9298240006267967332527),(873,3547457),(874,133055001518234),(875,1139513521471815834),(876,222656742391880),(877,8265069173412978876431),(878,581891969423525057927769604234),(879,8080642294215360282803),(880,8486326530506415587471),(882,103915929870504),(883,8855364983772758269967),(884,97317987409966),(886,106390084357094681826557981),(888,3481935),(889,3514703),(891,1099011914439549075),(892,36572404390318332344270870),(893,1121499123901980838),(894,3383639),(895,986391685037818015),(897,3514711),(899,1139531116678127770),(900,827043686533867342118183862342),(901,11806208973589243494429),(905,3023201),(906,8670811986191574941810),(909,1040455771018895529),(910,3449191),(911,1058466322847948881),(917,36271648864101102483046444),(918,100953275899579284265820174),(920,131956026589296),(921,7084369466306188484638),(922,1058448728514576526),(923,8670987648569691291822),(926,8929210537655118545042),(927,1058470170803470504),(928,963870385950048399),(930,842271545871089778),(931,12618523262569463603279),(932,123159933567072),(935,4462672361673624434188937089769486),(936,130868618266211813188427790),(937,9003105611335123452051),(938,1139531115805499549),(939,34156139261156903793066016),(940,3383631),(942,103367622153040725921095702),(944,126458468450406),(946,542281211494560396289652293646),(949,542281209391555010140188172302),(954,1058448728514551943),(955,1135040159622226074),(956,842266599142613106),(974,8523229028602338467990),(976,8523238035801190350995),(982,8855473096552094556231),(986,1013423728900579470),(991,986391134678147211),(997,824254950284402785),(1000,1013406134097330321),(1001,1843324),(1002,6899870500923471126662),(1003,326708294157513406181957256344753058005006),(1004,1058466873409683663),(1005,1117026313418793107),(1006,11437526296992653131814),(1010,9150593984536427307062),(1016,133053390700598),(1021,8265105217604838694970),(1025,15704998013),(1027,9335169515515353694236),(1037,33618462758565869366754145803688131229328651911200),(1041,119860593377358),(1044,1540347076943732806),(1046,8486326528306452881555),(1049,138554170146880),(1050,9150666047630171045977),(1051,1058448728715903022),(1054,138553901924454),(1055,67706930236360894685855894),(1057,9298212981920081043527),(1059,8486322015906839584791),(1061,15033958433),(1063,1040455772025577518),(1068,71031291808897980798419078),(1072,981871590655615111),(1073,138555110015096),(1074,16913350842),(1075,886437612163876186140134916160),(1078,1085496714558021798),(1079,133605830647955),(1081,1135043461982617785),(1082,12322934001327489499206),(1083,113260301246479),(1084,118211527385238),(1085,113813011112078),(1086,11806461178465904492561),(1087,299615645461891771489036132384),(1088,1135036313881665675),(1089,3383655),(1090,2941249),(1091,9150621011627119288416),(1092,3383583),(1093,2629919),(1094,1445673074652561430),(1095,1117024664621293736),(1096,1062978716488294539),(1097,126451958292585),(1098,9150666051479267770566),(1099,103366643605651),(1100,1058448728246075526),(1101,37480722275694266527842348),(1102,1950094376537817120),(1103,1292568830941724704),(1104,1117015867454554321),(1105,14508844018487257410519054),(1106,1117024664621293735),(1107,1058473471284658290),(1108,100949475365906288218857486),(1109,2072672),(1110,3383599),(1111,2892063),(1112,138550948839478),(1113,29319698112917294823981078),(1114,36574286124867380446691360),(1115,36574286124865180886564896),(1116,986406529451376754),(1117,138551351525440),(1118,2039994),(1119,1085468127255675049),(1120,279803768576604364068803043350),(1121,1103499570611110003),(1122,14631256184),(1123,8670983144970466771151),(1124,8080516178032161185927),(1125,8855148803293056737310),(1126,3481959),(1127,2064499),(1128,1040455768535589002),(1129,972895730972352647),(1130,1017933926604423282),(1131,8154325639884241059904),(1132,9298276030116244635762),(1133,8670811988389457387634),(1134,116562259992721),(1135,842273746773524594),(1136,9334998371030180708458),(1137,8486466158039661658246),(1138,1044962122311065646),(1139,8855365002463449587776),(1140,1139543212648317130),(1141,11843354684208932642848),(1142,19647258394216945615552526),(1143,842269349062525062),(1144,1139513522008596634),(1145,932341340871843994),(1146,3514721),(1147,76171477279255118197964914),(1148,1292586425543950368),(1149,842272098110136459),(1150,102814874558598),(1151,16913219770),(1152,1139534964968824946),(1153,1013431426891784399),(1154,8892389116448459006066),(1155,124259646742642),(1156,128655411110043),(1157,34154552733070276633559054),(1158,968387731083485319),(1159,986375739971616902),(1160,3383607),(1161,36574286084320138514333728),(1162,138550948528144),(1163,1292563332980850710),(1164,195611453197918226425913270294),(1165,3449175),(1166,2810143),(1167,26599578080260235488083990),(1168,3088727),(1169,2547999),(1170,6936818032266620067982),(1171,124259109585010),(1172,1121520566459342962),(1173,139103053766856),(1174,2892119),(1175,1062978720179503218),(1176,7121294495597676847276),(1177,932347937941610635),(1178,9003029041347177382002),(1179,69520134538887693346340978),(1180,103366643826827),(1181,599232802376341099175820443793),(1182,1589806406616612896),(1183,986391133402873998),(1184,73148682898672905106964619),(1185,102815008776326),(1186,8966176086696251818199),(1187,788217356300238987),(1188,842269348257251467),(1189,1062978718233223343),(1190,932341340804694166),(1191,98416693690502),(1192,102816619585650),(1193,986399381619105906),(1194,1139547611231699122),(1195,842273747645841542),(1196,8670983144970533838963),(1197,19647258394225192422604814),(1198,74962256311735308865028210),(1199,116010826260627),(1200,34155733468823776722681870),(1201,34155733468823776454246414),(1202,1094503917571162290),(1203,1085494517078237230),(1204,124259378307186),(1205,34155733486838174628306975),(1206,15705260218),(1207,846820507706706249576388157522),(1208,8080646800015688802418),(1209,1040432130981970062),(1210,1135007723425087518),(1211,990912325082046578),(1212,13208413754460270542886),(1213,19647110820264355939139598),(1214,68312389450507019835555954),(1215,8486340030308973068315),(1216,76170591763467142023053466),(1217,3481969),(1218,911198830801286066893874798640),(1219,1017933926738862194),(1220,1135039063399211180),(1221,1080987070167130256),(1222,1058448728581857422),(1223,8634058125027579117706),(1224,8634062630277010899082),(1225,76171182131349938308202610),(1226,932332543839166602),(1227,8486484158686758821927),(1228,968387732895285383),(1229,968361341193633926),(1230,118208171532426),(1231,102816753819802),(1232,101716906614955),(1233,37222278495847171376844260680000602142),(1234,76170997623352613364146330),(1235,1135043461982617789),(1238,113810124955694),(1240,160950038534037874867708354574),(1242,138552827338838),(1243,279805582297415733729571758112),(1244,136343804387383),(1245,990912328639144095),(1249,13208332681418425950255),(1250,968374537144442910),(1251,129207784136843),(1252,1058466322848465038),(1253,129207784038539),(1254,931005871429744064899861381174),(1255,9335137998015013806255),(1257,1139531116342493384),(1258,986406529451647123),(1259,8080642289267893158022),(1260,8634062628074900676755),(1261,19647258430258388293386262),(1263,139100906021032),(1264,990912328639144083),(1265,103915594293390),(1266,8966103982366392066137),(1269,986391134678106271),(1270,138554170064950),(1271,579425459663898571157869510815),(1272,1080969473349263407),(1274,9298276039463032750258),(1275,8486470663288824971407),(1276,8486470663288824971398),(1277,8486466157489234174016),(1280,1040449725315760270),(1281,1013431426891849943),(1282,118211594215559),(1283,995413729243398294),(1284,995413729243439254),(1285,968388282987135177),(1287,123709622509772),(1289,911198831170329078187952701488),(1290,123709890977992),(1291,31435871654542306642878486),(1292,1058442130840871051),(1293,16175153338),(1295,136355885326525),(1296,96768432914478),(1297,1042418959786412277015595376678),(1299,1094477526070542490),(1300,869297544030929050),(1301,126447528566823),(1302,1013397337668722827),(1303,1040428282355720238),(1304,963886330949066886),(1305,977398780709625990),(1306,29319845722916825407553568),(1308,1099011914909311159),(1309,1044962120432017454),(1310,1094495120471548054),(1314,792729753094414482),(1315,1058466322915647686),(1316,118211594494102),(1318,1292581477406097430),(1319,1058449279075876910),(1321,255041945254986797511415685137),(1322,623996742166760796359484498067),(1323,120410617782426),(1325,127007620407462),(1326,255041945254986797511415685134),(1327,16926990841650492131688462),(1328,11806479192865420607517),(1329,986391685037965471),(1330,71032767710572707816292511),(1331,34155733486843123370377230),(1332,1544788004408262688),(1333,29319698144468883111936022),(1334,12987052816778052313120),(1335,13577312604388730871887),(1336,29319698112917294823981070),(1337,86871888756769),(1338,1040449725517127830),(1340,1013413832088191132),(1341,62871780463815627778539664),(1342,114363102093451),(1343,1139539913509396685),(1344,986376289995956366),(1345,29319698112943136233275424),(1346,102815746965565),(1347,26296202859679909463449626),(1348,26599578080272879938953242),(1350,1085494518957400233),(1351,1040455772629491847),(1352,8670987639222433071242),(1355,56221766037669437796352171),(1356,1058448728715944075),(1357,932341891634372743),(1360,968389382498762887),(1361,138552290164795),(1363,34156139369260888311283782),(1364,116009685147786),(1365,529898185357576209040342581383),(1366,1917121),(1367,111225344855148633803726895),(1368,1085484072322023622),(1371,10551929453568162258970),(1372,2040042),(1373,37481017459623294560436276),(1374,13208413754460270772294),(1376,542278793642921171429886263318),(1378,1085496714557874315),(1380,1121529913046130869),(1381,73450914556265487358607560),(1382,73450914551754191149842636),(1383,1139544311555612853),(1385,57128054056024804384047118),(1387,1058469622188753101),(1388,1040449725516931207),(1389,29319845722928921377816598),(1391,36574286156395326617550880),(1394,986403780672577675),(1395,11437373169657520209951),(1396,8707921672962785788108),(1397,36573843362462369485094944),(1398,986394433817034909),(1399,869297544366383261),(1400,100949475365906288218857546),(1401,98416425255046),(1402,1040450275608510671),(1403,24181431311140196295327761),(1406,24181431311140196295327758),(1407,8634058125577939419334),(1408,73450139675903757808787639),(1409,842260551895761030),(1410,990912328974688403),(1411,8966158060200966676649),(1413,1058448728111824942),(1415,1053937981860438159),(1416,34155069322960886986653713),(1418,7261672152790878712977948169396254),(1419,9150593985088197378198),(1420,7261716728910819167369514036420638),(1421,129205167022126),(1422,9298240006267967611082),(1423,76171182131347190535807180),(1424,871577493332486215196691660830),(1425,33853797224871843798065196),(1426,8670956116774760177821),(1428,1058466873409667279),(1431,120960976576587),(1432,8523368657784785199302),(1433,34155991687204313848217632),(1434,118211594018951),(1435,8302021240799134081227),(1436,1589819052812550214),(1437,827042477460455760500823244872),(1438,931039717331005828323848421448),(1440,136354476007629),(1442,1121523315976626377),(1446,1044962121573015718),(1447,1139544311555596466),(1448,1094503917570711699),(1449,130305953980587),(1450,116008611299462),(1451,91268994965550),(1452,1040445326731919498),(1454,1058466873409265803),(1455,1058466873409495179),(1456,134702188298408),(1457,127008761258150),(1458,299615645461810701747874029590),(1459,1139516821147566234),(1460,4543710409148386094868209466605594),(1462,8080516178031825715357),(1463,1040450275608019079),(1464,8929066404872709161106),(1465,29319845686869884500394006),(1466,14508844018487257410486286),(1467,1058466323519627468),(1468,1917043),(1471,12618036865563303231567),(1473,1094477526070411414),(1474,1094477526137757862),(1475,968361341193699466),(1479,8560329705972183711912),(1480,113809051148334),(1481,1085496717980852429),(1482,1040450275608289415),(1484,986391133134340230),(1485,181970382438406),(1487,134706416558269),(1488,85221950218374),(1489,842273747646120104),(1490,85771571175457),(1491,1094498968963309715),(1492,130306826453197),(1493,986403230916870298),(1494,1094478076094898330),(1497,1094495120403849351),(1498,1058462474557808840),(1499,73450914353572713774268550),(1500,8301976199303757439023),(1501,1589832798117167152),(1502,1094480824873951386),(1504,1058470171206344843),(1505,76473708738656327737770163),(1506,1094480824873951402),(1507,1842034374364004401),(1508,10551929453568162258958),(1510,120409073868934),(1511,279803768724178316658479456278),(1517,932353985255563403),(1520,1094478076094660755),(1522,34156139369260888915304480),(1523,12987052816778589241376),(1525,1089990971155439762),(1527,1040449725315375251),(1528,9150666051479267909830),(1530,113647623771502378138214455),(1531,34155991763778151360233489),(1534,8965964399368870273158),(1535,1094495670428229779),(1537,747778050492341194612722188326),(1538,1117024664621359281),(1540,68613440138143526198296711),(1541,96768768565387),(1542,42041784819369028507202486142413168672),(1544,128657491673142),(1545,936862535235395630),(1548,279798327561762288056119066655),(1549,103916399558813),(1550,1842004685268148230),(1551,1747432393037717551),(1552,8670992143371077992590),(1553,1819489987075645487),(1555,102816485294234),(1556,986394433816969373),(1558,73450766923757856256327884),(1561,1058449279075868826),(1563,932356186829086859),(1564,12654903332112488210463),(1565,896312544523829383),(1569,936862535235526815),(1571,71032730812578762820239498),(1572,71032730812578761746538634),(1574,103366643761299),(1575,10403111055),(1576,1008893188419747873),(1579,972895730300936330),(1580,8523382168583801094294),(1581,986406526565638286),(1583,9298023808193931911324),(1585,8966135548799832473746),(1586,70730204160225930347012234),(1588,8633913992245169840270),(1591,96718677764131256539545629),(1593,1080994218401956011),(1594,1040432681274695830),(1595,8523413684433464967302),(1596,11806208973588706598929),(1599,1135039063399309484),(1600,968376734960574611),(1601,1040450824424702118),(1603,986376289995858059),(1606,1058470171944542378),(1609,1044962121573064870),(1610,128107534688406),(1613,1135039063399170237),(1614,127008760782983),(1615,1040450275608436886),(1616,34154552751084675411476494),(1618,932332544376094855),(1620,117659959222411),(1621,8671010166567827783815),(1623,824246153319137418),(1625,6789226074074862731402),(1627,8486511180284925698087),(1629,9335146996416699236506),(1630,1040445877024710791),(1631,1035947225669755014),(1632,74051170959814380025741344),(1633,10588822942266880737311),(1634,123159933067360),(1635,138553499271264),(1636,12322888959833724805134),(1638,138554573013104),(1639,138553096405056),(1641,100949106403997718168330257),(1642,1058469622188712090),(1643,1013412731167154326),(1644,7600896314770914394139),(1646,1085496717980573866),(1647,2064602),(1648,1058470171273437386),(1649,26296202859679909463449614),(1650,138553096126494),(1651,12322934001327489499150),(1652,8855365002462174257199),(1653,76171182131347188388020378),(1654,279805884750272098667825020966),(1655,7600923336362504347663),(1656,119859653853248),(1657,846779546095444138),(1658,1040432130646196270),(1660,9298276039463032791218),(1661,96217938935951),(1662,69520872336584250657857686),(1663,986399381686542483),(1664,8523413693231168536710),(1666,136352328237113),(1667,1094503917638443174),(1668,102816753819818),(1669,101716571013289),(1670,9334894775044209459368),(1672,995415378779332754),(1673,118761685377159),(1674,1139539913509134509),(1675,1139539913509036205),(1676,842269349196808334),(1678,1080977169931051089),(1679,1135026963334570077),(1680,8264857502583775559738),(1681,986391685037899935),(1682,131945757810735),(1683,9150634525731381903510),(1686,1058466322848006215),(1688,968370137823658119),(1689,9298167906338033598497),(1690,990912328102273183),(1693,1058470170803527855),(1694,842274846889312426),(1696,123623216840921568749264910),(1697,7969961829223346978962),(1699,792729753027223687),(1701,136901748514995),(1702,132503232192687),(1703,1085496717980590253),(1704,1058466873409249419),(1705,129758144512139),(1706,13577348635934797389872),(1707,1139531114798727325),(1709,990912328639144093),(1711,1121523315976298665),(1712,614090803558139179633424580776),(1713,5030631863957386563715866889134251),(1714,65894353330339971014918343),(1715,1058466322579603590),(1718,981901830581215370),(1719,8892398125847945208020),(1720,1058466322915647630),(1721,138550948642846),(1722,136354474958935),(1723,136354475982937),(1725,932341341542989970),(1726,12322780866295170981919),(1727,73450729886136376067539078),(1731,8634058125027780444298),(1732,842274297670262931),(1734,9298167934925336166493),(1735,8855364996965891448886),(1736,12987016787981637378080),(1737,120406858768467),(1738,1058466322848104590),(1739,7140032177226189398194071995605024),(1740,123155906691105),(1743,933474495296642634549762899982),(1744,1094475325906346131),(1746,9150666051479267508390),(1747,1058472370967634059),(1748,1058466873409658961),(1749,8707921672960638042284),(1752,9298240006267967209642),(1753,9150639029324163661929),(1754,8671005660219421343883),(1755,8634098664021563957402),(1756,8043492070650799120522),(1759,7600770212331275804806),(1760,34156139261164601313984526),(1762,279803768576604378913216659487),(1764,13872496542763753201720),(1765,1058449279075877039),(1766,1099011914909573335),(1767,1094495120471548039),(1768,990912328102273181),(1769,1058466323049701515),(1770,6899906535768945041562),(1771,8670811983992216232071),(1772,1094478076094898346),(1774,1094477526137757831),(1775,6899911046515666509959),(1776,279803768429039432424491483185),(1777,101167351849095),(1780,8265123235304366096417),(1781,123158188507169),(1782,9298240006267967250602),(1783,8855148803289835233310),(1784,8634085138376321482785),(1785,1040432681274720431),(1786,69823804974949733793865862),(1787,968375087236694151),(1788,1040437628540108969),(1789,8080516174183870578843),(1791,8671010152272834715817),(1793,1094495120404078731),(1794,846779546028318867),(1795,8486430115490425069607),(1796,1008911873942495263),(1797,100061396852759),(1798,1917114),(1800,15704998003),(1802,117659959279639),(1804,9150620988537844391975),(1805,1094495120403939478),(1806,100949106358957323512569887),(1807,11437373169657520111647),(1808,968372336846889098),(1809,132503030833198),(1811,1139544311555645621),(1812,8966176086144348250259),(1813,9298253512116429856951),(1814,26297162157915291007500302),(1815,11843201538727830872090),(1816,73450914497709894297575559),(1818,87971601793159),(1819,11806425149670160719904),(1820,1523827),(1821,6899911046515666370695),(1822,1094484123408851079),(1824,23878056036510077672480790),(1825,2398328957001978265617),(1827,1099011913835569335),(1828,132503030800430),(1829,93469830922286),(1830,792729753027199111),(1831,1094498968963342483),(1832,98967926202513),(1834,1085494518957334697),(1835,9150666051479267631279),(1836,74962256293718159898493070),(1837,8855328947281171587153),(1838,1058466322915647503),(1839,1288112508703596570),(1840,1094495670428459155),(1842,788217906391629969),(1843,105563720744993),(1844,1058470169058599051),(1845,106390084321065885076029457),(1846,8523413693231168536719),(1847,15053002578592818323462),(1849,1058466873409659027),(1852,1058466322915647623),(1853,8892389113697330872488),(1854,7600923336367873310753),(1855,869297544165146785),(1857,1751932692720738310),(1858,13577312602188029632529),(1859,8966135553199758000274),(1860,10588940058399664103456),(1861,8486515704233438339277),(1862,792729753094307879),(1863,11437733493362508881970),(1864,15237276345301798739990),(1865,96768433111086),(1866,824246703410520199),(1867,8929070911222122463402),(1868,76171477315281164491440278),(1869,73450914551752541345202310),(1870,1058470171944542347),(1871,1062978718233125037),(1872,129206173704365),(1873,9335147005214604058805),(1874,16913350874),(1875,9150404801458388541468),(1876,138554170409056),(1877,1121523314097250473),(1881,623995230898868868974619549850),(1882,9298086840439994327101),(1883,108202661326189092844003375),(1884,932341341542989959),(1887,136351656190009),(1888,136352327213111),(1889,86867257516055),(1890,1085496717980688557),(1891,10551893420373096783894),(1892,9335110971468507898056),(1893,1040455772226789511),(1894,16926990787607296603275286),(1897,792727003308638254),(1899,9150404794861318774800),(1900,1062978719373934731),(1901,7600923328665922953231),(1902,34156139369260889183739936),(1904,792357796324581029851909455904),(1905,279803768724178326555694850080),(1906,1837521980522823709),(1909,8855364983771751915550),(1911,792357796324418850233786949664),(1913,138554572750960),(1914,8486322025807008301102),(1915,1044962121572728967),(1918,1085494515534741673),(1919,138554573144176),(1920,113643491624268673533354039),(1923,9150512902143969075257),(1925,123158188392481),(1926,128657894621280),(1927,138555109081147),(1929,128656686399566),(1930,931005871798895159290219675704),(1931,136355146842232),(1933,7600896314764337471503),(1935,138555109621880),(1936,69521167673662056447795350),(1937,128655344189494),(1939,138554169868318),(1940,16913416378),(1941,138553096011792),(1943,138553499009120),(1946,1786042),(1947,11807033199941621514272),(1948,1917146),(1950,86871888371745),(1953,119859250855952),(1954,8486367031562886520896),(1955,1523837),(1956,2064570),(1957,9298275991627162722397),(1959,113252852031503),(1960,2064475),(1962,2064618),(1965,12987588805058301231136),(1967,747788327321254800621033611302),(1968,1139513521471742109),(1969,131957100331120),(1970,1040450275608486038),(1976,1058470170803527819),(1980,138553498427488),(1981,138555109884024),(1983,111225787599529899735916561),(1984,1581242),(1985,8965964399368870363290),(1988,986388934446801043),(1989,55500299371676765250809424672625123375),(1990,932332544376094859),(1991,1099011915513651410),(1996,128657894359136),(1998,106114751733806),(1999,74962256293718160435380270),(2000,1040432681274703918),(2001,106114953125934),(2002,131949516365927),(2003,9298167937122211668057),(2004,138554572169328),(2005,138555109081203),(2007,56524071293056340049674378),(2008,601709891971112877298493800648),(2009,1094495670428688586),(2012,138549069242398),(2014,8966158069546815512711),(2015,9150593984536695742522),(2017,93469629595694),(2018,1058448727910498350),(2020,1499200),(2021,15827815375333176762400),(2022,7932942221043364503687),(2023,70729023424472431599960202),(2024,1058467422225785007),(2025,132503232192558),(2029,8855473083357954695207),(2031,11843201539279130247199),(2032,34155991687204313848209440),(2033,1843418),(2034,9150512907648506642489),(2036,12987070831177367224352),(2037,710614156725252678529719926816),(2038,869297543829495962),(2039,279807093454649707523289243680),(2040,1089987120515678387),(2041,12987016787981905428497),(2043,96722736381154319414001696),(2044,1040445325121503367),(2046,14905261979072161218600),(2047,1058470171138973835),(2048,23878683279857277890461727),(2049,34155069282443334821085215),(2050,279794096099992167325771186190),(2051,1058466322848489614),(2052,871610736541923756916582121486),(2055,1058448728514699406),(2056,1785971),(2059,14508844000472858901004305),(2060,747675611052908593),(2061,26297162157928485549760526),(2062,123159932985440),(2063,7637794315864481456267),(2064,9298239982621621100591),(2065,1080987069696835665),(2066,61150978801173621121371667219259719712),(2067,9298167922280885215325),(2069,1062978719843836079),(2071,138553900974139),(2074,97318390079534),(2076,36271648864106050285371436),(2078,932341340871843987),(2080,1035945575932190859),(2081,127005875298350),(2082,113813212414094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546950 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5a2f0c5e10f2d 0x16cc08149a99976 0x26ae2d98b9e8207 0x1e5a4d7cacd0f2d) (w 0x33e43cb49b397c2 0x25564aa8796937b 0x1e5a4dfc9f50f2d 0x373c3cb49c19596)) (q (w 0x27766e6879693a3 0x1e5a4f3cddd0f2d 0x37643cb49e99472 0x27d65c2879693e7) (w 0x1e5a4fecb4f0f2d 0x318c3cb49ff9c8e 0x28467018796941b 0x1e5a50ece310f2d))) (q (q (w 0x386c3cb45378a6e 0x28de7138796944b 0x1e5a51cce2b0f2d 0x38a43cb47538ea6) (w 0x29067278796947f 0x1e5a1aec35d0f2d 0x2b3c3cb4a439d46 0x294674387969497)) (q (w 0x1e5a1eac3d50f2d 0x39843cb4a599d32 0x2a2e7c7879694ef 0x1e5a549c5b31e51) (w 0x3acc3cb4a959f62 0x295652a8796953b 0x1e5a54fcd7f0f2d 0x90c3cb4aa5974e)))) (q (q (q (w 0xa862d982a08487 0x1e5a1aac3550f2d 0x743cb486f90de 0x2ace7de8796803b) (w 0x1e5a55acbfd0f2d 0x3e0c3cb4abf9f66 0x1ac635887969587 0x1e5a563cc2d0f2d)) (q (w 0x2ffc3cb4a239446 0x289e51387969597 0xbe2566c5b31d2d 0x110c3cb42f98b66) (w 0xf2e1e587968887 0x1e5a49dc5b31275 0x341c3cb496592ca 0x7d60fa8796959f))) (q (q (w 0x2502568cbad0f2d 0x16c3cb49418b66 0x2b565c1879680b7 0x2dc210fc21f0f2d) (w 0x16cc5f54add8b66 0x73e0e7879695c3 0x1e5a564cac90f2d 0x16cc0a94ae39c7a)) (q (w 0x177e2ef879682a7 0x1e5a39ec5b30e79 0x25143cb4af9960e 0x1a163428796928b) (w 0x1e5a3f8c5b30fe1 0x118c3cb49e593ca 0x1bde37b879688c7 0x1e5a1cac3950f2d))))) (q (q (q (q (w 0x6e43cb4afb9602 0x6260c487968373 0x1e5a361c6c30f2d 0x2f143cb4b01977a) (w 0x19d633a8796960f 0x1e5a584cb510f2d 0x5043cb44c38986 0x5b60b687968283)) (q (w 0x1e5a586cbb70f2d 0x19fc3cb4a3d947a 0x2c4e2d98ff08cff 0x1b521f3c3e70f2d) (w 0xb643cb46d58b66 0xe6e1cd879685b3 0x1e5a1d6c3ad0f2d 0x2ecc3cb4b279b42))) (q (q (w 0x1dde2d987769657 0x1e5a1bbc5b306ed 0x3a6c3cb4437886e 0x12ae25587968b67) (w 0x1e5a1a1c3430f2d 0x179c3cb47db8fb6 0x1e5e76b87668bcf 0xb2108c2110439)) (q (w 0x2c5c25984890756 0x122607a852e8757 0x23c596c2191e71 0xc4a59fcd31026a) (w 0xc746248b438b92 0x1e3c6678a351d4a 0x93411e80ad1886 0xc442e640ad82ee)))) (q (q (q (w 0x2b44c68a450a4a 0x125c2ff8ae1033a 0x7240158c57140a 0x190c32684d9167e) (w 0x4d47e68009000e 0x23c07a81731a62 0x7e451b81a8815b 0x17fe4c68a450a4a)) (q (w 0x153251ac9df0625 0x1c5c36982031372 0x1e3c79c87870a16 0x12243c180ad02ee) (w 0x3d40b98519092e 0x315c6988135011e 0x1902244c0070056 0xa442f581a90452))) (q (q (w 0x17fc11e8a35061a 0x2b8424484cf09b2 0x6ec62b8a050a32 0x2400381c90056) (w 0x5cc69881351f9a 0x2cb4056808f01ea 0x2b60478d31026a 0x39fa114c9091a61)) (q (w 0x5cc05682290406 0x2c32056c08f01ea 0x6a447d8dff0a4e 0x80c4a18c270666) (w 0x26cc47783168453 0x4b40568b02847b 0x146622889908913 0x1444225863b0a09)))))) (q (q (q (q (q (w 0x112e582815114ae 0x144636888f50a1d 0x11dc0a782bf01b9 0x26cc22a849101b2) (w 0x3660778c810536 0x30cc80880d70895 0x32042588b0d0556 0x3424480ad01de)) (q (w 0x2b42f940dd815a 0x2b624480dd1292 0x376097845318b1 0x1c04482050ced) (w 0x20ec24e8844829f 0x1f0c46585a0857f 0x245c0b2444b8f92 0x168481c859e82cb))) (q (q (w 0x106620c8de088ef 0x173a244c4111505 0x112421245eb81a6 0x4322f9c48f1662) (w 0x2e3a086c8890eb2 0xeec6e845ff8d96 0x242629186ca9197 0x1b12522c5d30bf1)) (q (w 0x320a362c1a303f2 0x13ac808439f873e 0x3fa570c6491096 0x29340b140ff89ea) (w 0xc442b885cc949b 0x21bc0678a249607 0x2cf24bec97d0316 0x32c14f47298e52)))) (q (q (q (w 0x32e18a8155056a 0x92a0aac1310205 0xd4215ac08f0392 0x32596cc7505be) (w 0x10f40064b3189c2 0x34f40968cb2967f 0x14a410182ef1432 0x19140e386431cae)) (q (w 0x2d1e15a800c85df 0x14a459f4b498406 0x2546804b3f9692 0x2bcc41f4b499cb2) (w 0x14a410182ab1ec2 0x2cfc004812d1692 0x191417781550c92 0x20fe3c086430c8e))) (q (q (w 0x249236bc12d0dad 0x4b436b824113be 0x20fc0de81c9001a 0xbbe3c082ef02aa) (w 0x4b462682411249 0x20fe61381a88daf 0xd32492c00d025a 0x32a44a44b3f85ca)) (q (w 0x55415a89249697 0x2545bc8203201e 0x196c3d088ee82ab 0x71c0348973203e) (w 0x2d1a0aac155012a 0x2de410182190dae 0x1b5e1348b4b1262 0x1b5e36b898d16f1))))) (q (q (q (q (w 0xcc40d48dff16f1 0x8a61148528924b 0x24c61348acd06bd 0x8fc4988169062d) (w 0x23c1148d010482 0x5a60aa86d7124a 0x182a114c20316f1 0xe2432b83670bda)) (q (w 0x7a40ee81911466 0x2bcc0d48d4d02de 0x34f41558c270176 0x3404294800d025a) (w 0x914044808f02aa 0x556114816905de 0x207a0f4c943107d 0x9040f442298c1a))) (q (q (w 0x5560478155037a 0x2de480881350175 0x2de211fc33903d3 0x8fe11f81a9201e) (w 0x7a411f811f0eed 0x556177816902aa 0x23ac59f41698f02 0x8fe2768d5a83d3)) (q (w 0xbbe24189210bf9 0x1dea2f6c1831031 0x27b430782f785ee 0x20fe7d388708daf) (w 0x6bc475c257202d 0x1dce3f6877310aa 0x217a17bc2f70fe9 0x30e424147738ee6)))) (q (q (q (w 0x27e00f809e90bf 0x7c068810901f5 0x23aa490c09f0892 0x1db442089970302) (w 0x1e3c30f81818f82 0x34540d4476d8f0a 0x28dc13d82f503de 0x23ae321876d0c92)) (q (w 0x13564268cb709a9 0x13540c0861105ed 0x1e046cc80df19ca 0xbd40f78a348303) (w 0x15d42e4864904f6 0x60432188eb0eda 0x6c49080df0f02 0x10842028027052e))) (q (q (w 0x84822836b074a 0x3ec4698449091a 0x27c24580d1003e 0x6062ba8eb88037) (w 0x5ec14e80590b99 0x60433e86490ace 0x23fc22488d30842 0x8420280271242)) (q (w 0x1dd404f848b091a 0x34400f80fb0036 0x37bc225401ba022 0x1c44348898302c6) (w 0x31443eb850d0e2e 0x7340d1898909ee 0x296c267857f0356 0x149c3c084cb0af6))))))) (q (q (q (q (q (q (w 0x28c022804704f2 0x272402f83bf1d3a 0x23740068a47080e 0xefc52380211562) (w 0x6c22884471392 0x123400f80d101be 0x1a0404f401b813e 0x6c79c40a38036)) (q (w 0x1c347f9401b8146 0x6c054809e8147 0x10942268fe28037 0x3d409a845e813f) (w 0x24cc00680d11c6a 0x146c04f801b01a2 0x9e62468bda8303 0x60417bc6471525))) (q (q (w 0x1234080409f813e 0x1acc5aa808b0806 0x7c04f801b01a2 0x143c4968480813f) (w 0x112e2608d108303 0x29a222fc09f0f1d 0x35dc3598483080e 0x10fc06f878b0202)) (q (w 0x40600f809f01a2 0x2de422644819572 0x6c07a8b548917 0x1a0633b878089ab) (w 0x16062c087131cd5 0x117a115c22b09a9 0x337a240c22b0902 0xefc08084d58c86)))) (q (q (q (w 0x40622f822b0902 0x7c014848d1461 0x8ac04584048457 0x101222fc01b0202) (w 0x6c22f8b550122 0x337a080c22b0202 0x27c425822b8c92 0x13140b8409f8202)) (q (w 0x2440148405013e 0x4040bb801b16aa 0x7c13c8ca88123 0x6c048810102ee) (w 0x24620d85808037 0x69c1768ddf0df5 0x2bd400d8f64813f 0x173a13cc4ad0203))) (q (q (w 0x11e41a1445f943e 0x241435289dd06d6 0x37c5b943438a46 0x151c52244799412) (w 0x16060e182968903 0x31a389c5230e6d 0x31e291810112d2 0xefc4e983a312e1)) (q (w 0xe0c1b843a388a2 0xefc69d43718126 0x6a23b6cb792022 0x80c51b8d150742) (w 0x25923ebc5231212 0x3ffc4a6801b15e6 0x25f2469c523151e 0x132a475c5230fae))))) (q (q (q (q (w 0x11e2482c3c5138e 0x3a7a23cc4cf080e 0x22fc0d445898b12 0x9b412445898b12) (w 0x65e0cb810084db 0x7141758b9910b1 0x26dc2db8ade9213 0x204a2dbc4110a92)) (q (w 0x1072490c8530c92 0x116447b409f813e 0x2944ae8c5706ce 0xa5c29186510c9a) (w 0x10763238009000e 0x191c052888118ad 0x148c63b82970ca2 0x90420140a5883a))) (q (q (w 0x24d41e386310af2 0x223c1b283671326 0x193432388810aca 0xa5c45381e30ca2) (w 0x29420e852318ee 0x25741b388f6814b 0x2d8466e858d0c9a 0x78c29185cb0ada)) (q (w 0x15e60508297114e 0x6a43268cdd12b9 0x148c1b384490cea 0x15e414b88a703c6) (w 0x18c42e64675814a 0x35bc249855905a2 0x15e433a845906d6 0x148c05083df0282)))) (q (q (q (w 0x2c05288a7052e 0x15941b289928ab3 0x2b2452589271ade 0x13c497873f051e) (w 0x229c0f185230ab2 0x26fa0f1c0a5052e 0x82414c81a70c8e 0x2fc462b82d9001a)) (q (w 0x2940e3841d0a46 0x193432881e3052e 0x249c14c800c8413 0x17cc31889348ab3) (w 0xf7c1e381411ade 0x193410480a107aa 0x107405281e30ab2 0x23da052c523114e))) (q (q (w 0x2c22c86470c9a 0xdac1bd837f078e 0x29429183df07aa 0x341e189c083c7) (w 0x68c6d285650056 0x1944104c5230b2e 0xf54050844f0892 0x78c1b380a507be)) (q (w 0x283220ec64d0a46 0x36942b282d10bfe 0x165c10481a30922 0x5041ea80a10ca2) (w 0x249c1b380a507be 0x1074326852303c6 0x91c0d18d60883b 0xfec32885971bda)))))) (q (q (q (q (q (w 0x10740058299078e 0x2941ef83d50142 0x148c0f1892706ce 0x2ed20f1c6470c9a) (w 0xb6c14e424786f6 0x113e22a800c883b 0x193447b8d65070e 0x148c1238ae906ca)) (q (w 0x24bc0278647014a 0x3b454b424783c6 0x193414c82931ac6 0xfec1c28715001a) (w 0xda44938ae90ca2 0x24bc027824706ce 0x3b60f180a50a46 0xda4123c6511325))) (q (q (w 0x78c07685730c8e 0x6941478b8e8527 0x70414e42998a46 0x148c56782990e7e) (w 0x7b40d2841c8533 0x148c14c82130aca 0x29640d28d608427 0x22041038213137e)) (q (w 0x12341c38455001a 0x161c32688f71aca 0x191c052852306d6 0xa4c0f180ed0ae6) (w 0x191c1b282468427 0x91e0f180ed0ae6 0x7340d2864d0bdd 0x191c12083b905b2)))) (q (q (q (w 0xdac1f28bc1070a 0x6d42918381126a 0x15cc05282470426 0x73614981e301da) (w 0xa660d2855b0bdd 0x150414c84431b49 0x2e4c1c081cd126a 0xa4c123836b0426)) (q (w 0x78c32380ed044a 0x582052c523014a 0x9b2035c06b022a 0x13fc32040ed837a) (w 0x3e4249411588ea 0x7fc571809f1aee 0x1dfa0e6c497001a 0x1d1c2e741e3923e))) (q (q (w 0x6a439082bd0e06 0xb740d581bf0a6a 0x1e2c1b981e301be 0xb6428f85230f22) (w 0x1040ff89e712a2 0x404402d82691bd6 0x1d412688a283c7 0x190432b8ce50b62)) (q (w 0x349c45082bd1606 0x12540df846d0352 0x3e455982dd0926 0x16c0e681e3003a) (w 0x254400f81051bd6 0x2b8c4f3830f03e2 0x7fc808800d013e 0x9a402082030f02))))) (q (q (q (q (w 0x390c667401d9fc6 0x237c3c08f2b01be 0x7940f580af05be 0x73c4f381bf201e) (w 0xcf467288fd0352 0x1b0c0a3814b0672 0x4044020801d13e6 0x47c093812b0246)) (q (w 0x227c0b0401d84d2 0xd3c0a48a84815f 0xb7c36482d505b6 0x9340b080af1112) (w 0x80c10c824500be 0xc4a0a3c1c71f92 0x2cb20a5c1a90ac6 0x17c06f86d32032))) (q (q (w 0x364453888b30e2e 0x73620881c71f92 0x39e20f1c4ed0a39 0x79658f83bf19c2) (w 0x3eba109c4090a19 0x3162112c20703fe 0x91e05e845301e2 0x5d2136c4310a39)) (q (w 0x24fc71c429380fa 0x281a14cd01100be 0x131456e42d58982 0x86480781d0861f) (w 0xefc43b41d18f02 0xda614c8b792022 0x8640e2830f1409 0x341b487810406)))) (q (q (q (w 0x40441dd82d5160a 0xb5671c805f16f2 0x3469d81c90a4d 0x266443b430f8432) (w 0x275418787810532 0x17c71c82d52022 0xb544ea800d16f2 0x1e0214cd0111c72)) (q (w 0x4dc15582d590ee 0x2bcc4eb83bf001a 0x266c14c8b792022 0xb52155ce390532) (w 0xa44e480f50eea 0x40445bc82990556 0xc5a14cce3900be 0x4e45af857b0c7e))) (q (q (w 0xa641e28e39040e 0xa664678b792022 0x30a0fdc1a303f5 0x2f241658e1f006e) (w 0xde34886c1156e 0x2aea061c26b0f01 0x26fa135c4d309a2 0x12bc4a242ab8a46)) (q (w 0x12042e642d588a2 0x6ac0598523159e 0x56416382c90502 0x274c432430f8d76) (w 0xe1c0068139009a 0x2894524849501a6 0xda679c80b308a2 0x148c51e8a7f0281)))))))) (q (q (q (q (q (q (q (w 0xdac0a08c9e8773 0x12445b7844e87f7 0x190c1ef804f1682 0xee4052858b125e) (w 0xda4291890107f6 0x6a42f08b408773 0x70c1dc88ff03fe 0x2dbc0a083df052e)) (q (w 0x125422880a50a46 0x1124248441d870e 0x62a1fdc14107f6 0x110e5088a25129e) (w 0xee447f84631131 0x10741fd83df0886 0x1b432c43b98a46 0x12f4285406d80e6))) (q (q (w 0x110e056878087f7 0x113e2f385e51515 0x2adc02f81050e69 0x248c0af44599792) (w 0x32545a6446d858e 0x2cc4a88f6288eb 0xe1c14b448196f2 0x2c8a1c3c41d004e)) (q (w 0xe045f8441d855e 0xcf40ff82f88923 0x148c0268cea895f 0x35c225ec20707aa) (w 0x14945bb87d907c6 0x3340c58a3d0d12 0x1e02069c0d501a6 0x408c28644d1956a)))) (q (q (q (w 0x1094286884c89a7 0xc9452344ff880e 0x71c59343259b2a 0x158e07783b88ab3) (w 0x15ce59f888b1791 0x3fa4153839704d5 0x1c342fd85fd0a16 0x11b4345888902b2)) (q (w 0x289a135c15f1166 0x3e416e42a7803a 0x15e64ef8656872f 0x130a2c3c12d1365) (w 0x3cc29740f181e2 0x62610381888987 0x2692257c1a7095d 0x1b7439a452f9a2e))) (q (q (w 0x179600387d48b17 0x3f2056c0ad02a9 0x12c33b415586f6 0x2341e08a01000e) (w 0x2341e0839d003e 0x38546ba81808bcf 0x6063c5864f0f1e 0x6040bd829d0005)) (q (w 0xf8c62884c7087e 0xdb443d836b11ba 0x4a43c58401080e 0x7c00581330272) (w 0x14f474e8c0b0b5e 0x238c61b804b0496 0xf04003808d0bce 0x195c24589d28303))))) (q (q (q (q (w 0x6044c5826f117a 0x16bc09c840110f6 0x92c29e8e9d1816 0x179c4718c370096) (w 0x6061e08007011a 0x6041f1c64710c9 0x30dc125853d1d3a 0x12c1e0808d11c6)) (q (w 0x6062f380070272 0x122e07584fd156d 0x13f61f489a30f99 0xf0404681810739) (w 0x1fa47f987628303 0xadc3e145af8fde 0xf041ce42b78f02 0x29cc0f18d988bcf))) (q (q (w 0x5dc03d83f9197e 0xfe62f3808b000e 0x179c045807b1b31 0xfe427684b68be7) (w 0x22c03d8a730be6 0x240c0aa43f98bce 0xf042658181142a 0xfe46cc85e70116)) (q (w 0x5562f3808b00f6 0x5560aa827d0be5 0x27b213ec6d70ee5 0xc6213ec27d01d6) (w 0x35cc2bd8a9d1936 0xd843f043f99e4e 0x27c421f836d2036 0x133439e80fd07f2)))) (q (q (q (w 0x1e2c328864d0caa 0x1e0400f83c10016 0x11c03d805f0302 0x13ac274890302aa) (w 0x282c2f3808b0d3a 0xf0434e8a151206 0x149c74e8b7886c3 0xf0445c84cb032e)) (q (w 0x2b0452687c2832f 0x17c3218e151aea 0x7c3c5836102aa 0x10fc0cb85e70116) (w 0x27b21fcc3c1099a 0x2ac425bc36d2036 0x179c03d805f04fa 0x10fc0cb878b02aa))) (q (q (w 0x13341fc84cb08de 0x6043c0801f0782 0x9f425b81f484fb 0x5542f3805f0302) (w 0x2c39e801f0f16 0x1334265843f032e 0x22c3bf83f90782 0x2ce430041f58bce)) (q (w 0xdb432587f30fca 0x1e2c2108ab1064a 0x133c23781f50efe 0x65c266843f0996) (w 0x179c045815506c2 0x23e213ec3c1003e 0xfe61928bc9080e 0x16bc20d82571775)))))) (q (q (q (q (q (w 0x9f41fc87630fde 0x1dfc2bf878b0f02 0x133c0fa80470af6 0x65c266843f0996) (w 0x1ec045815506c2 0x7c0c085e700be 0x108419242578782 0x1dfc12b87e9056e)) (q (w 0x10fc23781f507aa 0x1e2c26684cb0e7a 0x22c0aa8361032e 0x2c2f3807b008e) (w 0x11e0c0801f0782 0x1dbc65b806302c9 0xfdc628877f08f2 0xa7406f81a71312))) (q (q (w 0x13bc2558a070502 0x1e0c55f8451118e 0x36d429381b507ca 0x2c74e857b1ae2) (w 0x6043c0801f0782 0x114094804b020a 0x18e02381330272 0x18c292897d2081)) (q (w 0x384400f80470272 0x18e023813900c6 0xa2a03dc2890595 0x22e02381330252) (w 0x4a4045842d14e5 0x11c02284010266 0x4cc3bf408b8782 0x12747cc4129808e)))) (q (q (q (w 0x22f478b86471512 0x4141ea88651e46 0x28043c581390096 0x18c202836d003e) (w 0x22c02380450782 0x4e470841558252 0x94a0c0c04702aa 0x274c3ec88c7099e)) (q (w 0x414075848b087e 0x10141b6887b0272 0x4a40458401080e 0x15ec0da8a010f16) (w 0x1141e081810096 0x5543f88063008e 0x11e00f80470272 0x12e0238e730019))) (q (q (w 0x25f2031c4510991 0x24c234408b88c6 0x279c10f82d68253 0x16ec163415592a2) (w 0x1d9a0c0c2e50bf6 0x205440c87bb00ca 0x15941b283c6832f 0x119c302864d1d42)) (q (w 0x91429385430ca2 0x1c6248203039e 0x24c0108025038a 0x7d632388fe836b) (w 0xa340a541b5836a 0x15e0e28057117e 0x149c082814712e9 0x5e436582dd062e))))) (q (q (q (q (w 0x6a45b68647044e 0x5ec0e7808f1a16 0x9a401081b500ae 0x19c101824500fe) (w 0x19a02bcde3038a 0x15e0e280570432 0x23d42418d930a15 0x51e36486d10dfa)) (q (w 0x25604180950ed1 0x1f220a5c5231419 0x60c3dc41798bda 0x60c40f41b58fee) (w 0x10443b542038f9e 0x87e06f82ca8433 0x2dda102c2051db1 0x372122c1011682))) (q (q (w 0x18dc63f40dd81de 0xf140998089045e 0x3012077cb5d040a 0xe6439542058c06) (w 0xd3c1a88d910552 0x31d2117c6c90e1a 0x6ac16242538f3a 0x9f606f850084af)) (q (w 0x96c2a9889b14dd 0x308c7d0428984be 0x196427c42b7849a 0xfbc1f880150722) (w 0x5603581110976 0x8aa035c1af0591 0x173a042c507010a 0x1e02088c2bd0562)))) (q (q (q (w 0x2a43c742b18d6e 0xd8619a8dca864b 0xc921c8c523171d 0x11542f54085810a) (w 0xda61dc83688783 0x21604280a91095 0x1ffa1f2c6151091 0x268412541b5836a)) (q (w 0x2d43a442498492 0x80e1018852816b 0x123a125ca4906d5 0x21c3c043ef8892) (w 0xfde7288780810f 0xda2139c2730f01 0x1b04163440181be 0xcce19987808843))) (q (q (w 0x1e020fcc1f90f01 0x3aac3c044499a32 0xb2c14085c088d3 0x1e02237c1af1d6e) (w 0xc841a744799d8e 0x460088a6a8957 0x1c3a25bc43d0f01 0x108438244bb861e)) (q (w 0x1b0474882c68843 0x140622c878089f3 0x1c322a6c54d0f01 0x1e0227cc71709f2) (w 0x116423c45538e6a 0x246c0c0848288f3 0x1e020c0c1590d76 0x11342ef44838fae))))))) (q (q (q (q (q (q (w 0x16ee7fb87808b5f 0x7ea2e0c43f1499 0x1e02131c26904c6 0x222c7fb45cf9a76) (w 0x99c362445988b2 0x177e1248c7484cf 0x7ea2f3c70f0c01 0x245c55b426584ca)) (q (w 0x9843cb45eb81d6 0x25ba2f6c34f069a 0x180441745f38dfa 0x330c5e445ff8876) (w 0x18440bf881e8c2b 0x94c2ef46319e56 0xb344de4253838e 0xe22166c5230772))) (q (q (w 0x15145b182cd065e 0xb3629181c7086e 0x25b221bc5d10f05 0xee43c54545814a) (w 0x3ff22efc0df01d6 0x199c12c887d0642 0x108c3ca42598cb2 0x125c0808fbe8ceb)) (q (w 0x4041c0841e8d3b 0x104411785a2883f 0x94e1298780845f 0x25aa35bc5231cad) (w 0x1adc3c08f1b0d42 0x56c3ff841112da 0x1adc3c046a18c3e 0x1e3435088228d87)))) (q (q (q (w 0x10ec00a8d908d43 0x1a2c38786ef02be 0x10444b685df061e 0x20243ef854f0ffe) (w 0x19d4350861f2022 0x5641184232022 0x1a2c59f830302bd 0x25b42ef830f0d9a)) (q (w 0x1ff442287e705ca 0x404421186a1002a 0x5680885450cea 0x52248c4910201) (w 0x1c3c1fd4545803e 0x1a742ef830f04d6 0x20243ef854f0ffe 0x40440528545002a))) (q (q (w 0x2cfa135c96d0c3e 0xc3c0af86cd0606 0x12443c582bf1fd6 0x29429185df1076) (w 0x211417288410ffa 0x151413587e712da 0x33c48088423002a 0x56c05280b4802b)) (q (w 0x564b680152022 0x1b4410b88f517cd 0x1cbc11740b58822 0x189426d8728842f) (w 0x1c5c3a68a6d0c02 0x6dc01e823a845f 0x3a4071869b0cb2 0x3b1c0b08251183e))))) (q (q (q (q (w 0x19cc34886710652 0x1e0478d822f0da6 0x14ac0ad82c3059a 0x8be40585991012) (w 0x382c315830f0bcd 0x202c11787df0a9e 0xd0c322878b1f7e 0x1ffc4048e39002a)) (q (w 0xec437a8ce6845f 0x9ae12a865f0ea2 0xafe208815b1e36 0x1e2c2ef84bb17cd) (w 0x1adc47587df0a9e 0x201420882bf0f02 0x5440487ff045e 0x3c3a117ce390a46))) (q (q (w 0x170447b42bf8c8a 0x41474188d501d2 0x11ac30043298a46 0x56438686d9167a) (w 0x1a2c444840d0812 0x1c9c194816114e2 0xb9c15b8c1f0d2a 0x127403a852b05be)) (q (w 0xab215bc24f04a2 0x17641c781590aa2 0x1cec330836b0d9a 0x23541a689130e4a) (w 0x14ac08283030652 0xd32156c6130a46 0x1b242fd85fd083a 0x1a2c444840d02b2)))) (q (q (q (w 0xadc156816114e2 0x12748008251049e 0xafc166878100ea 0x1a942cc822f0a56) (w 0x19141a1878b0a46 0x2ada127ce39002a 0x1b343458b3f0606 0x22c4128c2e5061e)) (q (w 0x1e2c1278e0b1e1e 0x38e400a86450686 0x1044135424f845e 0x1e52135c07510d2) (w 0x38e435b87812006 0x32156c24f045e 0xd2c27b82b792ee 0x41408589a90f62))) (q (q (w 0x1b242558216857f 0xa0c17089da859b 0x97c3938695063e 0x260c166828904b6) (w 0x2dcc34688890932 0xbac15f8ab71166 0x188c53f826b0f02 0x1fcc4348f0f0822)) (q (w 0xdbc29185670a56 0xffc59f879e84b7 0x41408583030da6 0x217c4598717087e) (w 0x12743ca84111b22 0x148c4be878b04b6 0x13e46c8426b802a 0x9ac4588ef305ca)))))) (q (q (q (q (q (w 0x1e2c705825b093a 0x5412782ad12fa 0x1e3c1178e390a46 0x2b3c4e38536845f) (w 0xe1c0c582d115e6 0x1e22127c5230772 0x101c72e422f845e 0x115c584818484b7)) (q (w 0x148c39b8a8f001a 0x5411780471c72 0x9ae328822f8f0e 0x139c58e844b11ed) (w 0x68c6d542838a46 0xa5c5b18da50412 0x2a4400683bb0396 0x1adc2918aa5049e))) (q (q (w 0x191c14189050413 0x8bc1278aa504d6 0x93e71c8523002a 0x23542268b090295) (w 0xc3c366426b8a46 0x1e0a156cb3f0513 0x191c3c28f0f04a2 0x148c4be878b1c16)) (q (w 0x8bc00a8e39049e 0x10a41fe422f8f0e 0x37ac117424f86f6 0x191c10442bf82b6) (w 0x191c0bf891485a3 0x163a0bfc22f057e 0x26bc21e8cd50776 0x340bf84310a3a)))) (q (q (q (w 0x2140bb82d104d6 0x13b44bb86511aa2 0x56c11782bf1cce 0x5fe71c8523002a) (w 0x1f64594844d0849 0x399c2768e3902fe 0x8bc00a815b057e 0x17fc434417f8f0e)) (q (w 0x13c106422f8c02 0x5fc5bc404f92e6 0xafe0eb877c841b 0x2b1a168c17f1435) (w 0x13cc49584ef073e 0x3c456c800d0b4a 0x42c0ec40f188a2 0x12042e481cd020a))) (q (q (w 0x1e2c24e8f130166 0x3c60e38e5701e2 0x1e0478990030901 0x21940bf801501e2) (w 0x1e143cc820d02fe 0x37ac0bf8f9905a2 0x39c0b140f182b6 0x71e075825081cf)) (q (w 0xab20e6ca250f15 0xa0406f846d0606 0x1e0c17280b306d2 0x1e2c0e3878283b3) (w 0x1e64106878503b2 0x37c2078c17f01e2 0x3c40dac1b50c3a 0x7c078c17f02b6))))) (q (q (q (q (w 0x3420386b283b3 0x125c0828bef1166 0xb22128c0df0202 0x133c0d5850b0d72) (w 0x94429b80631926 0x125c1728a7501be 0x11c080878308a2 0x7640bf8f2284a3)) (q (w 0x166c3a18f00855b 0x2b9c1a88be71222 0xc3c14086cd0e1e 0xb940e388050166) (w 0x9443c582ad01d6 0x1e640ec80f102fe 0x3e641688015041a 0x56c0bf81b502fe))) (q (q (w 0x540bf8042802b 0x13a45018ac6802b 0x34943c040f189ce 0x21943238014836b) (w 0x2cdc55f401582fe 0x84a078c10101e2 0x68433586d91dca 0x201c26541a1864e)) (q (w 0x1e020e3c1050216 0x86c1e941d99d1a 0xba41a48d550b46 0x1e543c8854905ce) (w 0x84e3e582da841b 0x29aa128c0f90575 0x1274208896302ba 0x9461288a24855b)))) (q (q (q (w 0x26da168c6450f35 0x3402b88511aea 0x25dc21f87810f16 0x13dc1ff900300c6) (w 0x1ec44178869078a 0x41442d8f17038e 0xab20e3c01f0216 0x25fc66c87af06e6)) (q (w 0x57442f42eb82b6 0x6ca0aec9610822 0xd3470e853505d2 0x148436986f1119a) (w 0x1c6435187050e02 0x1eb460e866716fe 0x43c089815d10ae 0x132c21f83b10f12))) (q (q (w 0x1e2c17584f707fe 0xaec12889e5001e 0x22ac161810b020a 0x7c181861d038e) (w 0x15c4bb83b4821f 0x400c3c0865709da 0x1ecc4358865077a 0x5400f82d1021e)) (q (w 0x1e140858f351c72 0x37c07581cc821f 0x3a9c3cf811393b6 0x22c4172811282bb) (w 0x1bc4578411390e2 0x2cfc6c78be68367 0x1c1437e86d30e1a 0x1e0a0e3c49d12de))))))))) (q (q (q (q (q (q (q (q (w 0x1e2c3cc8e0b0df2 0x57408984f700c6 0x42c1838303021e 0x38e40828f350f0a) (w 0x260c47a881a8217 0x1b3c36884a10946 0x10442a48b3f15d6 0x44e1308b32821f)) (q (w 0xa3c124415d8836 0x3e40e2851305b6 0x1860308258839b 0x84e10987cb0491) (w 0x1f2c109828f05b9 0x4a609487808427 0x94622082ff08d9 0x92a12cc4eb05a9))) (q (q (w 0x9741dd856f022a 0x149449589d3063a 0x28f452480d3167e 0x11443c1897d144a) (w 0x2f942b5848881a7 0x26c4180834e822b 0x29c59581cc8497 0x5ac3c0425d9156)) (q (w 0x5ae00f879504ba 0x21a466484111155 0x58434686f110b6 0x1d7406f821284bb) (w 0x364468e885700fe 0x22ac05389e517ce 0x1c34345891b003e 0x6d412542619112)))) (q (q (q (w 0x1e2c12e82610f02 0x58444486c902d6 0x84a0dac01f0f12 0x22ac3cc82611cbe) (w 0x1e2402f80750f02 0x7c0b5878b036a 0x42c00a86450f0a 0x5ae3cd8f351c72)) (q (w 0x21420a1c1430f61 0x34a0dac8690432 0x2012069c45113ee 0x37c12887ff0432) (w 0x1b240da82e501a6 0xfb40ad81611112 0x25120dac78308a2 0x364421d8497099e))) (q (q (w 0x9443ff88050427 0x1b2438680d301be 0xb940ad825907da 0xac61040d38f06) (w 0x292424a89f913a6 0x34c444815f01be 0x17c03a87810f32 0x11444be8259036a)) (q (w 0x3b0412840d387da 0x42c0b588090fe6 0x1d746c88856836b 0xa945e3424b893a) (w 0x2a1c1a888050c42 0x1e0c1728b3f04a2 0x57c44486c9036a 0x54069878b1c16))))) (q (q (q (q (w 0x3cd40b584b50216 0x34e2b386451c72 0x50e26784f70285 0x1e040498d2d1c59) (w 0x1f6421f804b200a 0x121c02f8d2c8127 0x24e3ec843f0126 0x24c275814310a1)) (q (w 0x3ac55b868b1236 0x1fcc41783a30f16 0x1e220a1c80910d2 0x382c12841b58746) (w 0x9663f187f91fca 0x2cfc1a882af178d 0x153c40286211e2a 0x1b2434581590fbe))) (q (q (w 0x18043f4425d9112 0x1fbc04984cf09d6 0x2224386868b1236 0xb94128409382be) (w 0x540af825d0126 0x24e2b384b51c72 0x18045f384cf1b51 0x1d8c1cd88dc84a3)) (q (w 0x17c0308d7111c6 0x1c5c369869102c2 0x1f7c32387e904a2 0x24c07480eb01c6) (w 0x6d43c58259077e 0x42c00a80d30286 0x56c71c8f3502d6 0x2a1c3c540618c8a)))) (q (q (q (w 0x3c8c4be828105ca 0x24e2928f170166 0x5ac04980610f35 0x38e400a810b1e6a) (w 0x18603f8780802b 0x7a200acf470029 0x1fe31588b50c4e 0x24e0af81051581)) (q (w 0x2a5200ac0150f0d 0x52069c4511492 0x74c26340158156 0x121c24b843f03c6) (w 0x52055c4ed090a 0x97c1a8401580ce 0x1c4073406785c6 0x39e45e801480e3))) (q (q (w 0x1c5c348872d02c5 0x3bda074c70d0eb2 0x2c74265410b8396 0x5ae0e181a88287) (w 0x24a0dac4e316e5 0x129c31741d3915e 0x12740e941e38202 0x150a0e9c3bf04a2)) (q (w 0x1a941b541e986da 0x19da12cc52304d6 0xfe212ec4051876 0x3212fc43f099e) (w 0x32130d03d029e 0xf1439e42a58362 0x25f2005c00b0266 0x4205fc213017e)))))) (q (q (q (q (q (w 0x1e52157c3731aee 0x4043c8416782ce 0xdcc00842bb892e 0x35dc3c487910023) (w 0x7f43c442d18f16 0x9be137878083fb 0x1e02171c02902e5 0x7243c041c5838a)) (q (w 0x6ee0dd87808393 0x26a047c08f0f01 0x8c404b409b8462 0x8061008780812f) (w 0x1e02044c0890f01 0x9043c040838106 0x23604687808483 0x1e0203cc0790f01))) (q (q (w 0x8c413d41bd837a 0xba64f1878084f7 0x29ea175ca190f01 0x8c449b43038462) (w 0xc7e4a58780860f 0x2a42193cc090f01 0x24343c043298462 0xd2663287808687)) (q (w 0x31da081c1030f01 0x33cc3c0434b8462 0xe6e685878086df 0x1e021cfccfb0f01) (w 0x353c3c043b59892 0xfe64a6878087a7 0x2721fdccb30f01 0x10d43c0409d8462)))) (q (q (q (w 0x10163e8878087fb 0x1e02204c8910f01 0x28743c0440d9c9a 0x10761188b8e8837) (w 0x1e02211ce050f01 0x8c43a944319a7a 0x10f672a8780886b 0x1e02225cdfb0f01)) (q (w 0x3ae43c044819cd2 0x12866eb87808923 0x2a7a253c231161d 0x8c425f44ab8462) (w 0x12fe118882c8977 0x1e02263c2310e6d 0x1ad43c044db917e 0x13a6118859289c7))) (q (q (w 0x1e021aac3550f01 0x2b143c044eb928e 0x13e642c878089e7 0x1e02289c8810f01) (w 0x25243c0435786ae 0x14d656187808a43 0x1e0229bcfd10f01 0x2c43c045459abe)) (q (w 0x154673287808163 0x2f22b5c2310dc1 0x30cc3c040bd8462 0x14be29787808adf) (w 0x1e022c7c8fb0f01 0x23cc3c045939276 0x166e81587808b33 0x1e022e0cd170f01))))) (q (q (q (q (w 0x3ffc3c045d9939e 0x5260a487808bbf 0x1e022f3cefd0f01 0x1efc3c046259ff2) (w 0x18ae46487808c4f 0x1e020a6c14d0f01 0xa343c0462f9be6 0x3f611880fc851b)) (q (w 0x1e021a9c3530f01 0xcdc3c046599536 0x197e6bd8780866f 0xe52335cd470f01) (w 0x162c3c043958462 0xe861d087808b17 0x5b20dcc1b90f01 0x27bc3c0416d8462))) (q (q (w 0x19de7e787808ceb 0x1e0234acb0d0f01 0x17943c0402f805e 0x47608e87808bcb) (w 0x1e0233fc67f0f01 0x9c43c0469d8d96 0x2ee05d878084e3 0x1e02261c4c30f01)) (q (w 0x19f43c0432f865e 0x198e33187808cfb 0x1e02350cd310f01 0x1e843c044e189c2) (w 0x1a4e34987808d67 0x1e0235ac7770f01 0x1f2c3c046b790da 0x1b165a487808d73)))) (q (q (q (w 0x1e02365c8ef0f01 0x2cc43c0426784ce 0x8f611e87808daf 0x1e020a7c14f0f01) (w 0x2b43c042b5856a 0x1b666348780815b 0x1e02063c231018d 0x234c3c046dd8eda)) (q (w 0x16262c487808dc3 0x1e02381c9090f01 0x8c412340ed81da 0x7ee0fd8780848f) (w 0x1e021b8c3710f01 0x3bc3c045598ab2 0x926124878081df 0xe42387cdf90f01))) (q (q (w 0x15c3c043918462 0x98e131878080af 0x1e0204ac0950f01 0x11643c0436186c2) (w 0x8c6118871288b3 0x1e02027c04f0f01 0x9743c0426184c2 0x996132878084bb)) (q (w 0x1e0234cc6990f01 0x2143c541cd839a 0x5bc3a081708e27 0x1dfa38ac08502ee) (w 0x2dfa00acf81002a 0x142438980c108c2 0x1d6437e88f51b22 0x15242fe87430e96))))))) (q (q (q (q (q (q (w 0x11867c087868183 0x1b32284c1ab16ad 0x153c3fb83af1446 0x20242a48f810586) (w 0xf041fc454f835e 0xd0c4ce8059001a 0x1bf441443438ace 0x272438689d306da)) (q (w 0x12741df8251200e 0xb1c06f81728783 0x1d343d386c1031a 0x3c0419182ff1e86) (w 0xb942a48aeb02ba 0x1d84420849d0c3e 0x187c1a1878b0782 0x53c23087851c72))) (q (q (w 0x1e3c00a89ad0586 0x288a191c46100ee 0x265c3b083438a92 0x1d821e0c2c30746) (w 0x1e2c128849d10fe 0x1b3436888f50782 0x187c3ca82e5075e 0xc8c23087851c72)) (q (w 0x2ccc12d874884a3 0x32dc44382551216 0xb941618251109a 0x118403b832308c2) (w 0x48423842518f32 0x3418486a115d6 0xd4212dcc5b08a2 0x1b4c36087dd0a12)))) (q (q (q (w 0x3c04575874d05fe 0xb9412d878b093a 0x4bc22b876484b7 0xe7c04a9023025f) (w 0x57412d805f0106 0x227204ac2e50a92 0x3450287172032 0xb4462d84510426)) (q (w 0x54161814f1c72 0x96e12888270822 0x17c047812f0019 0x254413841104b6) (w 0x38e423082e50f0a 0x5412882c3029e 0x44c3b740959e6a 0x2543c74113a046))) (q (q (w 0x3e0442540958f2a 0x2563cc8095025f 0x203c008c49d0021 0x15240d78cf1017e) (w 0x204c40c88e7101a 0xb0c7c087f7102a 0x87418285a6817f 0x22b412a81af0a9e)) (q (w 0x17da10ec3af0d92 0x209c3b084110426 0xebc36888f5043a 0x84e04a82511c72) (w 0x1e5212dcfa510ad 0x38e405f82e50426 0x2132109c09504a2 0xb941098849043a))))) (q (q (q (q (w 0x2541288e39017e 0x1c240728b9a817f 0x1c841e786c10de6 0x187c01d80730e46) (w 0x6bc676823312f2 0x239c40689fb0a92 0x1fdc40a88131032 0x21438980771f02)) (q (w 0x159c1288095017e 0x125201dc6450f32 0x1de1b6807381be 0x3d2204acf811175) (w 0x1dc4e1403b8076 0x6bc48888830592 0xee323803a80ef 0x15241d786d30b69))) (q (q (w 0xee01d8f48817f 0xea109cb910019 0x2c74025403b917a 0x97a0f2c3bf03ca) (w 0x36540c284cb00be 0x10fc245421d877e 0xb2428a859e8467 0x9342bf85470f2a)) (q (w 0x12046a988a70356 0x34682848d05d6 0xee42b180df0296 0x1dfc29184b70586) (w 0x3e0401d817f1c72 0x271c65484ea8297 0x113c4fe80d7001a 0x170436281bd0352)))) (q (q (q (w 0x52c2918645096e 0x3e040bf877f0c8a 0x52e71c82c30076 0xe1c1dc856302d9) (w 0x131c678416d8a46 0x95a128cf810a46 0xdac2e68b630502 0x9ac53f85d30d82)) (q (w 0x364467888b70e2e 0x2064128880d11ce 0x204c24e85230c8a 0x1dfc0a5816d0f16) (w 0xec71c8f8102fe 0xb0c7c08d050586 0xbfc182822284a3 0x139212bc2550b4e))) (q (q (w 0x1c2c2fd83d108d6 0x1b243a1850f0c02 0x97e35f891111ea 0xa0417f8cc10b99) (w 0x213441a825f0fba 0xe3c5b181ab04ae 0x12d41358a7f06d6 0x1e2c29186450c46)) (q (w 0x5fc3bf814b02da 0xb0c01d8e391f02 0x97e12882e50f0a 0x6ac0ac8bf5159d) (w 0x1d241d782570d9a 0x944172825f0e62 0x52c0b6878b0c8a 0x38e47c0817f0efe)))))) (q (q (q (q (q (w 0x9463c282c30076 0x95c1358a7f09bd 0x21a440482c3118a 0xec71c85230c8a) (w 0x95e7c0881d0296 0x7cc072806d0471 0x2d8c45689110356 0x29fc7f2836b059a)) (q (w 0x95c462823104d6 0x2074434885104aa 0x1e2c29582511012 0x3e040bf877f02da) (w 0x38e40a585230c8a 0x1b632382c30076 0x5d41208c4707a9 0x1b842278d011552))) (q (q (w 0x158c58483ad0352 0xf4c197843d001a 0xeb405240e58a46 0x39425b8657001a) (w 0xef2072c5230a26 0x1e2c24e8ef30a96 0x23fa0a5c2e51e5e 0x148c04a814b098e)) (q (w 0x1dfc16180e502da 0x1b401d817f1c72 0x2560368f1f1f02 0x10740d2829d0555) (w 0x96447b855508ae 0x1dfc072852304d6 0x23fc0a5cf8102fe 0xec71c806d012a)))) (q (q (q (w 0x2aa40ba40958586 0xeec64e836b16c6 0x2d74194800d098a 0x52c47b84570506) (w 0x5b404a80a504d6 0x5fc3bf806d01ca 0xb0c01d85231f02 0x256097806d9c72)) (q (w 0x131471a416d8c8e 0xa0c5ae8329001a 0x9ac0a588f708ae 0x5b40728095014a) (w 0x148c0368177010a 0x3e040bf8e390efe 0xee45e803b0586 0x7a2036c57f08ed))) (q (q (w 0x4cc0a140958356 0x12b42474133878a 0x4a41c183530036 0x5b6117878a8297) (w 0x3c2a0bfce850eb5 0xec70641e98106 0x1dec29d8af68077 0x1e0a0f9c7cf1062)) (q (w 0x1e0a118c03b003e 0x29c3c742518076 0x9e41b281e284af 0x263c6c3838c83c7) (w 0x115c52a8aca84b3 0x401c127809684bf 0x11c1df804b1256 0x25e073877e8097))))) (q (q (q (q (w 0x25611c809507e5 0x1e2204bcf81012d 0x23c0e640e78462 0x22433b41cd814e) (w 0x1b0c821855904a6 0x94445e80f7039a 0x9220e6c0971c72 0x23c1fd82dd051e)) (q (w 0x1c00481c501e6 0x38e41288097014e 0x25b4560878a849f 0x13c36c80df1aea) (w 0x1e2c33b808904a6 0x25c2ac9043039a 0x38e412782510d86 0xb7c790404f917a))) (q (q (w 0x187c4f284510182 0x8c440687f719e2 0x239c40e8f81102a 0x29c07b82311f02) (w 0x93e2a58788839b 0x28f4790849705be 0x73479a80f708a2 0x13c04b8e3904a2)) (q (w 0x20720e6c8bd0462 0x203447388150022 0x461188f810fee 0x1fec4008549085d) (w 0x104415742539012 0x38dc309820c84d7 0x1c442a586d31306 0x17dc24e861d0e2e)))) (q (q (q (w 0x1044129826b10b6 0x13c71c80110f12 0x22f40e6878b0462 0x94407b83688023) (w 0x7360088e39012e 0x38dc0d583010469 0x3c8c45686d3159e 0x10bc2fa87170a8e)) (q (w 0x363c3f287f31b22 0x38e401d87df0fc6 0x9540e680110462 0x3c4a106c04f08c2) (w 0xeb441142538462 0x6a42c68d53001a 0x290c29182311bea 0x9ac079845c84d7))) (q (q (w 0x1fe455182530a46 0x94e04b82311c72 0xaa419083010cd1 0x1c5c36986731c6e) (w 0x35d42a58d910f0a 0x14ac01d820d04a6 0x9540e6878b0022 0x1e5445e804f08c2)) (q (w 0x15240bf40118f1e 0x191c12f800c809f 0x10c077c05701de 0x3cc487417f9f02) (w 0x31e20e6c4050cc6 0x36cc3048e850cde 0x187408c8f1303be 0xa9208cc2311f02)))))))) (q (q (q (q (q (q (q (w 0x1e120efc1910d32 0x77c0e6817f0232 0x9440778525154a 0x1e5400880971c72) (w 0x7d400840ef917a 0x3407984448233 0x64408d811d073e 0x3be07781188237)) (q (w 0x3e246438e950019 0x235c16a4119832a 0x1864309804313f6 0x27c43b38edb06ea) (w 0x205440e85490232 0x3e043fb8819101a 0x10e25a85070462 0x1294292864711b1))) (q (q (w 0x114407b8a3d01a6 0x132c024809a81a7 0x13b40908a810362 0x13c7c5409b8322) (w 0x1b2436787591306 0x11c471b404f8462 0x40ba027c0ef009e 0x1e14073804f0c8e)) (q (w 0x26c069878b0086 0x25c1288e390232 0x1e54118801101de 0x822021cf35117a) (w 0x148c05286470266 0xbdc1f180430022 0x22f41288011002a 0x10e74a82568023)))) (q (q (q (w 0x13e0088f811e15 0xec3c181770086 0x3cd2021c011002a 0x10c01d87830232) (w 0x46c5d24097802a 0x46c5d2846081a7 0x4400a803b0f06 0x23fa073c0970086)) (q (w 0x8c43238ba50136 0x39c23080970022 0x42021c0150086 0xbdc0524097825e) (w 0x5402180970232 0x4644b6803b0f06 0xec3c18015012e 0x3f22027c04f012f))) (q (q (w 0xbdc02740d381a6 0x200c04d80a481cf 0x11845d286470f36 0x25c02780d301ce) (w 0x1e0c11880150086 0x4645e803b0022 0x4200acba50f0d 0xbf4008cf490c8a)) (q (w 0x1a4414c8d408077 0x128c39c89fb1dca 0x2f945378aa71dba 0x4943d18f45101a) (w 0x1eec40e88130fc2 0xec41df86491032 0x1a742be857f1aae 0x4458d85270b36))))) (q (q (q (q (w 0x13e32487868087 0x1a5441b83c51539 0x3e74749844b0376 0x2c6c1998b070352) (w 0x13c3c380978022 0x125c08640438086 0xdd45fb872f13f6 0x1d9c02f824d0b46)) (q (w 0x3a4c40688e70d0e 0x1ae424884a11f8a 0x204c40a8549014e 0x9a43ca87bb103a) (w 0x10e0088b1b0086 0x16742eb85d50831 0x5644c18dc9130a 0x16ec2a486cd0d9e))) (q (q (w 0x3c1c415882f104a 0x44293859b0afe 0x1e2c14c8ce68137 0x2a9c39783730eb2) (w 0x103a069c54914de 0x35041f88dc90baa 0xa64444875902b2 0x16ec3c586c90d9a)) (q (w 0x1f0c3d4868f08b2 0xd1c09280d30fd2 0x1e5404d87990022 0x15fc2be83b1077e) (w 0x1a746ab81250b36 0x10c1a38b1b0a4e 0x2d42dd409b8022 0x21243d582e5016b)))) (q (q (q (w 0x26c3f5885b104e 0x355c1df81250f2a 0x149c34e857d0c46 0xd1c58d8567096a) (w 0x84a04dc0110086 0xbc1df825d12a6 0x742069c0111636 0x22246a0841b00be)) (q (w 0x16ec22c86c91042 0x3f943f187bd0f4a 0x39e00880d3068e 0x1e0c17280b50ef9) (w 0x1e640088567096a 0x1e5458d8d570c46 0x494073878f0022 0x12d43118d570c42))) (q (q (w 0x10c1a38b1b0ace 0x195c01d80110136 0x38ea04dc043068e 0x29c2dd861b05be) (w 0x355439c88ab0da6 0x15fc34e85c10f2a 0x2d600885270b36 0x212441384111b81)) (q (w 0x1e641268125016a 0x355c1d883bf00be 0x15f42bf8fc51d26 0x149c2cd87030d3a) (w 0x1e5402183471636 0x15e205ac0110136 0x26c05a89f30372 0x4458d8043068e)))))) (q (q (q (q (q (w 0x149c02d80d28087 0x441f683bf0b9e 0x149c321869c8137 0x1da205ac0110086) (w 0x1a54030831d0cf2 0x34e00885530ade 0x106c1a78e2f0f15 0x4ac5e6824d1d6a)) (q (w 0x20c406981050896 0x1f8c41587bd104a 0x190c3c38da71636 0x2d404d80430c9e) (w 0x1d943c740d38022 0x17c03085c92046 0x26c2a98695106e 0x682073c0111b4e))) (q (q (w 0xd3c0ed85a10436 0x1c74386872f0b76 0x1d6424c849b0da6 0x21d424486f50dde) (w 0x3be00883730822 0x1d5c5d4831d1685 0xc7c750857f0b2e 0x44126869d1636)) (q (w 0x217442381b4821b 0x4341d880ef0f8a 0x93434e851f0822 0x38bc77040ef8022) (w 0x1e3c07787ef0f92 0x1df4006841b0f16 0x112c0958137049a 0x2c6c06980e7020a)))) (q (q (q (w 0x190c3c3869d1b4e 0x4405a80430c9e 0x154c030869481a7 0x34c73386870256) (w 0x10c05a864f1b4e 0x27c00640b58022 0x289c51f814d044e 0x369c34e852713e6)) (q (w 0x2c6c02180b50c86 0x2d4c5e140438022 0x1d540f084f707fe 0x2d6008812b0682) (w 0x42069c17d0efd 0x2c4c4c840e79852 0x44613831b0206 0x436148801081df))) (q (q (w 0x4208cc3310021 0xce4008411b8676 0x4860ff8010823b 0x42097c2070021) (w 0x1d1400841339636 0x4e609c801082fb 0x4209bc1370021 0x4d4008412b8256)) (q (w 0x4c60988010826b 0x420bfc3110021 0x49c0084191861a 0x47e08f8010824f) (w 0x42096c12d0021 0x48c00841a1866a 0x6c618980108247 0x420dac3170021))))) (q (q (q (q (w 0xc5400841cd8632 0x77e1a0801083b7 0x7da0fac31b0021 0x254400841f78076) (w 0x7e60fc801083ff 0x42100c2010021 0xa5400842078536 0x83618580108413)) (q (w 0x42109c33f0021 0x250c008421b867a 0x94649c80108463 0x42129ca650021) (w 0x237c008425d91b6 0x9ae577801084bf 0x188213ccb5f0021 0xc1c00842838076))) (q (q (w 0xa464a98010851f 0x4214ac31f0021 0x2784008429b864e 0xa963bc8010853b) (w 0x42155cc4d0021 0x2b9400842af99d6 0xb362f080108593 0x42081c1030021)) (q (w 0x348c00842d196ce 0xbae01d8d2085ab 0x4217bc36f0021 0xed400842fd9452) (w 0xc067e2801085ff 0x42182c4490021 0x267c00843079aae 0xc3668480108617)))) (q (q (q (w 0x42188cba30021 0x374c00843139baa 0xc5e44b8010862b 0x4218cc9e90021) (w 0x27d4008431b93e6 0xc8667f8010863f 0x42191c9ff0021 0x106c00843279b4e)) (q (w 0xcbe21180108653 0x42198ca370021 0x10c400843359472 0xcee21a80108673) (w 0x4219eca410021 0x29dc008433f8896 0xd4e5e680108683 0x421b7c9df0021))) (q (q (w 0xea400843758942 0xea647e8010871b 0x421dacc1b0021 0x12ec00843bd8956) (w 0xf3e27480108783 0x421e8c4f90021 0xd6c00843d58a42 0xf8e6c4801086b7)) (q (w 0x421f8c4d10021 0x14d400844058a9a 0x106629b8010881f 0x420c7c18f0021) (w 0x3dc4008441b9ba2 0x108e5138010883b 0x4217cc2f90021 0x2a64008442f8ade))))))) (q (q (q (q (q (w 0x10d641b80108863 0x4221ec9bb0021 0x163c00844458a5e 0x112e5b680108893) (w 0x42230cd350021 0x3fb4008446b8dfe 0x11de592801088e3 0x42240c59b0021)) (q (w 0x293c00844898bb2 0x12665688010891b 0x4224dcb0b0021 0xccc00844a18b76) (w 0x5260a480108667 0x42251c9410021 0x16c00844a5960a 0x12ae313801080b7))) (q (q (w 0x420f0c1e10021 0x18ac00844bb9a2a 0x5360a68010898b 0x42263c6fb0021) (w 0xa3400844d19a96 0x137e56a8010851b 0x42272cadd0021 0x3b1400844e9a04e)) (q (w 0x13e6531801089d7 0x421e6c3cd0021 0x73c00845078a2e 0x14265718010839f) (w 0x420a9c1530021 0xcdc008451395f2 0xa1e1438010866f 0x42231c4630021)))) (q (q (q (w 0xe5400845158dee 0x145e57d8010872b 0x42290c58b0021 0x62400841b98372) (w 0x14be58080108313 0x4229acb070021 0x1a5400845378c0a 0xbe01780108a77)) (q (w 0x422a6c5e50021 0x9c4008454f8d3a 0x15be576801084e3 0x4205dc0bb0021) (w 0x130c008432b8656 0xb6616c80108987 0x42034c0690021 0x12c400845798c36))) (q (q (w 0x138627080108963 0x122bec6b30021 0x1f6c00840058076 0x163e34980108b17) (w 0x422cdcc270021 0x27ac008459d8d62 0x168636580108b3f 0x42065c0cb0021)) (q (w 0x1b5c008426784ce 0x8f611e80108b4f 0x4211fc23f0021 0x110c00840d981b2) (w 0x2b605680108887 0x420b4c1690021 0x335c00845b59196 0x170636e80108b77))))) (q (q (q (q (w 0x42241c4830021 0x255c00845cf8e06 0x27e04f80108bab 0x4200ec01d0021) (w 0x89400842a7854e 0x175e4ea8010844b 0x422ecc93f0021 0x1d5400841d183a2)) (q (w 0x154e2a980108bc3 0x4201bc03b006d 0x3434008403b8a02 0x12be25780108a03) (w 0x4225ec4bd0021 0x161c008415582aa 0x179647880108b0f 0x4223cc4790021))) (q (q (w 0x1164008436186c2 0x116672581a88023 0x10c5bc4605860a 0x31cc2e386408c13) (w 0x78427b84fb07fe 0x18a0f0c12b03be 0x2aaa031c9dd0c66 0x18c0f389a906fa)) (q (w 0x2e4432c81bb09f6 0x2cc00681a902fe 0x10c29284b1050e 0x18e10081f90c12) (w 0x14bc2078fa30cb1 0xfc609581a107e2 0x16840be84570ad9 0x6a47ce865909ef)))) (w 0x13ee10081f90a5e 0x18c059817f0cae 0x18e30480430a4a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15704932439),(2,47521726481593261853056374341737005062),(5,8670956120620299018355),(8,581858114999034308788169736223),(9,11843354666614263267366),(10,105563586428961),(11,124836680667673518697349151),(13,14161666199),(14,12282208411),(15,1695927),(23,1035941725963640878),(25,1085495068377850032),(26,8855301933380123099169),(27,8782565635006296249892509514383366),(28,6125438744705404038538038238920710),(29,86446866464004036719018015),(32,15705260215),(33,72544220182543468267290670),(35,14698537099),(37,626468692793686942745235603503),(39,2072640),(40,15101255872),(41,1058466319291236430),(42,105563720646689),(43,1058469619772219438),(44,1139545409791606890),(45,12281856078),(48,79724190687278),(49,41210936217157394458699361371064352814),(50,100949475365900790123454481),(51,11806425149669825126432),(52,117661637206151),(53,11437445227251558113302),(54,7464513553994379998260925821222956),(56,10551893424771143294983),(57,118211594469399),(59,1022603459960624828984276213807),(60,79724190720046),(61,11437499269896189689875),(63,2535600811265664009480567834206240),(65,87420906364974),(66,1761313),(67,113809185431598),(68,87420772114478),(69,8338914727844826472562),(70,113809051181102),(71,87420772081710),(72,309519165923789312967666040849),(73,5801311425435917693062990772035606),(74,6775072593529606585026371066912782),(75,76171182131343340499517486),(77,1058472370967797806),(78,927828394321764399),(79,136901479989383),(80,1062978720179241074),(81,15200626076827051622417),(82,1058472921126355058),(83,9150666050926625734753),(84,1843415),(85,56831271701751985495269591423446990870),(86,1040426082593824814),(87,19647110820264355939172366),(88,7932924208294592069678),(89,1917106),(90,9335169514414970069149),(91,7600878292668978028559),(93,76170997470221978421116974),(94,8486470661088258187311),(95,2454456322406842484918067816349728),(96,20106885910747251165523153251834912824),(97,97318121644078),(99,71032915266509249379713071),(100,11806997106822568337440),(101,66497856874319423049252979),(105,86867928424477),(108,968361341395034226),(110,1040451924875534483),(114,623996741871657917279189745710),(115,120409476645021),(116,874050957662197947152369704974),(118,1085494515131858990),(119,579422134675060176569446064174),(120,8523409192380924551282),(126,7674777888648294653999),(127,76472638710391065552306209),(128,127008090284239),(129,819739803905843246),(131,1841989291971141638),(132,968390482009923719),(133,1044962121572868231),(134,12148170866),(135,1382810917751983999916422046837730521983148064),(136,115461137539186),(137,39881383643373515845804563701952872480),(138,279806791481530298336880934944),(139,990912328638914707),(140,12953559221),(141,16980091061),(142,12685058205),(143,10671595675),(144,15772000427),(145,10537361555),(146,1008911880251736097),(147,10537361547),(148,968387729405567022),(149,14698127515),(150,10671579283),(151,15771984011),(152,10671579275),(153,15771983918),(154,14698143899),(155,14698111123),(156,14698111115),(157,8265069192108837552161),(160,1058472920589369458),(161,76171182131347190535766170),(162,765690009562390577),(163,794823699591872109683300106262),(164,824257148502597678),(165,9187464955237143470126),(166,986392234055393326),(167,8671005642624014049326),(169,1139510772894089331),(170,103366442541170),(171,66498484158208914712928410),(172,3449209),(174,34155991763765507513384977),(178,16624574865262352122691598),(179,871582331249567648130047606816),(180,8523359626942741372974),(181,1040430481513177223),(182,871584749913124859494865272864),(188,8855301933377975492641),(189,1080969475833340048),(190,98415552807026),(191,12013887643),(192,1042382087327481035551121268758),(194,1058466323049865370),(195,85771571437601),(196,1139539913844285554),(197,1017933926738837618),(199,12953313437),(200,12685041819),(203,6774919088358833793343727323439168),(204,66498041368780108440174737),(208,12953559197),(214,1044962120431624238),(216,12617924778),(217,128452537762139101943423050),(218,12617859226),(220,1058446529088340014),(221,92919940833326),(222,127004935774254),(226,100616522227758),(227,2676402517832554721605746827930548761656786976),(228,127004801294382),(230,103366039781530),(231,100614911615090),(232,8671005642622873157678),(233,4766908537161725260207902129643542),(235,4612122915974116999197),(236,792727002435403815),(237,12617924762),(238,127006882013353),(239,16980091037),(240,626470204061641925474833899634),(241,1121523315238363278),(242,9298240006267967594703),(244,8265006123571105611809),(246,9150666051479267647654),(249,41875428490876227125304793127796867098),(250,11946770586),(251,1342130966025822218),(252,11611234350),(253,8671005642625155178542),(254,12618608887587232473170),(255,12282388594),(256,11476754478),(257,9298167925029865488417),(258,131957033476273),(259,12013690994),(260,12282388627),(261,100616656707630),(262,12685041835),(264,91277921235013572783104045),(265,16980091053),(266,1139528365683449910),(267,68457675951880885720917222853313921056),(268,542281209981927381692559122446),(269,12684992669),(270,4766908537162942745316768503562271),(271,1396198901304148006),(273,19647258394225192691089440),(274,8670798477591716356242),(276,138551350943808),(277,1786049),(279,871584749913088770774127009824),(280,10671579270),(281,63774047033422727061168154),(282,11142342363015744405542),(286,846761401334513710),(287,123709756686493),(288,94019452526638),(289,1139528917520367730),(290,74962071826276326244540623),(291,66196621651694781310591023),(292,833264898251276334),(293,58492968992901483835211836577024311318),(295,510065451919045489337372631072),(296,12617924747),(297,8670992152169519923359),(299,9150666050929377599622),(300,579425459663930110096941596806),(301,1080990362527203433),(302,1058446528081911922),(303,100616455241842),(304,581901339336528359999671418926),(305,1058472369222688814),(306,8671005642624953622574),(307,1085493966248714286),(308,1581239),(309,106114818760861),(310,8302025743848803926161),(311,106114751537198),(312,9298217485518836449326),(313,132503030603822),(314,9150512881256066441231),(315,569469042572393745457619320846),(316,129207382007947),(317,1080969475564634159),(318,57127316186261854995341326),(321,1837536825339363418),(323,1917109),(324,97024819964834275916177430),(325,123155906789409),(326,8892154900677513232430),(327,8486331036854419079215),(328,120410080436338),(329,716157013214765191),(330,129758144315438),(331,1058472919313989746),(332,14429347855),(333,8375614537016328380462),(334,120960977617043),(335,819754100241612915),(336,41210936224587150240700897138117329011),(337,9150593972440189042721),(338,93468824330354),(339,100616723734642),(341,12617859219),(342,2454451365810391832186183173267483),(343,9298240006267967193242),(344,9150666051477992169518),(345,103916131229862),(346,1040424983082360878),(347,8117553767071521751154),(349,118211392356441),(351,5755947154283021475896),(356,120410617757835),(358,136904365744242),(359,9298212978620606193695),(360,139101174317210),(362,120409141100703),(364,1017933376915955826),(369,896304297448423559),(372,103915459821614),(373,1008893738108371040),(375,36573843362474465589395478),(376,1117019163707097185),(378,136352328261814),(379,103365905563694),(380,846776797584769139),(382,106114483306650),(383,8670987648019867975726),(384,129203757498414),(385,62871780463811778883747887),(386,95118091730990),(387,139102919147677),(388,945830146903646297),(389,12416622746),(390,12416622762),(391,127247965455200005283831830),(392,100617327837352),(393,824252201572737178),(394,129207314825355),(395,12617703571),(396,134155586691186),(397,103366375325810),(399,101167352037490),(400,120410080772243),(401,134154512949362),(402,1761376),(403,129208053096587),(404,8670956121168444014638),(405,136904835522726),(407,103365704048686),(408,139103388999794),(409,12953428014),(410,1135031363327942770),(411,8670987648019868229678),(412,101716369686574),(413,1099006961804787759),(414,124259511984242),(415,986385086827159598),(416,120960977100914),(417,1042382087290700146190479450150),(420,70730204160225929273098286),(421,8523413684433464639535),(425,14698111110),(426,8080642274971020574766),(427,1058442679187234862),(428,132504104607790),(429,7084261378266736893985),(430,134150553231474),(432,1058452027116593198),(433,216059672625224),(436,127008022642802),(439,16980091048),(440,8006855318471955243054),(442,1058437181629063214),(443,932344090925940851),(451,1058472920454586482),(454,95117487751214),(456,71032952232041246001872943),(457,138553096323126),(458,8486331036853211119663),(459,968374537145335943),(461,101716235460654),(462,986402131404865678),(463,87420973473838),(464,1040455770146414638),(465,9335110967620418527346),(467,279805884750227058271423963150),(468,10537361542),(469,5030592244435372884401791496732807),(470,1117016967099867250),(471,11806425149669892284448),(473,39881586512057762335782982190780121114),(474,12684951709),(476,1058472920454709362),(478,8486326515110568149039),(480,1035946124077326383),(485,1139547610090717298),(486,53801368229771473083162638),(487,1035928529676689455),(488,8670793958046955520046),(489,1085496717980573742),(490,87421241876526),(492,8265006121922577219617),(494,995415378242396298),(495,129207784546474),(496,7600878300365559554063),(497,101167351980179),(498,8486511185786645037089),(499,76171477238713925323776114),(500,9150449851754554531870),(503,972895731307823218),(504,8080606255521058406446),(507,98967925956654),(508,932332544376094766),(509,6789226065277897228334),(510,96767157788718),(511,1139531116342124698),(512,127008022347799),(514,11806681854848652394528),(516,1062978716487999534),(517,817074581993870206836018864138),(518,792726452680319022),(519,846769099258085422),(521,37782879903088132489469969),(522,34155954825249060334985233),(523,8043645193034236928064),(524,129207449002030),(525,120960977551517),(526,129207784521867),(527,1058472921126330575),(528,1544765462205054998),(529,100616723710066),(530,123709286916303),(531,1917111),(533,1085491219147604110),(535,129205233991726),(536,129204562944139),(537,127008760848519),(538,129204562903086),(539,123707272192023),(540,1080987069898670224),(541,12987016787981905813536),(542,120960977617055),(544,19647258430245742634549270),(545,14429708334),(546,1058470168857100334),(548,98966717947950),(549,986388935117963421),(550,120410819158130),(551,9150643533480057020530),(552,120410953375858),(554,118211661160562),(555,120410684416114),(556,810742502336348206),(557,963886882650996851),(558,74962256293718160435232903),(559,9150580471538992431218),(560,120960977551519),(561,124259243548786),(563,100617193595030),(564,1121523314097201198),(565,120409141018783),(566,16926990841650492131721238),(567,7261870192064704909931283600498710),(568,106114281873562),(570,1040449724912812182),(571,1058466322848481437),(572,708172730073229160141054795798),(574,100948589850123809736286222),(576,129758144512046),(577,1080993118688264238),(580,1139543212648316974),(581,26297162157928485549760538),(582,129205234171950),(584,932338592495231022),(588,103366375194738),(589,129203958825006),(592,11806974588824431476768),(593,8670789457197181001843),(594,120960977658003),(595,1053936882281472047),(596,1099006967107215474),(597,120408469757998),(598,136903762043084),(599,1058445979601313907),(600,1917075),(603,9150666051479267237934),(605,139103993348269),(606,9298240006268302483570),(607,8486326520609804279855),(609,100615985356846),(610,986388934379495470),(611,136901547188390),(616,16711606451),(617,871582331471153756995930783776),(618,2040026),(619,8043645194136902647841),(620,1135030266030686301),(621,1085468126920122414),(622,927828394523099279),(623,100615649935474),(624,1058472915756965934),(625,720663361889591342),(626,819748601005752435),(628,1135030261802688605),(629,132506923581613),(632,1843286),(633,1085496713215565870),(634,1139534415481421978),(635,68312389252322244730699822),(636,120409141166239),(637,559615094083437120464136060974),(638,41210611604507597074156980532410581022),(639,871582331028445444661406564384),(640,1139511322582794408),(641,103366957998188231465033759),(643,53801368292831764477640735),(644,109413688991858),(648,1445708812606111776),(649,1040440377856041074),(650,134155116634226),(651,7896134315035445354610),(652,70730241089747271422132338),(656,8670866018390040985646),(657,129208120270962),(659,15436898419),(660,15705333875),(663,106115020046450),(665,108202698242195238399959087),(666,106115020177522),(667,1049439330035351702),(669,8670663344861400154158),(674,1121523315976249390),(677,279803768576604373966018437152),(678,87421308985390),(679,1135039063265132590),(680,720663361889640494),(681,129202952192046),(684,8523220008206661992494),(687,9150666052579047956630),(688,138554170261582),(689,8671010164365583343730),(692,7822356349788487794823),(693,8486326530504804917295),(694,124258908258418),(695,120409476710557),(697,299607786041985620508739362830),(700,129202750808110),(702,1040432129304059950),(704,8671010155020405497970),(705,96767426256942),(706,9298240006267967348906),(707,103364764524658),(708,72846451511323793389076526),(709,136354609651826),(711,1040432131183296558),(713,571992983282032842037309366318),(714,1135037413930401981),(716,932333094467485742),(717,12148097178),(718,1139539910623338610),(719,120408470012063),(720,94018043166766),(722,1053963273782313099),(723,8671010126431492587566),(724,1135036313881682090),(727,1121520566727778418),(729,71032915262005098922950770),(730,1058466873409642653),(731,2454456322406842629050850762940448),(733,123705729720470),(736,124258706415662),(737,765704855117422638),(738,134705409581170),(740,124808731189362),(741,134155586912370),(742,134155586650226),(743,8670987648568080523310),(744,123698749366295),(746,100617327558790),(747,120410953302163),(748,120407194779790),(749,9150666030035837517881),(750,139104933027954),(751,1058470171138678830),(752,139102919409821),(753,277330306866150151540777033775),(754,139100167577754),(755,1085494515199189038),(756,869293696008683566),(757,26296165943667166837727258),(758,6490985149463174689204974150713376),(761,1022607993285230248612063797330),(762,1020099166546597742856454406176),(763,871584749544235018415329902624),(767,871584748658291338996532043808),(768,12987052816778924843040),(770,810741401750978606),(771,968387731620216967),(772,72544035688078380534489134),(778,26296202859673312393682958),(786,1040445324785672238),(790,888878731603387024313852297264),(791,1040432681274720302),(792,76170370280908074770505759),(794,136355885252797),(812,932341891231440942),(813,100615985488010),(814,15201234115009588887584),(815,932338592495321134),(816,213308745809960),(818,8855301933380122583070),(819,222652312666118),(821,792726452881645614),(822,131954280636463),(824,130869134851607621483626527),(825,3547439),(826,579425459663898571157533876270),(829,1072111387911702669827462397966),(830,932341891030114350),(831,8523220006007638736942),(832,8486322022506594091054),(833,96768164479022),(834,8154429267762761384050),(835,1008911880251637793),(836,8486470661086043594866),(839,9150593972441799458873),(840,3547423),(843,2072696),(845,3186983),(847,3186987),(850,1085496717980950733),(852,12987471686730588627024),(854,3481903),(858,1135010470526083118),(859,1085496714423746606),(861,3449143),(862,1400676665629884454),(864,3547447),(867,195611150781955346336275677201),(873,3547457),(874,115462613713011),(877,8265069173412978876431),(879,8080642294215360282803),(882,103915929870504),(883,8855364983772758269967),(884,97317987409966),(886,106390084357094681826557981),(888,3481935),(889,3514703),(892,36572404390318332344270870),(894,3383639),(899,1139531116678127770),(903,1040437628204556334),(905,704545),(906,819742553691799585),(909,1040455771018895529),(910,3449191),(911,1058466322847948881),(921,7084369466306188484638),(926,8080637785666051260531),(935,4462672361673624434188937089769486),(940,3383631),(942,103367622153040725921095702),(946,542281211494560396289652293646),(971,9150449851753615007760),(986,1013423728900579470),(1001,1843324),(1010,9150593984536427307062),(1049,138554170146880),(1054,138553901924454),(1055,9298276029016866521177),(1057,9298212981920081043527),(1061,15033958433),(1063,1040455772025577518),(1072,981871590655615111),(1073,138555110015096),(1075,886437612163876186140134916160),(1079,124255217016946),(1081,1135043461982617785),(1084,118211527385238),(1089,3383655),(1090,2941249),(1091,9150621011627119288416),(1092,3383583),(1094,1445673074652561430),(1095,1117024664621293736),(1097,126451958292585),(1098,9150666051479267770566),(1101,37480722275694266527842348),(1104,1117015867454554321),(1105,14508844018487257410519054),(1106,1117024664621293735),(1107,1058473471284658290),(1108,100949475365906288218857486),(1109,2072672),(1110,3383599),(1113,29319698112917294823981078),(1116,986406529451376754),(1120,279803768576604364068803043350),(1121,1103499570611110003),(1127,2064499),(1128,1040455768535589002),(1130,1017933926604423282),(1132,9298276030116244635762),(1136,9334998371030180708458),(1138,1044962122311065646),(1139,8855365002463449587776),(1140,1139543212648317130),(1142,19647258394216945615552526),(1146,3514721),(1152,1139534964968824946),(1155,124259646742642),(1157,34154552733070276633559054),(1160,3383607),(1164,195611453197918226425913270294),(1165,3449175),(1166,2810143),(1167,26599578080260235488083990),(1168,123153624596544),(1169,2547999),(1171,124259109585010),(1172,1121520566459342962),(1182,1589806406616612896),(1194,1139547610090455154),(1196,8670983144970533838963),(1197,19647258394225192422604814),(1198,74962256311735308865028210),(1199,116010826260627),(1201,34155733468823776454246414),(1202,1058472920119394418),(1203,1085494517078237230),(1207,846820507706706249576388157522),(1213,19647110820264355939139598),(1216,76170591763467142023053466),(1217,3481969),(1218,911198830801286066893874798640),(1219,1017933926738862194),(1223,8634058125027579117706),(1224,8634062630277010899082),(1226,932332543839166602),(1228,968387732895285383),(1235,1135043461982617789),(1237,134705007009907),(1238,113810124955694),(1242,138552827338838),(1243,279805582297415733729571758112),(1244,136343804387383),(1248,71032952232058840738758770),(1250,968374537144442910),(1251,129207784136843),(1252,1058466322848465038),(1253,129207784038539),(1254,931005871429744064899861381174),(1256,986407080079450226),(1257,1139531116342493384),(1260,8634062628074900676755),(1261,19647258430258388293386262),(1262,1099002568590942322),(1270,138554170064950),(1272,1080969473349263407),(1275,8486470663288824971407),(1276,8486470663288824971398),(1277,8486466157489234174016),(1278,1139534962686836850),(1282,118211594215559),(1287,123709622509772),(1288,986406527370879090),(1289,911198831170329078187952701488),(1291,31435871654542306642878486),(1295,136355885326525),(1296,96768432914478),(1297,1042382087290659613793833115686),(1298,986406526230118514),(1301,126447528566823),(1302,1013397337668722827),(1303,1040428282355720238),(1305,977398780709625990),(1309,1044962120432017454),(1310,986407080079573106),(1318,26599578134303431016497166),(1320,8338910223695174844530),(1321,255041945254986797511415685137),(1323,120410617782426),(1325,127007620407462),(1326,255041945254986797511415685134),(1327,16926990841650492131688462),(1328,11806479192865420607517),(1331,34155733486843123370377230),(1336,29319698112917294823981070),(1338,1040449725517127830),(1340,1013413832088191132),(1342,114363102093451),(1343,1139539913509396685),(1345,29319698112943136233275424),(1347,26296202859679909463449626),(1348,26599578080272879938953242),(1350,1085494518957400233),(1358,623994324019964650324212531314),(1360,968389382498762887),(1366,1917121),(1367,111225344855148633803726895),(1371,10551929453568162258970),(1372,2040042),(1374,13208413754460270772294),(1376,542278793642921171429886263318),(1383,1058473471284396146),(1385,57128054056024804384047118),(1387,1058469622188753101),(1389,29319845722928921377816598),(1392,139103052914721),(1395,11437373169657520209951),(1400,100949475365906288218857546),(1401,98416425255046),(1406,24181431311140196295327758),(1407,8634058125577939419334),(1412,1058472916428152946),(1416,34155069322960886986653713),(1417,950359589014364275),(1418,7261672152790878712977948169396254),(1419,9150593985088197378198),(1420,7261716728910819167369514036420638),(1424,871577493332486215196691660830),(1429,986406525491798130),(1431,120960976576587),(1433,34155991687204313848217632),(1434,118211594018951),(1437,827042477460455760500823244872),(1439,11806461178467179749408),(1440,136354476007629),(1442,1121523315976626377),(1452,1040445326731919498),(1457,127008761258150),(1458,299615645461810701747874029590),(1460,4543710409148386094868209466605594),(1465,29319845686869884500394006),(1466,14508844018487257410486286),(1468,1917043),(1475,968361341193699466),(1480,113809051148334),(1482,1040450275608289415),(1488,85221950218374),(1490,85771571175457),(1493,986403230916870298),(1500,8301976199303757439023),(1508,10551929453568162258958),(1511,279803768724178316658479456278),(1523,12987052816778589241376),(1527,1040449725315375251),(1537,747778050492341194612722188326),(1542,42041784819369028507202486142413168672),(1544,128657491673142),(1545,936862535235395630),(1548,279798327561762288056119066655),(1575,10403111055),(1576,1008893188419747873),(1579,972895730300936330),(1580,8523382168583801094294),(1581,986406526565638286),(1583,9298023808193931911324),(1591,96718677764131256539545629),(1599,1135039063399309484),(1606,1058470171944542378),(1614,127008760782983),(1616,34154552751084675411476494),(1618,932332544376094855),(1620,117659959222411),(1621,8671010166567827783815),(1623,824246153319137418),(1627,8486511180284925698087),(1630,1040445877024710791),(1634,123159933067360),(1635,138553499271264),(1638,138554573013104),(1639,138553096405056),(1641,100949106403997718168330257),(1642,1058469622188712090),(1647,2064602),(1649,26296202859679909463449614),(1650,138553096126494),(1652,8855365002462174257199),(1655,7600923336362504347663),(1658,1040432130646196270),(1662,69520872336584250657857686),(1666,136352328237113),(1672,995415378779332754),(1673,118761685377159),(1679,1135026963334570077),(1682,131945757810735),(1689,9298167906338033598497),(1697,7969961829223346978962),(1715,1058466322579603590),(1718,981901830581215370),(1722,136354474958935),(1723,136354475982937),(1726,12322780866295170981919),(1734,9298167934925336166493),(1735,8855364996965891448886),(1736,12987016787981637378080),(1738,1058466322848104590),(1739,7140032177226189398194071995605024),(1740,123155906691105),(1743,933474495296642634549762899982),(1752,9298240006267967209642),(1755,8634098664021563957402),(1756,8043492070650799120522),(1759,7600770212331275804806),(1762,279803768576604378913216659487),(1764,13872496542763753201720),(1777,101167351849095),(1780,8265123235304366096417),(1781,123158188507169),(1787,968375087236694151),(1795,8486430115490425069607),(1796,1008911873942495263),(1802,117659959279639),(1804,9150620988537844391975),(1807,11437373169657520111647),(1808,968372336846889098),(1809,132503030833198),(1819,11806425149670160719904),(1824,23878056036510077672480790),(1828,132503030800430),(1829,93469830922286),(1837,8855328947281171587153),(1843,105563720744993),(1846,8523413693231168536719),(1847,15053002578592818323462),(1852,1058466322915647623),(1853,8892389113697330872488),(1854,7600923336367873310753),(1860,10588940058399664103456),(1861,8486515704233438339277),(1863,11437733493362508881970),(1865,96768433111086),(1866,824246703410520199),(1872,129206173704365),(1874,16913350874),(1876,138554170409056),(1883,108202661326189092844003375),(1887,136351656190009),(1889,86867257516055),(1891,10551893420373096783894),(1892,9335110971468507898056),(1893,1040455772226789511),(1894,16926990787607296603275286),(1897,792727003308638254),(1905,279803768724178326555694850080),(1909,8855364983771751915550),(1911,792357796324418850233786949664),(1914,8486322025807008301102),(1919,138554573144176),(1923,9150512902143969075257),(1926,128657894621280),(1939,138554169868318),(1941,138553096011792),(1947,11807033199941621514272),(1948,1917146),(1950,86871888371745),(1957,9298275991627162722397),(1959,113252852031503),(1960,2064475),(1962,2064618),(1965,12987588805058301231136),(1967,747788327321254800621033611302),(1980,138553498427488),(1981,138555109884024),(1983,111225787599529899735916561),(1990,932332544376094859),(1998,106114751733806),(1999,74962256293718160435380270),(2000,1040432681274703918),(2001,106114953125934),(2004,138554572169328),(2005,138555109081203),(2012,138549069242398),(2017,93469629595694),(2020,1499200),(2021,15827815375333176762400),(2025,132503232192558),(2029,8855473083357954695207),(2031,11843201539279130247199),(2032,34155991687204313848209440),(2033,1843418),(2034,9150512907648506642489),(2039,279807093454649707523289243680),(2051,1058466322848489614),(2052,871610736541923756916582121486),(2056,1785971),(2062,123159932985440),(2064,9298239982621621100591),(2065,1080987069696835665),(2066,61150978801173621121371667219259719712),(2074,97318390079534),(2081,127005875298350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546950 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x215442e8f7f0ee1 0x314243852d102a 0x1bf44c185a3000a 0x1c343888691006e) (w 0x14345b9813f0e2e 0x6c26484cf0a0a 0xdac1be802d1cb6 0x3ac0bf839d076e)) (q (w 0x3bfc7548f270166 0x9340f380c313da 0x52c32c81bb0f16 0xcf4006800f1722) (w 0xb342d781a90c86 0x149425a80630c9e 0x8040fc86090086 0x62c0bf8518800b))) (q (q (w 0x12742f9870c805b 0x2974417406397ce 0x408c031885b04ea 0x4fe061866a818b) (w 0x18c3f980c50f99 0x10fc455813f2046 0x340d4817f1322 0x7e425882870166)) (q (w 0x804002802d0f16 0x18e02185250c12 0x210c24e82ad1511 0x3aa42b08f2710c6) (w 0x1e2c03189ed1dfe 0x18241008005005a 0x10c55c80430a4a 0x5f41b889d0800b)))) (q (q (q (w 0x18e023818b1202 0x35dc70a88b30efd 0xc1420381051156 0x2e4401584590806) (w 0xa1c059817d0cbe 0x149403186430962 0x11c00286090086 0x22c1f3800c80c7)) (q (w 0x18c7aa408b88a2 0x28147e140638086 0x316228817d1656 0x4e42d2863d0479) (w 0x11444ee80c5000e 0x2cc00286090a4a 0x2cbc24540c58086 0x133c42d837315e2))) (q (q (w 0x1bc438685ff0496 0x22242ed8fe51236 0x2adc543868b0d1a 0xdcc08a414b81d6) (w 0x1f8c3f687e50a92 0x1e2c3f787f30fd6 0xfa424e80c0822b 0x1ef43e287cd1dd6)) (q (w 0x27ec54140c18f92 0x1be41d8880d11ce 0x6d424e831d1582 0x52c07581050f32) (w 0xa0425a81150182 0x6d2060c78b0166 0x1be45b4831d020a 0x2144409868f01d6))))) (q (q (q (q (w 0xa0406087e90f86 0x762060c78b0166 0x190c060414b80be 0x182402180c50c92) (w 0x1692002c063000a 0x114404585ef120e 0xb2a031c98713ba 0x1a440758bc90296)) (q (w 0x147aa408b8d82 0x78418340058086 0x3cf2060c6491cce 0x3aa479382cf07e2) (w 0x10c30480050182 0x192405a8e668183 0x3140218f54818b 0x34ca060c0050182))) (q (q (w 0x1e4c32480e70c1e 0x1402180c11bd6 0x3043278dea8183 0x2e443034005800a) (w 0x109c002406980d2 0x82c26340058086 0x392432c404385e6 0x216c281882e8183)) (q (w 0x25bc3f2849d0f9a 0x4cc05940c58f16 0x7660998b788297 0x1a444f68bc91e4d) (w 0x294c3b741e18e0a 0x1fa43e18849104a 0x1e2c32281e1018a 0x2644016805f087e)))) (q (q (q (w 0x3f4c09f80c1081a 0x7640be810d081e 0x14940a5817f041a 0xb600281330402) (w 0x142938489119d 0x1f8455b87ba8183 0x4fe3698691069e 0x1f0c34780111025)) (q (w 0x4fc38b8d970fd2 0xdbc00683290f16 0x9341ac82731c92 0x4140958137029a) (w 0x6c40fa84ab063a 0x6ec193853a8023 0x3f4c0d48e931da6 0x304008810d040e))) (q (q (w 0xb400282670136 0x1e3a060cb790023 0x10fc32281e1018a 0xd54024878b0592) (w 0x6ec02f800d005e 0x3f4c0d48e931442 0x304059810d040e 0x14133802d0022)) (q (w 0x443298dea8023 0x192c0024011800a 0x149c2e740118022 0x4cc21a8423051a) (w 0x15e40e282d2805b 0xdbc1a2830d001a 0xcfc71183110362 0x112c0168139026e)))))) (q (q (q (q (q (w 0x109c134813309b6 0x160088005005b 0x19f4008c02b131d 0x1480840c19722) (w 0x140998f388297 0x84c0dd81a8829b 0x166c0da800d0cbe 0x52c017814d054a)) (q (w 0x408c28885ec83c3 0x3403087870612 0x172431c82950092 0x1e5418e8553066e) (w 0xa943cc81e11e72 0x6a4168812503ea 0x84c2cd800503be 0x79e0a5814d036a))) (q (q (w 0x30c78683570a75 0x221c40981130b86 0x6a40f3884d0d1e 0x6d40ef8213024a) (w 0x7840a682d10b36 0x3a92089c14b000a 0x53608980050266 0x166c0068b910c09)) (q (w 0xbc0a681e1854a 0x23d426941e78296 0x14c4006872106ae 0x3a4c28f81ab0376) (w 0x333441e854f0a92 0x3e8c68f81a91e72 0x44c002847105fa 0x166c152879903ce)))) (q (q (q (w 0x44c32b814b029a 0x79e238828a8377 0x79c10186111bd1 0x44c002814d0376) (w 0x5fc05941138f1e 0x6ee0898133029b 0x5f432f8b910021 0x28a008c1b10556)) (q (w 0xea479588891a3e 0x17c5c8808702c2 0x3ce41388ccd19ca 0x3852051c1050c92) (w 0x37c094c1d10252 0x4140b0815f00be 0x4f406a88e083cf 0x284a09ec1b103be))) (q (q (w 0x93420184070bea 0x197c7698b910056 0x260c09e820702fa 0x1e64017868d1112) (w 0x92e08684588407 0x1d7c0438265027a 0xfa43dd854902ba 0xbc10181e70f8a)) (q (w 0x1e5432b85670f32 0x44c05190110376 0x64405940a3800a 0x40440518011027b) (w 0x6ec0178113000a 0x99412581b08147 0x49434381df010e 0xea4628415d8c92))))) (q (q (q (q (w 0xa2a0c8cb91010e 0xfdc06041e78342 0x494343835b023a 0x46002801103ce) (w 0x60c0f3c271199d 0x440ae8ce50322 0xbc0dd80a32022 0xbfa008c113000a)) (q (w 0x17240d840a3938e 0x74424d8a0506de 0xec02f878b0602 0x20320aec13302c2) (w 0x77c59f84170876 0x10641e34183863a 0x15fc14a8641009a 0x6c412685c5130a))) (q (q (w 0x1b243868183091a 0x57434688891306 0x19240518133020a 0x6a408681b0809b) (w 0x2dc24d826506de 0x3a220aec13300be 0x57457e81610972 0x1346c787e70fc6)) (q (w 0x934246404d820a 0x15240878b33063a 0x1f1477583e90f76 0x159c02687b70f7a) (w 0x1e6432487950c46 0x347c386816c809b 0xd8444480cd0d12 0x17c7ce81611da6)))) (q (q (q (w 0x14d413182710352 0x339432b8133020a 0x440898005009a 0x1360028f390296) (w 0x2b6c38084b90365 0xdcc3bf80eb0eba 0x5e409d849d0822 0x1c4c15183e51bd2)) (q (w 0x4402687830456 0x46321878f000a 0x1366dc85790751 0x46008800519bd) (w 0x58c082805f0aa5 0x191466f410f82be 0x4600280110227 0xa0432f89111d1d))) (q (q (w 0x10140d882ab0d92 0x1a4178413b85ca 0xbfc00382f080d3 0x1480e400780d2) (w 0x440028527000e 0x21cc6b68588800f 0x35416b83230572 0x195c279800d1b72)) (q (w 0xa9c1f6886106de 0x7fc21181b90636 0x14099800700b6 0x14020801104d2) (w 0x21c1c640078022 0x6a417684c680d3 0x57602181f90482 0x27e0fc809f0b41))))))) (q (q (q (q (q (q (w 0x57e0d48213065d 0x5841a7805f0289 0x18443e08811028b 0x10ec38b86d30d22) (w 0x1e6c082831d09b2 0x190c21a831b054e 0x7fc02d82690266 0x3a920b6c64b0f2a)) (q (w 0x140b6852512aa 0x44003814b03fe 0x20ec3218f508297 0x37ac00380050296) (w 0x2ea002c01104d2 0x45c0b7865302a2 0x2c4c06786390b2e 0x120421784e50b36))) (q (q (w 0x4cc222843507be 0x1e2938b79026a 0xb8c12c4011800a 0x110c4d6802f0692) (w 0x460089010822f 0x53c29d808f0aa5 0xffc0a38ea88297 0x9346bb819d1e6e)) (q (w 0x5f40d483fd0186 0x6c3c3856d021a 0xfe418284fb01be 0x26b402381e10b32) (w 0x52c29284430f16 0x51e0028011026a 0x10820a8c4431aed 0x176468281fd01be)))) (q (q (q (w 0x26440be843f011e 0x4d40a584430f16 0x32a41ea416d8502 0x1924322811502da) (w 0x52c0a880b3028e 0x142218011026a 0x194c224816c822b 0x1bf43868d911dfe)) (q (w 0x27b4421843f08fe 0x54408a856111b2 0x1e2c46a80b3050e 0x4d40a585250886) (w 0x1e3c0a380050022 0x5c44ec839e822b 0x52c08a81770b32 0x4560088005026a))) (q (q (w 0x284a0a3c2e50941 0x304c20386490c8a 0x79c0a789ad0a42 0x1c443698983028e) (w 0x45422186a90e2e 0x4b4769824d0f06 0x33f43cc80110296 0x1a042bc8e4b0922)) (q (w 0x148460984070266 0x1e3c002814f135a 0x3a841ee8640828f 0x4342e281a90b1a) (w 0x10120a8c36f0362 0x333c38b82e50da6 0x331c0998f7b0c02 0x126c0a884d904e2))))) (q (q (q (q (w 0x51c051800d011e 0x52c08f812d1da6 0x1e2c3c18133029e 0x45400880050886) (w 0x51c08a8f38828f 0x5b6324884a828f 0x7a40be826b030d 0x15440b884e3011e)) (q (w 0x140a381770022 0x45c2bc82608023 0x3a942bc81d0822f 0x47c0c3808302e6) (w 0x5b40bb81150022 0x5ca008c005028e 0x1e3a08ac9ad022e 0xb412b40118022))) (q (q (w 0xb60088005098a 0xbc4079808f02e9 0x714808825e822f 0x4c4096800d01e6) (w 0x2242ea4117822e 0x2262a98435011e 0x10404484c305d5 0x44002802d022e)) (q (w 0x18fc3258db08023 0x2c4c22284810992 0x10d4217859b0a4e 0x4d400881330296) (w 0xb60088ab9000a 0x154c1a4802904b1 0x110c4d6802f07f2 0xb426a8010822f)))) (q (q (q (w 0x57432d85d8805b 0x13442cf41478402 0xf8c1fd4147828e 0x51c044804082db) (w 0x1060028011005a 0xc6c0d482271da5 0x5b404f82ed2022 0x10c0208131025a)) (q (w 0x14008802d028e 0x4629385c0800b 0x111453c8b13047d 0x3bc2cd82f903ea) (w 0x44293800503b2 0xb632380628023 0x1322020c4250ad1 0x10204fc4e7089a))) (q (q (w 0xb427b8e8b1722 0x11c04d81e10a4a 0x8fa020c005013e 0x3f4c05d854f0b92) (w 0x8c7498fa3044e 0x166c32383270a76 0x4cc2a98435085e 0x166c30240bb800a)) (q (w 0x317c0d18ef481df 0x12426584ed14f2 0x7d42cd865501de 0x5b63788196828f) (w 0x2ec0bcc6471ea9 0x2ca008c0050022 0x19442a74183841a 0x6462938647030f)))))) (q (q (q (q (q (w 0x40420cbc59b0351 0x4479c41b38022 0x2b9c3c141b98266 0x1c47f241bb9a0a) (w 0x3ac3608e1f006e 0x8344d385cc806f 0x43c039878a80e3 0x14c439186910116)) (q (w 0x3a4c0d5883d0a92 0x165c1b2838b0efe 0x1e0c29d802f0812 0x1e640fd8e930046) (w 0x172428f85530502 0x44323854f0f2a 0x6cc00281b903ea 0x2cd407d89f680e7))) (q (q (w 0x1a340b68fe48117 0x1dfc01d8ce30ae6 0x1e0c061808b0f16 0x89c37481a90cbe) (w 0x153c2e4865500e6 0x142a9805f0c8e 0xa042cd82a50f32 0x6e40da831d03ea)) (q (w 0xbc0f040738366 0x440398f388117 0x12039c0050ca2 0xcfc2d4816d8c8e) (w 0x1cc5bc81b38a4e 0x64400241b983b2 0x263c0158fc28323 0x40420e8c02f0d02)))) (q (q (q (w 0x17c09441b98372 0x134082810f02c2 0x4a604d802f00e6 0xd120f0c5350bd1) (w 0xea40f081e782f6 0x3a4c2488087044e 0x152429881ab0602 0x1a2c38e883d199a)) (q (w 0x26c0dc80730252 0x153c28f81330f32 0x4ec3c3412982da 0x6c408687831f46) (w 0x1e640dc8129091a 0x26c0b68ce50266 0x1ca094c0050ca2 0x3e8a09dc129029a))) (q (q (w 0x17ac4f641e18a6a 0xa0432f81ab1e4e 0x1e2c323813d0362 0x4140028137005a) (w 0x4ec29281b900e6 0xb60948f390252 0x34142208ecd0fc1 0x5ec1ba81ab1c2a)) (q (w 0x4a618e8227068a 0x4ee13280c30351 0x7a67f28b110f2d 0x17c3c383b1015e) (w 0x6a42cb849b052a 0x2adc05b41fd821a 0x27ec43340b782c2 0x4fc391834f103a))))) (q (q (q (q (w 0x7a4543413f8f16 0x7f475083b10f06 0x4342e48ad70276 0x4cc09481b10502) (w 0x1e2c3ca854f049a 0x152431641298652 0x2c6439987bb0f9e 0x4a40f4c7c50f9a)) (q (w 0x147c19487950f16 0x5b42a7800d012e 0x4e409b833f049a 0x1cc08280050256) (w 0x25e01681330372 0x160c769804d0d11 0x222432e404d8266 0x1e0c67285d1021e))) (q (q (w 0x1432a804d049a 0x25c01681b900e6 0x1954002404d82da 0x48c0d28344821f) (w 0x7ec2468ed31dea 0x1947f241298266 0x43409d8a871e56 0x4fc18e81b10502)) (q (w 0x222437886c9107a 0x1e2c099803b0d1a 0x1e0c672824d0f2a 0x5b4026810f0252) (w 0x41404b80a30a3e 0x194401681b900e6 0xb60028179000a 0x10bc32886470b09)))) (q (q (q (w 0x4cc00285270366 0xcfc0f08e668077 0xb401d80bb0256 0x272c17f403b8266) (w 0x19635e82ca809b 0x4ec73e83a71e55 0x1940d58e93049a 0x1c4c41e8ccd0a92)) (q (w 0x3b0c14081330f06 0x13428f86550ca2 0x191c2cd808b00be 0x143cc8553086a) (w 0x4cc01687830e26 0x152026c1910076 0x2e44248802b0f6a 0x1432a8e670752))) (q (q (w 0xae0268133005a 0x544032c0c300a9 0x1940d440738266 0x2ee08e821b012f) (w 0x1c4c01a863103d1 0x3f4c26b80a30a3e 0x2ec0d8810d0276 0x49c769824d00e6)) (q (w 0x28c32a8e670246 0xec0c8804d0056 0xae01680050266 0x25c060403596f2) (w 0x162c528800d021a 0x22c02081f90caa 0xbc0158525010a 0xee01a8005005a)))))))) (q (q (q (q (q (q (q (w 0x340bf8b9103a1 0x399c095812314a2 0xbc01a803b021e 0xac292802d010a) (w 0x1c40ab83c88077 0x210c1fa40418402 0x125c4b787010de2 0x1841ed8e7d0a3a)) (q (w 0x3bc00683c900be 0xec402081b5028e 0x106c32383ad087e 0x1404f84ed047e) (w 0x399c292871302ee 0xd4015803b021e 0x191c7524035805a 0xac00280350077))) (q (q (w 0x399c095803a806b 0xb40158035021e 0xae002864d000a 0x12003d011000e) (w 0x4d4008402d82f2 0x146c60940118056 0x19d201ac9ad0a42 0x45408b8035029a)) (q (w 0x440158005005e 0x126c0a88cde805f 0x4b40068ed3011e 0x4cc0a7814b05fe) (w 0xbc00880070056 0x1c0088f38800f 0x4621a80b2800f 0x6a4105839b05a5)))) (q (q (q (w 0x6c40ef811b1b72 0x6c411681870266 0x12042ef85d507a2 0xfb404d805b0a4e) (w 0x4cc003800500ae 0x175429389ca8057 0x15c2a984350846 0xbe0998007000a)) (q (w 0x1c002805706a5 0x1a440a24035805e 0x211455e87230da6 0x20f430883731022) (w 0x16c134878b19ca 0x2a43cd831b063a 0xea43268e670c8e 0xd4051851f0a4e))) (q (q (w 0x1402b82690f2a 0x4140158133000e 0xb40028651005e 0xae0e2800c800b) (w 0xb606190350621 0x140038089084d 0xd607982dc805f 0x3201dc1352021)) (q (w 0xac01d81ff006a 0x1c0178131025a 0x17947334005800a 0x206459f8868800f) (w 0x264479c402b8fde 0x5f415884b70b92 0x804099800503b2 0xccc0d4402f8022))))) (q (q (q (q (w 0x14387859b006b 0x1372026c02f0083 0x57c51780c306ee 0x13942cd8553000a) (w 0x338a038c011005e 0x1e2c3c18fb91a0a 0x154c02f828114ea 0x1394067859b1626)) (q (w 0x1fd430a87ce80e7 0x12543c58d050c1a 0x89c74981ab0a7a 0x10bc2a9805f0352) (w 0x1394067859b1626 0xbc02680710a9e 0x28ba045c0050022 0x26404580978186))) (q (q (w 0x1394004807100e6 0x4400285530206 0x1c65bc804d005e 0x399a039c153032d) (w 0x2de42cd81a9095e 0x22e038804d005e 0x1c40458065145d 0x1360178005009a)) (q (w 0x1410984831ea9 0x196026802f036a 0x340248db71e71 0xa9451781dd004a) (w 0x6a41d0848301de 0x134008810d00ca 0x1bb2008c02f000a 0x207c3d188130e1a)))) (q (q (q (w 0xbe5e485731112 0x1fd2026cfdf0699 0x15cc27e40658c1a 0x3634032878b0452) (w 0x194429e8495024a 0x6a425786b707a6 0x17c06b80cf063a 0x10bc2cd84e50082)) (q (w 0x1cc3cc8553086a 0x76400280110bce 0x104c409406596f2 0x207c3b38811101a) (w 0x117c1a04071902e 0x944b3407388ae 0x16542d8408b81da 0x5f4045840e8137))) (q (q (w 0x2cc1008005041a 0x28e00880650266 0x341470a8d7705dd 0x1e2c21f80330a8e) (w 0xd5426684cb1302 0x4e0098b3e8067 0x12401987871822 0x399c0d581c902fa)) (q (w 0x8b410d8e930142 0x6a47e982810f32 0x166c0fa80ef063a 0x191405185e7036a) (w 0x4403286530ca2 0x4cc0a68011800a 0x1954069878e8067 0x6a2032ce670efa)))))) (q (q (q (q (q (w 0xd4c80840a38232 0x4400286250153 0xd4c00840c18066 0x54c0ee827e8187) (w 0x1384008833f0c92 0xcc0e48fc3004a 0x1592069c0c3000a 0x72423a81ad03ba)) (q (w 0x4647d1410f8af2 0x3de208ac22703ce 0x2dc444870d1b2e 0x2c443bd41178efe) (w 0x1dfc3068fa91062 0x25642cb857b0762 0x45417c81a7022e 0x94069810f0f16))) (q (q (w 0x30c27081c91f86 0x414002812b067e 0x30606080330022 0x4042051c3330145) (w 0x6b2060cb790182 0x3f0c01280c38b5a 0xcfc00681c901a7 0x30400881370272)) (q (w 0x30680880050066 0xd7c13786551b31 0x1c3c19983390146 0xbe2051c177000a) (w 0x3b4c2d3817b0176 0x28c0028123024e 0xcc00880a31cce 0x1a1a051cb790182)))) (q (q (q (w 0x48c76940bb8ca2 0x194405d812504e6 0x4406080a30ca6 0x14d401a40a38066) (w 0x3ce201ac0050e1e 0x4431280bb86a6 0x1405184830066 0x120c05d80108183)) (q (w 0x17f205dc0a3000a 0x341470a8d771b3e 0x27b2087c6472046 0x341470a8f2714be) (w 0x6c4140810f00be 0x151c10282271a26 0x5ec0ee85430352 0x17c3cc8061004a))) (q (q (w 0x240e48ed31f86 0xd400880c10176 0x1405184830066 0x3f0c03080548177) (w 0x2ec03283a90392 0x28c01a80050022 0x16a476940bb8066 0x3060028b090a46)) (q (w 0x1dfc3c5802f0725 0x35418e853d092a 0x17c3cc886f019a 0x288476983a905ee) (w 0x194401a833f1d26 0x28c00280bb0c8a 0x6a2017c0110066 0x179c0178e23050e))))) (q (q (q (q (w 0x1405d86450182 0xbe00880330146 0x240e480d31da5 0xea40324035800a) (w 0xcc05d8035005e 0x1c6c7d040118022 0xbe8218f9f03da 0x195c2cb8cd52021)) (q (w 0x2bcc02482950c72 0x6a419c84671bc6 0xb40bd81b5044e 0x4cc2c782691d26) (w 0x410c01785290602 0x2cca019c0050022 0x1a1c81185430a8e 0xb6c02b802505be))) (q (q (w 0x197c01981491b7e 0x163c126802d0412 0x14a409983011d26 0x1e548218fc904d2) (w 0xb60028011005e 0x341b3863506b9 0x92428981cf0a2e 0x97c24c830b0352)) (q (w 0x7e402d83ed063e 0x80482181ff0162 0xb429184268067 0xb60028011005e) (w 0xa415983170019 0x150442781a90a6e 0x7e41008529151a 0x4401690430266)))) (q (q (q (w 0xce4317402f800a 0xbc749828d1c46 0x14008802d2086 0x142406183fc805f) (w 0x804019867f001a 0xbc0ff825f0b1e 0x140089043005a 0x1fd467187ce8023)) (q (w 0x11cc30582df0c1a 0xed42c985050a72 0x2642a780970352 0x26ac3c583771322) (w 0x17c2648a5718b2 0x193406782811626 0x7d408181b501de 0x44321859b09ca))) (q (q (w 0x1d7a016c1d9000a 0x1f0c3e387c10122 0xbe3e487cf0cca 0xb6054802d2021) (w 0x9fc0bd822705f1 0x18401284690c9e 0xce0e48fc31d26 0x1a1c25780970351)) (q (w 0x1394067864d07b2 0x116201ac64f086a 0x2de202bc069010e 0x764019802d006a) (w 0x49201ac0050022 0xb432783a90c9a 0x1400881d90066 0xcc0548034805b))))))) (q (q (q (q (q (q (w 0xce002801103b2 0xcc0ec802d0b35 0xce25885a0805b 0xd6002802d0906) (w 0x3a944c885c90165 0x15142348035070a 0x190c0fc82010352 0x1401684830022)) (q (w 0x12b434283ea806b 0xe6c2e2860b1466 0x16442a284690ab6 0x6d4321821b076a) (w 0x1e421c803f0092 0x7d40be808d0c9a 0x2d12032c00501de 0xfbc247836b0b92))) (q (q (w 0xdaa034c4ad000a 0x1a429e837f1252 0x1a6002868507d6 0x38543c486c70eb5) (w 0x1a414089ed1e4e 0x317c1168e930356 0xfc21c8065068a 0x5f404680790092)) (q (w 0x44327864d0c86 0x3bc0da81f50906 0xfe0168005006a 0x9474984690dc9) (w 0x6d4077803f0392 0xd60028011006a 0x1401684830299 0xea41a2403f806a)))) (q (q (q (w 0x1164022817d0362 0x1894008864f0c86 0x2e840f14049800a 0x120c09e406597de) (w 0x1e3a034c005005a 0xbc2038e1516e6 0x3409c8a7d09d2 0x1240328069065e)) (q (w 0x1934321862500ae 0xb424180110c9e 0xfc01a8105000a 0x1140de8fc28093) (w 0xd140d8817d0352 0xcb449e4057800a 0xecc0f980710a1a 0x3409c84e9005e))) (q (q (w 0x40d41139023065e 0x4140088643049a 0xbc19f8ea4805f 0x190c1d4877d00ae) (w 0x120c008864f0c9a 0x12401f8035000a 0x1b24812402f805a 0x15e34688891306)) (q (w 0x4ac02b80b71e4d 0x180c689878b1d4a 0x1840d690230a8e 0x3b4c7e1824d004a) (w 0x12401780090392 0x190c01a8105007e 0x120c008864f0c9a 0x1dfa017c005005a))))) (q (q (q (q (w 0x1934321802f059e 0xb424180110c9e 0xb42418287000a 0xb6008864b000a) (w 0x10d4217831318bd 0xcac472402f84d2 0x10c749802f0a52 0x9240ae84230c86)) (q (w 0x4482184c705da 0x28ea017c02d000a 0x15f400680250656 0x9240178045189e) (w 0x410c00884c705da 0xca008c005005a 0x6f47ce8683011e 0x1409981f90352))) (q (q (w 0x14ba012c0410022 0x1401281a7015a 0xa40ee40258022 0x23c25b81750536) (w 0x4cc0fc81a90066 0x1ad2016c011000a 0xbe0a981a3076a 0xce4d682e90369)) (q (w 0x6ac009c0130451 0xc7411382811d26 0x1e6417c84350f06 0xb4221816902a6) (w 0x2de40028011004a 0x10d45d28832806b 0x15440b784e315e6 0x54c017803502ee)))) (q (q (q (w 0xad4012844302d2 0x960088005005a 0xbe15284490019 0x1401682b5004a) (w 0x120c14340258022 0x1401281a7015a 0xad400640258022 0x4b4098800503f2)) (q (w 0x53415a402d8022 0xb40568483001a 0x140128131025a 0xd632780258022) (w 0x183442987651061 0x17c04190232022 0x10d42a9864d1626 0x69c0fc80330c86))) (q (q (w 0xe32019c44302d2 0xcc5bc403f8106 0x110c0b4802d004a 0x52019c0050022) (w 0xfc01981b50436 0x5a40fc802d006a 0x560088443000a 0xa6047802902e9)) (q (w 0x11a401481830479 0x5424180250352 0xa1c0fc8011000a 0xa600280150906) (w 0xa415a859b005d 0xa600a8011000a 0x5409a84831d49 0x9432180110052)))))) (q (q (q (q (q (w 0x963298015800a 0x1e0c18e82810025 0x54c0d382f9086a 0x7e47118e930356) (w 0x1e645bc844302d2 0x86c5d282288027 0x192c0128013036a 0x7e40a9802d007e)) (q (w 0x44221800502d2 0x26c2c34013802a 0xe242d0836514b6 0x39244b3808b135a) (w 0x6a40de80ed0aae 0x194c072844303f2 0x1400986450c96 0xa92012c0150022))) (q (q (w 0x9415a800d025a 0x4c00280110892 0x192c32980e5050e 0x1400a80130c8a) (w 0x14a473640138022 0xb467a8089135a 0x44221816903f2 0x5600280132086)) (q (w 0x97c261854d0019 0x4c82180150ab2 0x233a002c0050022 0xa6465040118c92) (w 0x71c41740138f0e 0x2f2423c86db19de 0x1a4471b87bb01d6 0x1e2c06287050da6)))) (q (q (q (w 0x8544db87e2802b 0x4c3c580150fd6 0x15dc26483bf087e 0x149c31c863b0f1e) (w 0x83400381f1063a 0x8ea009c647000a 0x134456878b0532 0xac40c85db0d92)) (q (w 0x4c3e487ef1fb6 0x1418e820d000e 0x1d4533400783e2 0x381c2de8b15093a) (w 0x220c60180c51c32 0x1c5c38686730dfa 0x27e43c5878f045e 0x13d414e83b1099e))) (q (q (w 0x2419080ff030a 0x76c14f8b13019e 0x4400381f1000a 0x233c5bc90110f2a) (w 0x4e0088786800f 0x141728a2b1215 0x256c18e82f8802b 0x1412a80151c32)) (q (w 0x1c8088c8d1e9e 0x1e0c00280130a4e 0x1ccc0d780be802b 0x543e287b70f9a) (w 0x1e5400280110026 0x2c4c0fa401396f2 0x44009901101fe 0x14a003c8cf000e))))) (q (q (q (q (w 0x1a009c05f00ea 0x102c6be40078c86 0x124c375836d07e6 0x1b2406f803d002e) (w 0x9541d7897b015e 0xa1417082c4802b 0x1e00388ce804b 0x233a014c645119d)) (q (w 0xa4003402b8c86 0xb6070807a800f 0x1e1c1a882e50d2d 0x8e432488ad0d92) (w 0x4c00281af119e 0x1dfc0028b792022 0x349402740138f22 0x4c01488cf000a))) (q (q (w 0x32c09240138f06 0x46c3248ae10c8e 0x4c0bb8007119e 0x4e2378486800f) (w 0x4dc1df89990019 0x6bc2fb402f938e 0x20411d802f0c86 0x27c45dc86ad0e1a)) (q (w 0x584451868d1112 0x7c41df88e9020a 0x32340068e79080e 0xbe0028139026e) (w 0x1e2c1b6823313a5 0x17c14c89c9200e 0x149c1df8649005e 0xe2017d011020a)))) (q (q (q (w 0x9540338025005a 0x1b9c6778e071c6e 0x8e2012c07500de 0x3ada016c1af0cda) (w 0x8e40b28ce90b7e 0xbc0028791035e 0x3ac46786450c92 0x1a34356868b0e3a)) (q (w 0x940038105156e 0x222435d86ad0d92 0x1455b868b0d1a 0x1914324802f020a) (w 0x1e42012c007119e 0x58434686ad005a 0x1914012878b0532 0x1c08280050c92))) (q (q (w 0x2de43c1877f119e 0x125c5078b20800f 0x22b43ac8094804b 0xebc7f086c90a8e) (w 0x32ac025402d84aa 0xce097857a805f 0x10441924035878a 0x26e40028795005a)) (q (w 0xb600386450f12 0x17ec2fc849f0bc5 0xebc2dc828510d2 0x5640758ce312f6) (w 0x2f2444486c90d16 0x85c32388508073 0x95471b8b75041e 0xe478385db05ca))))))))) (q (q (q (q (q (q (q (q (w 0x3ac5e488890d92 0x1924295802d0f16 0x14322877f000e 0x143bf8f4f009e) (w 0x914808402d8c86 0xb40038b79083e 0x26e401c403f8c86 0x1dfc02786430a56)) (q (w 0x14003803f0f16 0x17c01790108073 0x1c5bc80050072 0x1e3c18645005a) (w 0x1a7c0db800103ed 0xb9c10786610d36 0x25ec4768b7503aa 0x67c0fb40019c82))) (q (q (w 0x199c35186a7036e 0x306448580af007a 0x1c467402d84aa 0x272409b8b58800f) (w 0x1c7c286402f9b2a 0x11c0e98f4b001a 0xbe023802e8073 0x3421d84cf04f1)) (q (w 0x114c2088b9501d2 0xe3c737403d8432 0x17843be84b3020e 0x371453880190762) (w 0xf424b88c112c6 0x142088219088e 0x663c586430a56 0xf613c86370069)))) (q (q (q (w 0x3e45ca82a10215 0xfe10485d50396 0xf3440680191025 0x1e2c3ca8299007e) (w 0xf4321800504d2 0x1cf431d83208033 0x29c41d881050996 0x35dc20880751b8a)) (q (w 0xc1a020c47b000a 0x1043c44043816a 0xb6c16f802c8083 0x3c0e580df01c6) (w 0x954000c5d50002 0x1b6c4908851079a 0xb0c0028041104a 0x190c311852b0ace))) (q (q (w 0x1e540038019007a 0x8b463f400fa022 0x4e40978035036a 0x4dc123401984f2) (w 0x3e00788ce805b 0xb400681cb072d 0x643268005007e 0x3f24003402d8c8e)) (q (w 0x1d40008506806b 0xb0c3068fab1062 0x159c00282550a56 0xb43c580350f2a) (w 0x3c32686470032 0x63bf9011000e 0x22841d580b90139 0x306408280150e0e))))) (q (q (q (q (w 0x1bd416f81eb015e 0x19ec2338df70336 0x3402e80f9037e 0x95402183c104d2) (w 0xf341888789000a 0xf453f84bb1f92 0x159c30b90110532 0x1c00280010a4e)) (q (w 0x191c46787950056 0x1bd4454400f919e 0x214c41c80750ce2 0x21ac418881f2042) (w 0x14306864310ba 0x3c000800704d2 0x203c24e85b6802b 0x2064406881d1026))) (q (q (w 0x13bc6064019902a 0x1e3c10c88c308b6 0x141c10480751aee 0x643c480052022) (w 0x4003879504d2 0x214a00cc015001e 0x2174418883f0b6e 0x18347d48fab136a)) (q (w 0x400780150032 0x2de43bf88cf0c8e 0x24743ae40018052 0x7c000400f9d8e) (w 0xf0c20e4001800e 0x1e6c3248e08800f 0x18343e9860d0002 0x663238dea802b)))) (q (q (q (w 0x541a388cf0002 0x562ba81cc8003 0xa4a000c0010efd 0xb7c064401f81ea) (w 0x32dc7e58e068053 0x2b4c0ed402d8da2 0x3b8c70340358b3e 0xb4111403f996e)) (q (w 0x3e32016c2551c6e 0x17c01a40419952 0x31bc3be404581ae 0x1b52024c79b0f2a) (w 0x2de2025cca50036 0x136000800d0946 0x1e1c682803f1215 0x129462d84cf00be))) (q (q (w 0xfe000800501ba 0x13e6ba8d05049d 0x1e5401587870f1e 0xfc8084053800a) (w 0x1343ca80530f16 0x10c0ce403f8056 0x7c467816f0087 0x1e1a00fc00101ea)) (q (w 0x35d40c0404d809e 0x8dc02f817501be 0xebc36486cd115a 0x134428868f0fd2) (w 0x1412a801f0f16 0x13940f8802b0f0e 0x1e54000803f0012 0x1146ca4009a022)))))) (q (q (q (q (q (w 0x40028b790daa 0x11c006879504aa 0x243c39011000a 0xec00080090096) (w 0x7e7e480098002 0xa6401e85d50069 0x2de40008005119e 0xd402f8cae807b)) (q (w 0x1401e800b0baa 0x146928b790002 0x2e8088009003e 0x7e8088043119d) (w 0x8dc18e81f105a9 0xd636986731c6e 0xa4c0b78ca5003d 0xac000800b01e6))) (q (q (w 0x212c000803b0012 0x1e0c03587908003 0x233c32280008013 0x2e1b980128003) (w 0x5c2000c0110001 0xefc2eb401180fa 0x7e13480408027 0x60008647119d)) (q (w 0x52008c1950021 0x3ec579846300e6 0x114445c8a25062a 0x118c07d40158002) (w 0x4022015c5230772 0x10443bf878d00ea 0x23d401dc8ab0f12 0xebc36486d10eb2)))) (q (q (q (w 0x341400280150f0e 0x563ca8deb0c86 0xa0c3c480170049 0x12d42288a5713a2) (w 0xec00282550002 0x1b24368875911ea 0x1400a8787075e 0x190c68286230ace)) (q (w 0x2ba00ac7951bd6 0x9543c4877f00ea 0x190c68280050f0e 0x5408287951bd6) (w 0xdc1f08162802b 0xdb424287050d22 0x1dfc2d9834b0356 0x1e2c00080050a46))) (q (q (w 0x1fbc7ed8614802f 0x1e242a587c90dce 0x37ac68287870f1e 0x3b1c2fe882e804b) (w 0x1c1437e86910e86 0xa5c2a3836d090a 0x12ec0d481c3159e 0x148c3bf80170662)) (q (w 0x1e2c70a8d77004a 0x34140008005002a 0xaa00acdeb0c86 0x191400a4017870e) (w 0x9547a7897a802b 0x563238014804b 0x162c006843308b9 0x432285230312))))) (q (q (q (q (w 0x7c408284228057 0x1dfc03a8c19015e 0x1412a800100b6 0x55403a827c806f) (w 0xdc16f877f072a 0x402d800504aa 0xde6f587870f2a 0x58406f810509bd)) (q (w 0x402d80051d8e 0x402d800500ea 0xac32380368077 0x5632180150c8a) (w 0x963ca8e150049 0xaa44c1806d0141 0x23b434681f1041e 0x403a8ec716ea))) (q (q (w 0x1e5400282550a56 0x143c380250f12 0x400b8e150efe 0xde2f8864b1bd6) (w 0x966f580250f0d 0xd9c0d485571381 0x148c27588d9089e 0x10fc7a78a4c807b)) (q (w 0x34146bb8025007a 0x540028deb006e 0x5c70a878b0efe 0xc3c3f740258002) (w 0x25ec345825510d2 0x400280751d8e 0x20bc14483ae806f 0x1e1c01b882b0fc6)))) (q (q (q (w 0xf6000877f000a 0x16d446a814104d9 0x399c02a812b09da 0x4052852302ee) (w 0xfc328803c807f 0x3854012864d1a0a 0x1e3a012c001002e 0x466f84510432)) (q (w 0x1e243ca800500ea 0xf66f580150efe 0xfe3c18a2b1231 0x289424b812b057d) (w 0x1e3c3cd8cdf147a 0x1401f80df0002 0x3afa01fc77f0f12 0x37ac01e803f0c96))) (q (q (w 0xf600a80250f0e 0x1aec002800b0f21 0x1e0c005c71d1236 0xfe0028ec70d16) (w 0x1e2c70a87890efe 0xf60128deb007a 0x1a2c3c1800b09e1 0x1e2421b80051d8e)) (q (w 0x1063bf803d004a 0x285c5b2865104b5 0x34143cc879106e6 0x1e0c3c48e150c9a) (w 0xf402080850e26 0x1612012c005004a 0x8940e082c11cf6 0xcd44af831f02aa))))))) (q (q (q (q (q (q (w 0x7fc29189650632 0x743be403d8002 0x29841a6831d0932 0x401d88890d92) (w 0x8ec0f882a68083 0x6940d181ab068a 0x4147831f02aa 0xb7c0204043800a)) (q (w 0xec34686ad0086 0x402d879b00ea 0x1e1c3bf803d000a 0x10600a80251bd6) (w 0x1ab436480290085 0x1d401d868d1112 0x1dfc000805b000a 0x194400a803d0f0e))) (q (q (w 0x2aa014c0250082 0x246c37984df01be 0x1aac357801d19be 0x1d43ca8255046e) (w 0x1c4c0bb800500b6 0x1dfc00082a703e2 0x399c3c3879106e6 0x10432880290e26)) (q (w 0x54012805b007a 0x190c68240158002 0x760598281058e 0x19140008401006d) (w 0x963c486431a0a 0xa0435d86430375 0x1476380030d16 0x9470a87890f16)))) (q (q (q (w 0x963c38deb002a 0x9601280151ea9 0x1476389230039 0x2c5c2288f38803b) (w 0x1494480801d01be 0x190c0008015004a 0x3d543c487831bd6 0xfc3c5401d802a)) (q (w 0x9400e87891c2a 0x5e200ec77f1bd6 0x54213801d002a 0x2894140821e802b) (w 0x3200ec1350316 0x962b183870312 0x409a865b09bd 0x289418a8b868053))) (q (q (w 0xde09a845101b2 0xee000801509aa 0x341b58ecb0351 0xcf446a83bb0242) (w 0x12f40a182af059a 0x1e6a01fc0010a46 0x140168fef0c52 0x167c0f887871096)) (q (w 0x1e3c00a84f9063a 0x2c3668048805b 0x1e4420a875b031a 0x2e3c580050f06) (w 0x5f438a802102e2 0x1e1c000802d019e 0x32a406f8015026a 0x11f46c840218f2a))))) (q (q (q (q (w 0x1bd43c584110016 0x5dc12a80350e2e 0x176402f878f000a 0x843ca813502de) (w 0xfc3c480150f0e 0x5401d8643026a 0x92005c64319be 0x8443f940218002)) (q (w 0x11941cc88931136 0x152c4c28b330f22 0x22b412a8f5b0822 0x23d436789830d92) (w 0x288a012c3af0da2 0x32dc4248851110e 0xb600080050fd2 0x8401680250f11))) (q (q (w 0xebc36685670c46 0x337c0028795010a 0x1e1c00a8001006e 0x1e52010c00b1a0a) (w 0x35dc3c7884b049e 0x2c6828021004b 0x2ae4005c0050f0e 0xec42308f388043)) (q (w 0xe641b186e31676 0x2ccc26783d708ca 0x10447718aaf1b22 0x1b243ac825508f6) (w 0x1b3c4c186d111ea 0x1e2401ac085075e 0x1e1c00a852b0f1e 0x84682800b000a)))) (q (q (q (w 0x6bc01a403b8f2a 0x3ce43c48783003a 0x244401d8525005a 0x1e541d786c90d9a) (w 0x1e1c00a8001010a 0x84682800b000a 0x140108d05004a 0x76325800b8f0e)) (q (w 0x8600080370225 0x276c508831d05a9 0xda41408e2101be 0x21400080b31e72) (w 0xb545088518804b 0x943c14035826a 0x2c00e8d050042 0x10f2012c0150f0e))) (q (q (w 0x1b7c4ee8035143e 0x149405982871e72 0x5401280010042 0x1072010c01d0016) (w 0xe440e1800d1ace 0x1a941b5855516c6 0x162c002813511aa 0x2a012c0010a46)) (q (w 0x1fc3cc400b8c8a 0x1e1c3c7884b0f36 0x846bb878b1a0a 0x2e3c1800b003a) (w 0x1e243c884150eb5 0x2a00ec0050f2a 0x14400540218c9a 0x9c01185d8806b)))))) (q (q (q (q (q (w 0x12f42c58b63001a 0xdac3238523004a 0x409a809f19aa 0x964d385148047) (w 0x44323846b001a 0x27c00e8195145a 0x401b878b026a 0x5400580210046)) (q (w 0x14ca008c00b0ca2 0x1e442a483af110a 0x143c487990f2a 0x29401a878b0ca2) (w 0x2c3c380010022 0x1c52008c0211a0a 0x191c235809f004a 0x760bb8001026a))) (q (q (w 0x4400e8fe30015 0x1e0c010800b002a 0x3d54323800a8023 0x974213400b8022) (w 0x2c00a81350052 0x7c411a40118002 0x6fc3648501115a 0x3412f83af0356)) (q (w 0x3dc4e280bd0f2a 0x7fc218815b000a 0x190c01580010b3a 0x15c46888640803b) (w 0x14041b782bd0222 0xb5c1e781bf05f6 0x1e3c32d80a704be 0x190c015801d05b2)))) (q (q (q (w 0x5400284310b3a 0x400581ff0f0e 0x7600584270022 0xb7c26c8ee31989) (w 0x1e5426f82d7023e 0x1e6c02d81ff000a 0x2c008801d0002 0x109a008c0150f0e)) (q (w 0x54008865b0862 0x212c000800b03fe 0x760eb8cc48023 0x14243be8c57092e) (w 0x97c26f83bd023e 0x56c00280f7138a 0xa4000879b03fe 0xb7c00e877c8043))) (q (q (w 0x196c26f82d7023e 0x192c01480211aee 0x1e6c0ff8431007a 0x1e1c00a84270002) (w 0x4600580110c8a 0x18447af401d8c8e 0x3bbc0ca86c9115a 0x15ac0d582df02e6)) (q (w 0x196c12f85bb05ae 0x7fc218803d0052 0x109c000879b000a 0x2c3c38015003a) (w 0x194400840218022 0x196c0e781728023 0x10c401e84bf001a 0x8e00081ff000a))))) (q (q (q (q (w 0x12640b88221094d 0x9600080050846 0x47c1188e951749 0x5dc00e8023004a) (w 0x1e1c00580110042 0x372415d400b802a 0x125c0b340118bf6 0x561c181090926)) (q (w 0x17342e980110f31 0x17c4cc40118002 0x7c42ba800d046e 0x7600281b104a2) (w 0x5400683c30065 0x115400e81df0c72 0x90c00888e10036 0x159c32183a30f2a))) (q (q (w 0x1dc3c840118002 0x17246a18497139a 0x410380050a3e 0xc0c13d81ee802b) (w 0x21e401881090abe 0x5f40d4801b06f2 0x1c25d85cb1d92 0x4408680151202)) (q (w 0x56401688f500b2 0x1b2436686d1115a 0x159c3c382551e6e 0x341400280c70f2a) (w 0xfb402d864305ea 0x4602880010016 0xdec5b1816b0695 0x27f449384bb1d92)))) (q (q (q (w 0xfb402d80050a46 0xe142c040158002 0x1c25d817d0352 0x429180150662) (w 0x1b244888008802b 0x34143c38e15075e 0x44004c6430f2a 0x41f6805b000a)) (q (w 0x46322800b002a 0x100c1a08b2b0019 0x101c2678aff01fa 0x1b4447a850f0a16) (w 0x2d043c383af0f1e 0x125c1c080050f2a 0xfb402d8d050202 0x3ce200ac0010016))) (q (q (w 0x2c321801501e2 0x12a200ac0010022 0x4400a85250bba 0x37c163401d8002) (w 0x1e0c2288911162e 0x2cc79c86c90502 0x34140028787075e 0x400583ed00b6)) (q (w 0x1494480801d00a2 0x40088795002a 0xebc27f40158c8a 0x1b2420184cf09de) (w 0x244402f84c911ea 0x297c1c281050d7e 0x5f42e4846d058e 0x1400080030502)))))))) (q (q (q (w 0x1574447401d808e 0x327429f88950806 0x11c00e817d070a 0x1dfc79c80010006) (w 0x38543c587870f06 0x543218d050022 0x400583ed00b6 0x16c00a80050012)) (q (w 0x1914000800b07da 0x148c0f240038032 0xc0008f550013 0x192c0018cdf0016) (w 0x562288aa08023 0x2eac02481051119 0x3473c800508ee 0x11c00083bf0522))) (q (q (w 0x17c4f882768033 0x1400c90070852 0xefc148800d1cf2 0x6600580470002) (w 0x5470a87870f06 0xefc0238291001a 0xc00083ed00b6 0x3d543bf800b0022)) (w 0x8c64b0006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,16980115614),(2,46),(3,129207784562827),(4,76171182131349939314876530),(5,1687744),(7,2454426607009606124568040807063574),(8,1121516716624691232),(9,1058466323385409683),(10,8080642292017678835826),(11,8671010164367126937714),(12,343044507463115294119255009446554696409110),(13,14161666199),(15,7896138814784097435787),(23,1058472920723611790),(27,1058466323385016434),(28,32155846252774037559304295009168561446002100527126),(35,14698537099),(42,105563720646689),(45,12281856078),(49,623996741834741925980799418482),(73,5801311425435917693062990772035606),(99,71032915266509249379713071),(115,120409476645021),(134,12148170866),(149,14698127515),(154,14698143899),(190,98415552807026),(199,12953313437),(204,66498041368780108440174737),(208,12953559197),(259,12013690994),(268,542281209981927381692559122446),(270,4766908537162942745316768503562271),(277,1786049),(297,8670992152169519923359),(308,1581239),(325,123155906789409),(328,120410080436338),(331,1058472919313989746),(347,8117553767071521751154),(391,127247965455200005283831830),(402,1761376),(413,1099006961804787759),(417,1042382087290700146190479450150),(471,11806425149669892284448),(485,1139547610090717298),(533,1085491219147604110),(537,127008760848519),(552,120410953375858),(600,1917075),(606,9298240006268302483570),(657,129208120270962),(694,124258908258418),(695,120409476710557),(709,136354609651826),(748,120407194779790),(750,139104933027954),(778,26296202859673312393682958),(886,106390084357094681826557981),(894,3383639),(906,819742553691799585),(935,4462672361673624434188937089769486),(940,3383631),(1061,15033958433),(1092,3383583),(1106,1117024664621293735),(1107,1058473471284658290),(1120,279803768576604364068803043350),(1128,1040455768535589002),(1130,1017933926604423282),(1132,9298276030116244635762),(1167,26599578080260235488083990),(1198,74962256311735308865028210),(1226,932332543839166602),(1252,1058466322848465038),(1301,126447528566823),(1320,8338910223695174844530),(1358,623994324019964650324212531314),(1366,1917121),(1511,279803768724178316658479456278),(1614,127008760782983),(1618,932332544376094855),(1630,1040445877024710791),(1641,100949106403997718168330257),(1647,2064602),(1666,136352328237113),(1723,136354475982937),(1738,1058466322848104590),(1740,123155906691105),(1781,123158188507169),(1802,117659959279639),(1843,105563720744993),(1852,1058466322915647623),(1874,16913350874),(1948,1917146),(1962,2064618)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546950 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x46008800319bd 0xefc017829111a1 0x3d5402380010a46 0xc66f800b0006) (w 0x4c00a800c803b 0x4e0008047077e 0x560018cdf0016 0x8629280631d49)) (q (w 0x4400e8003002a 0x400583ed00b6 0xdb46bb891e802b 0x36544e4842b020a) (w 0x1852011c3bf0f16 0x64011805f1456 0x16c3c58d05000a 0x1e0c000800b07da))) (q (q (w 0x400583ed00b6 0x385400e800319be 0xfb402d8011002a 0x3d543c380010016) (w 0xada008c77f0006 0x39e4000804709da 0x399c0018cdf1eaa 0x446f58055085a)) (q (w 0x2466f40038016 0x3d54000864b0c86 0x2292008c00b0c86 0xe1445382970b56) (w 0x1c2c5800d197a 0x3292003c0010a46 0x11c187800d01be 0x3ce425886cd026a)))) (q (q (q (w 0x19143cc8795075e 0x16c3c18d05000a 0x44003800107da 0x3d543c3800b0006) (w 0x2c0018011000e 0x36541488994800f 0x4d40238011877e 0x2c0018cdf0002)) (q (w 0x3200cc643002b 0x3ce409a8047194a 0x17741e5833b0036 0x3d540008525000a) (w 0x2c00180070032 0x1e440d783428033 0x1e541d786cd0f32 0x646828007000a))) (q (q (w 0x1e1c00083ed00b6 0x16c3c186450016 0x1e000800b07da 0x4d40084019802a) (w 0x1c7aa40118002 0x4d438a40078032 0x191c42540198962 0x5600a801b800e)) (q (w 0x16c00a80191d49 0xc000800b07da 0x862001c01b000e 0x1924001400780ea) (w 0x1e3c46087948017 0x195470a8d770f12 0x193c3bf8653002e 0xc1348001000a))))) (q (q (q (q (w 0xc940038788802b 0x1e5400284510efe 0x337c00080030ca6 0x133c3a740078016) (w 0x1e443c78075179e 0x1e2c00287890f2a 0x192c3bf878319be 0x9a40038e150016)) (q (w 0x1e3a00bc0150006 0x1e243cc8791001e 0x385400b877f000a 0xc13480070f16) (w 0x1e0018655002a 0x1c007c00b1ea9 0x25741d28402800f 0x5f41c28c9d114e))) (q (q (w 0x2425e858b14a2 0x9a400280c70a46 0x432786530c92 0x1c00186491eaa) (w 0x5632780028013 0x1c005801319bd 0xc13480010042 0x2600a800b0012)) (q (w 0x4ac444870d0071 0xefc148821d0126 0x2c003878f0002 0xc1348e150f16) (w 0x2c66f80151aee 0x19540058f550012 0x9a43c1877f0006 0x176466f40078006)))) (q (q (q (w 0x162c0068c9d0866 0x194c3248523097a 0x337a004c0030002 0x1c00080370016) (w 0x37c0c9816e8017 0x1bf466984850eb6 0xdcc376870d0eb2 0x1e6c3cc87910efa)) (q (w 0x240c780050f12 0x35dc001878b0c92 0x1c09a80150016 0x7c00840058f1e) (w 0x1c0018135000a 0xc3248cdf0016 0xc32a8003155a 0x23642608198800b))) (q (q (w 0x2a742ba88d501b6 0x39c095810d040e 0x337c0d086530ade 0x366432786490002) (w 0x2ab400180050516 0x1e00186550006 0x81c06882530ad9 0x5dc09a871502de)) (q (w 0x9a400280070456 0x780010006 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h12 h61 h76 h95 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s2546950 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4059,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1063,(R (R Z2008 u111 111) u119 119),(R u128 Z3110 128)⟩,⟨Z333,Z1235,(R Z2192 u47 47),Z3399⟩,⟨(R Z562 u76 76),(R u61 Z1456 61),Z2375,Z3721⟩,⟨Z786,Z1789,Z2755,(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4103,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1107 82),Z2040,(R u61 Z3149 61)⟩,⟨Z353,(R Z1286 u81 81),Z2235,Z3500⟩,⟨Z648,Z1502,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3791⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1828 98),(R (R Z2883 u55 55) u64 64),Z3945⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4129,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1167,Z2068,(R Z3228 u125 125)⟩,⟨(R u1 Z421 1),(R u82 Z1332 82),Z2307,Z3579⟩,⟨Z691,Z1536,(R (R Z2642 u119 119) u123 123),Z3854⟩,⟨Z952,Z1893,Z2932,Z3971⟩⟩,⟨⟨⟨Z302,Z4159,Z302,Z302⟩,Z1202,(R u34 Z2122 34),Z3321⟩,⟨Z524,Z1395,Z2344,Z3642⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1723 34),(R Z2696 u114 114),Z3900⟩,⟨(R u82 Z999 82),(R u98 Z1938 98),Z2995,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1070 u81 81),Z2013,Z3117⟩,⟨Z340,Z1251,Z2198,Z3462⟩,⟨Z620,(R u61 Z1467 61),(R (R Z2456 u47 47) u64 64),Z3745⟩,⟨Z793,(R Z1794 u97 97),Z2783,(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4109,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1115 82),Z2044,(R u61 Z3185 61)⟩,⟨Z383,(R u18 Z1299 18),Z2254,Z3536⟩,⟨Z653,Z1513,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3799⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1839 98),(R u128 Z2900 128),Z3952⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4135,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1180 u95 95) u119 119),Z2093,(R u128 (R u127 Z3294 127) 128)⟩,⟨(R u65 Z434 65),(R (R Z1366 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3614⟩,⟨Z701,Z1617,Z2652,Z3862⟩,⟨Z962,(R Z1901 u97 97),Z2958,Z3977⟩⟩,⟨⟨⟨Z314,Z4163,Z314,Z314⟩,Z1213,(R u34 Z2132 34),Z3327⟩,⟨Z530,Z1412,Z2357,Z3661⟩,⟨Z752,(R u98 Z1739 98),(R u61 Z2705 61),Z3906⟩,⟨(R u82 Z1009 82),(R u98 Z1949 98),(R Z3013 u114 114),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4069,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1083 18),Z2019,(R u63 (R u61 Z3127 61) 63)⟩,⟨Z344,Z1268,(R (R Z2219 u111 111) u123 123),Z3467⟩,⟨Z631,Z1490,Z2474,Z3761⟩,⟨Z807,(R u34 Z1801 34),(R Z2801 u114 114),(R (R Z3934 u12 12) u76 76)⟩⟩,⟨⟨⟨Z177,Z4113,Z177,Z177⟩,Z1129,Z2052,(R u128 Z3214 128)⟩,⟨Z401,(R u82 Z1316 82),(R Z2274 u76 76),Z3543⟩,⟨Z658,Z1527,(R (R Z2616 u55 55) u59 59),Z3828⟩,⟨Z936,Z1852,(R Z2908 u119 119),Z3959⟩⟩,⟨⟨⟨Z244,Z4139,Z244,Z244⟩,Z1187,Z2102,(R u128 (R u127 Z3298 127) 128)⟩,⟨(R u65 Z447 65),Z1381,Z2330,Z3618⟩,⟨Z713,(R (R Z1631 u31 31) u64 64),(R Z2670 u50 50),Z3868⟩,⟨(R Z967 u81 81),(R u34 Z1916 34),(R (R Z2964 u123 123) u125 125),Z4018⟩⟩,⟨⟨⟨Z318,Z4167,Z318,Z318⟩,Z1217,(R u98 Z2151 98),Z3337⟩,⟨Z554,Z1427,Z2362,Z3684⟩,⟨(R (R Z774 u95 95) u111 111),Z1754,Z2733,Z3912⟩,⟨Z1023,(R (R Z1982 u47 47) u55 55),Z3071,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4075,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1093 18),Z2028,(R u63 (R u61 Z3137 61) 63)⟩,⟨Z348,Z1277,Z2224,Z3493⟩,⟨Z643,(R Z1498 u125 125),(R u128 Z2480 128),Z3774⟩,⟨Z817,(R u34 Z1813 34),Z2859,(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4123,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1154 u31 31) u55 55),Z2061,(R u128 Z3218 128)⟩,⟨Z405,(R u82 Z1325 82),(R u61 Z2284 61),Z3572⟩,⟨Z664,Z1532,Z2624,Z3832⟩,⟨Z948,Z1881,(R u61 Z2919 61),Z3965⟩⟩,⟨⟨⟨Z289,Z4155,Z289,Z289⟩,Z1196,(R Z2112 u97 97),Z3317⟩,⟨Z455,(R Z1391 u123 123),Z2339,Z3633⟩,⟨Z722,(R u128 Z1650 128),Z2681,Z3881⟩,⟨(R u18 Z983 18),(R u34 Z1923 34),Z2981,Z4028⟩⟩,⟨⟨Z329,Z1230,(R u98 Z2160 98),Z3353⟩,⟨Z558,(R Z1445 u76 76),Z2367,Z3697⟩,⟨Z779,Z1777,(R (R Z2748 u119 119) u125 125),Z3916⟩,⟨Z1051,Z1991,(R (R Z3093 u59 59) u64 64),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4060,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1064,(R (R Z2009 u111 111) u119 119),(R u128 Z3114 128)⟩,⟨Z334,Z1236,(R (R Z2193 u47 47) u59 59),Z3445⟩,⟨(R Z563 u76 76),(R u61 Z1457 61),Z2377,Z3722⟩,⟨Z787,Z1790,(R Z2778 u50 50),(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4104,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1108 82),Z2041,Z3177⟩,⟨Z377,(R u18 Z1290 18),Z2240,Z3505⟩,⟨Z650,Z1503,Z2525,Z3792⟩,⟨(R u82 Z906 82),(R u98 Z1836 98),(R (R Z2884 u55 55) u64 64),Z3946⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4130,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1176 u95 95),Z2076,(R u128 (R u127 Z3291 127) 128)⟩,⟨(R u1 Z423 1),Z1341,Z2309,Z3601⟩,⟨Z694,Z1542,(R (R Z2645 u119 119) u123 123),Z3858⟩,⟨Z953,Z1894,Z2946,Z3972⟩⟩,⟨⟨⟨Z308,Z4160,Z308,Z308⟩,Z1210,(R u34 Z2125 34),Z3322⟩,⟨Z525,Z1399,Z2345,Z3644⟩,⟨(R (R Z749 u31 31) u47 47),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2697 u114 114),Z3901⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),Z2997,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4064,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1072 u81 81),Z2014,(R Z3121 u123 123)⟩,⟨Z341,(R Z1260 u17 17),Z2200,Z3463⟩,⟨Z621,Z1478,(R (R Z2458 u47 47) u64 64),Z3756⟩,⟨Z797,(R Z1795 u97 97),Z2787,(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4110,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1119 82),Z2045,(R u61 Z3187 61)⟩,⟨Z388,(R u18 Z1302 18),Z2255,Z3539⟩,⟨Z654,Z1514,Z2594,Z3800⟩,⟨Z917,(R u98 Z1840 98),(R u128 Z2902 128),Z3955⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4136,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1181 u95 95) u119 119),Z2094,(R u128 (R u127 Z3295 127) 128)⟩,⟨(R u65 Z440 65),(R (R Z1367 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3615⟩,⟨Z705,(R (R Z1628 u31 31) u64 64),Z2654,Z3863⟩,⟨Z963,(R Z1903 u97 97),(R (R Z2959 u123 123) u125 125),Z3978⟩⟩,⟨⟨⟨Z315,Z4164,Z315,Z315⟩,Z1214,(R u34 Z2134 34),Z3328⟩,⟨Z531,Z1421,Z2358,Z3670⟩,⟨Z755,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u61 Z2708 61),Z3907⟩,⟨(R u82 Z1010 82),Z1955,(R Z3015 u114 114),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4070,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1087 18),Z2020,(R u63 (R u61 Z3128 61) 63)⟩,⟨Z345,Z1271,(R (R Z2221 u111 111) u123 123),Z3488⟩,⟨Z632,(R (R Z1495 u95 95) u125 125),(R u128 Z2475 128),Z3762⟩,⟨Z811,(R u34 Z1802 34),(R Z2802 u114 114),(R (R Z3935 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,Z4118,Z194,Z194⟩,Z1135,Z2053,(R u128 Z3215 128)⟩,⟨Z402,(R u82 Z1319 82),(R Z2275 u76 76),Z3553⟩,⟨Z659,Z1528,(R (R Z2619 u55 55) u59 59),Z3829⟩,⟨(R Z938 u17 17),Z1866,Z2912,Z3960⟩⟩,⟨⟨⟨Z262,Z4140,Z262,Z262⟩,Z1190,Z2103,(R u128 (R u127 Z3299 127) 128)⟩,⟨(R u65 Z449 65),(R Z1388 u95 95),Z2331,Z3619⟩,⟨Z719,(R u128 Z1645 128),(R Z2671 u50 50),Z3872⟩,⟨(R u18 Z971 18),(R u34 Z1917 34),Z2965,Z4019⟩⟩,⟨⟨Z319,Z1218,(R u98 Z2154 98),Z3339⟩,⟨Z555,Z1429,Z2363,Z3686⟩,⟨(R (R Z775 u95 95) u111 111),Z1763,Z2736,Z3913⟩,⟨Z1025,(R (R Z1983 u47 47) u55 55),Z3085,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4076,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1094 18),Z2031,(R u63 (R u61 Z3138 61) 63)⟩,⟨Z349,Z1280,Z2228,Z3495⟩,⟨Z645,(R (R Z1499 u95 95) u125 125),(R u128 Z2481 128),Z3784⟩,⟨(R Z826 u76 76),(R u34 Z1814 34),Z2878,(R (R Z3939 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4124,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1155 u31 31) u55 55),Z2062,(R u128 Z3219 128)⟩,⟨Z406,(R u82 Z1328 82),Z2285,Z3575⟩,⟨Z665,Z1533,Z2630,Z3842⟩,⟨Z949,Z1886,Z2922,Z3966⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4156,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1197,(R Z2114 u97 97),Z3318⟩,⟨(R (R Z509 u66 66) u76 76),(R (R Z1392 u95 95) u123 123),Z2341,Z3635⟩,⟨Z724,(R u128 Z1651 128),Z2682,(R (R Z3895 u12 12) u76 76)⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),(R Z2990 u50 50),Z4030⟩⟩,⟨⟨Z330,Z1232,Z2170,Z3375⟩,⟨(R Z559 u76 76),(R Z1446 u76 76),Z2369,Z3706⟩,⟨Z780,Z1778,(R (R Z2750 u119 119) u125 125),Z3917⟩,⟨Z1053,Z1997,(R (R Z3094 u59 59) u64 64),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4061,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1065,(R (R Z2010 u111 111) u119 119),(R u128 Z3115 128)⟩,⟨Z335,Z1239,(R (R Z2195 u47 47) u59 59),Z3452⟩,⟨Z618,(R u61 Z1465 61),Z2381,Z3724⟩,⟨Z791,Z1791,Z2781,(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4105,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1109 82),Z2042,(R u61 Z3183 61)⟩,⟨Z378,(R u18 Z1293 18),Z2250,Z3517⟩,⟨Z651,Z1504,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3793⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),Z2898,Z3949⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4131,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1177 u95 95) u119 119),(R Z2089 u33 33),(R u128 (R u127 Z3292 127) 128)⟩,⟨(R u1 Z424 1),(R (R Z1363 u31 31) u59 59),Z2320,Z3602⟩,⟨Z695,Z1552,(R (R Z2646 u119 119) u123 123),Z3860⟩,⟨Z960,Z1898,Z2947,Z3975⟩⟩,⟨⟨⟨Z309,Z4161,Z309,Z309⟩,Z1211,(R u34 Z2128 34),Z3324⟩,⟨Z528,Z1401,Z2354,Z3649⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1735 98),(R Z2699 u114 114),Z3902⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),Z2998,Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4067,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1074 u81 81),Z2016,(R u63 (R u61 Z3125 61) 63)⟩,⟨Z342,Z1262,Z2211,Z3464⟩,⟨Z622,Z1479,(R (R Z2459 u47 47) u64 64),Z3758⟩,⟨Z805,(R Z1796 u97 97),Z2788,(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨⟨Z139,Z4111,Z139,Z139⟩,(R u82 Z1120 82),Z2046,Z3195⟩,⟨Z399,(R u18 Z1303 18),Z2257,Z3540⟩,⟨Z656,Z1516,Z2604,Z3813⟩,⟨Z924,(R u98 Z1841 98),(R u128 Z2903 128),Z3956⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4137,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1182,Z2096,(R u128 (R u127 Z3296 127) 128)⟩,⟨(R u65 Z443 65),Z1370,(R (R Z2328 u111 111) u125 125),Z3616⟩,⟨Z706,(R (R Z1629 u31 31) u64 64),Z2655,Z3864⟩,⟨(R Z964 u81 81),Z1905,(R (R Z2960 u123 123) u125 125),Z3979⟩⟩,⟨⟨⟨Z316,Z4165,Z316,Z316⟩,Z1215,(R u98 Z2145 98),Z3333⟩,⟨Z550,Z1424,Z2359,Z3680⟩,⟨(R Z772 u111 111),Z1746,(R u61 Z2709 61),Z3908⟩,⟨(R u82 Z1011 82),Z1958,(R Z3016 u114 114),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4073,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1088 18),Z2021,(R u63 (R u61 Z3135 61) 63)⟩,⟨Z346,Z1273,(R (R Z2222 u111 111) u123 123),Z3489⟩,⟨Z633,(R (R Z1496 u95 95) u125 125),(R u128 Z2477 128),Z3763⟩,⟨Z812,(R u34 Z1810 34),(R Z2804 u114 114),(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4120,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1151 u31 31) u55 55),Z2055,(R u128 Z3216 128)⟩,⟨Z403,(R u82 Z1322 82),Z2276,Z3559⟩,⟨Z660,Z1529,(R (R Z2620 u55 55) u59 59),Z3830⟩,⟨(R Z940 u17 17),(R Z1877 u33 33),(R u61 Z2917 61),Z3963⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4153,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1191,Z2106,(R u128 (R u127 Z3300 127) 128)⟩,⟨(R u65 Z450 65),(R (R Z1389 u95 95) u123 123),Z2332,Z3620⟩,⟨Z720,(R u128 Z1647 128),Z2679,Z3874⟩,⟨(R u18 Z972 18),(R u34 Z1918 34),Z2968,Z4024⟩⟩,⟨⟨Z320,Z1222,(R u98 Z2157 98),Z3341⟩,⟨Z556,(R Z1443 u76 76),Z2364,Z3688⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1769 u33 33),Z2745,Z3914⟩,⟨Z1038,(R (R Z1984 u47 47) u55 55),Z3091,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4077,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1095 18),Z2034,(R u63 (R u61 Z3139 61) 63)⟩,⟨Z350,(R Z1282 u81 81),Z2229,Z3496⟩,⟨Z646,Z1500,(R Z2483 u111 111),Z3787⟩,⟨(R Z829 u76 76),(R u98 Z1826 98),(R (R Z2880 u55 55) u64 64),Z3940⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4127,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1156,Z2063,Z3222⟩,⟨(R u1 Z417 1),(R u82 Z1329 82),(R u61 Z2286 61),Z3577⟩,⟨Z666,Z1534,Z2636,Z3848⟩,⟨Z950,Z1887,(R u61 Z2929 61),Z3969⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4157,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1199,(R Z2115 u97 97),Z3319⟩,⟨(R (R Z511 u66 66) u76 76),(R (R Z1393 u95 95) u123 123),Z2342,Z3639⟩,⟨Z735,(R u128 Z1652 128),Z2683,Z3896⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),Z2992,Z4032⟩⟩,⟨⟨Z331,Z1233,Z2179,Z3395⟩,⟨(R Z560 u76 76),Z1447,Z2371,Z3716⟩,⟨Z781,Z1779,(R (R Z2752 u119 119) u125 125),(R (R Z3918 u12 12) u76 76)⟩,⟨Z1057,(R (R Z2005 u111 111) u119 119),(R (R Z3096 u59 59) u64 64),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4062,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1069,Z2011,(R u128 Z3116 128)⟩,⟨Z336,Z1247,(R (R Z2196 u47 47) u59 59),Z3460⟩,⟨Z619,(R u61 Z1466 61),Z2435,Z3733⟩,⟨Z792,Z1792,Z2782,(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4108,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1113 82),Z2043,(R u61 Z3184 61)⟩,⟨Z379,(R u18 Z1297 18),Z2252,Z3524⟩,⟨Z652,Z1512,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3794⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),(R u128 Z2899 128),Z3951⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4132,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1179 u95 95) u119 119),Z2091,(R u128 (R u127 Z3293 127) 128)⟩,⟨(R u1 Z426 1),(R (R Z1364 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3613⟩,⟨Z700,Z1606,Z2647,Z3861⟩,⟨Z961,(R Z1900 u97 97),Z2948,Z3976⟩⟩,⟨⟨⟨Z310,Z4162,Z310,Z310⟩,Z1212,(R u34 Z2131 34),Z3325⟩,⟨Z529,Z1407,Z2356,Z3651⟩,⟨Z751,(R u98 Z1736 98),Z2700,Z3903⟩,⟨(R u82 Z1008 82),(R u98 Z1948 98),Z3001,Z4040⟩⟩⟩,⟨⟨⟨⟨Z88,Z4068,Z88,Z88⟩,(R u18 Z1081 18),Z2017,(R u63 (R u61 Z3126 61) 63)⟩,⟨Z343,Z1265,(R (R Z2217 u111 111) u123 123),Z3465⟩,⟨Z630,Z1481,(R (R Z2460 u47 47) u64 64),Z3760⟩,⟨Z806,Z1799,Z2789,(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z4112,(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,(R u82 Z1121 82),Z2047,(R Z3203 u64 64)⟩,⟨Z400,(R u18 Z1306 18),(R Z2272 u76 76),Z3542⟩,⟨Z657,Z1525,(R (R Z2615 u55 55) u59 59),Z3826⟩,⟨Z935,Z1850,(R u128 Z2905 128),Z3957⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4138,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1184,Z2100,(R u128 (R u127 Z3297 127) 128)⟩,⟨(R u65 Z446 65),Z1375,Z2329,Z3617⟩,⟨Z709,(R (R Z1630 u31 31) u64 64),Z2664,Z3866⟩,⟨(R Z966 u81 81),(R u34 Z1911 34),(R (R Z2961 u123 123) u125 125),Z3980⟩⟩,⟨⟨⟨Z317,Z4166,Z317,Z317⟩,Z1216,(R u98 Z2148 98),Z3335⟩,⟨Z551,Z1425,Z2361,Z3683⟩,⟨(R (R Z773 u95 95) u111 111),Z1751,Z2732,Z3909⟩,⟨Z1021,(R (R Z1979 u47 47) u55 55),(R Z3017 u114 114),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4074,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1089 18),Z2025,(R u63 (R u61 Z3136 61) 63)⟩,⟨Z347,Z1274,Z2223,Z3491⟩,⟨Z634,(R (R Z1497 u95 95) u125 125),(R u128 Z2478 128),Z3764⟩,⟨Z813,(R u34 Z1811 34),(R Z2805 u114 114),(R (R Z3937 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4121,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1153 u31 31) u55 55),Z2056,(R u128 Z3217 128)⟩,⟨Z404,(R u82 Z1323 82),(R u61 Z2282 61),Z3560⟩,⟨Z663,Z1530,Z2623,Z3831⟩,⟨(R Z941 u17 17),Z1880,(R u61 Z2918 61),Z3964⟩⟩,⟨⟨⟨Z287,Z4154,Z287,Z287⟩,Z1192,Z2109,(R u128 Z3316 128)⟩,⟨(R u65 Z452 65),(R (R Z1390 u95 95) u123 123),Z2333,Z3632⟩,⟨Z721,(R u128 Z1648 128),Z2680,Z3875⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),Z2969,Z4025⟩⟩,⟨⟨Z328,Z1225,(R u98 Z2158 98),Z3352⟩,⟨Z557,(R Z1444 u76 76),Z2365,Z3690⟩,⟨Z777,(R Z1770 u33 33),(R (R Z2747 u119 119) u125 125),Z3915⟩,⟨(R Z1048 u17 17),Z1988,(R (R Z3092 u59 59) u64 64),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4078,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1103 82),Z2039,(R u63 (R u61 Z3140 61) 63)⟩,⟨Z351,(R Z1285 u81 81),Z2231,Z3498⟩,⟨Z647,Z1501,Z2488,Z3789⟩,⟨(R u18 Z890 18),(R u98 Z1827 98),(R (R Z2881 u55 55) u64 64),Z3944⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4128,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1161,Z2064,Z3223⟩,⟨(R u1 Z420 1),(R u82 Z1331 82),(R Z2298 u47 47),Z3578⟩,⟨Z671,Z1535,(R (R Z2641 u119 119) u123 123),Z3849⟩,⟨Z951,Z1892,(R u61 Z2930 61),Z3970⟩⟩,⟨⟨⟨Z300,Z4158,Z300,Z300⟩,Z1200,(R Z2116 u97 97),Z3320⟩,⟨Z512,Z1394,Z2343,Z3641⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1653 u95 95),(R Z2694 u114 114),Z3897⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),Z2994,Z4034⟩⟩,⟨⟨Z332,Z1234,(R (R Z2191 u47 47) u59 59),Z3397⟩,⟨(R Z561 u76 76),(R u61 Z1454 61),Z2374,Z3719⟩,⟨Z785,Z1780,Z2753,(R (R Z3919 u12 12) u76 76)⟩,⟨Z1058,(R Z2006 u111 111),(R u128 Z3109 128),Z4056⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
