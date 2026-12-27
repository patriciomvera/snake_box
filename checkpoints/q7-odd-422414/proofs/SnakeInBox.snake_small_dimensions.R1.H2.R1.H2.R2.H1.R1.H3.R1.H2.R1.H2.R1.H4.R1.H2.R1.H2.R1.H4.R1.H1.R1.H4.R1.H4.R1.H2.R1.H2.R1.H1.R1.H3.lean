import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2261233 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 827438) (lf 90119) (lf 90119)) (lf 12416524455) (lf 133605361344659) (lf 991335)) (node (node (lf 918828892453707914) (lf 138552827412566) (lf 918828892453707914) (lf 918828892453707914)) (lf 7852236853) (lf 9150562459341049888920) (lf 3260709)) (node (lf 47830836371475) (lf 1876173) (lf 1859683) (lf 3391851)) (node (lf 17044242358287) (lf 14832738507) (lf 68727060930605) (lf 138548666662936))) (node (node (node (lf 9597689991) (lf 15435874358) (lf 9597689991) (lf 9597689991)) (lf 1417261) (lf 14564368533) (lf 136904835801273)) (node (node (lf 1187857) (lf 138553498501216) (lf 1187857) (lf 1187857)) (lf 1515577) (lf 120410617757850) (lf 3391803)) (node (lf 119309428007063) (lf 127008023044231) (lf 7047274535) (lf 3162487)) (node (lf 88521223381137) (lf 114912858267791) (lf 1974385) (lf 131951865233436))) (node (node (node (lf 110511187435657) (lf 16643981370) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488486540) (lf 118761685926086) (lf 139104597278908)) (node (node (lf 7674638247921714299016) (lf 131957099724906) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 68723570860085) (lf 139103053766869) (lf 3293515)) (node (lf 32437539397643) (lf 14027399305) (lf 132506789404873) (lf 9664118800)) (node (lf 1466531) (lf 123709085573325) (lf 1990771) (lf 16107044894))) (node (node (node (lf 11476787339) (lf 15369617486) (lf 11476787339) (lf 11476787339)) (lf 11879653521) (lf 123709622509769) (lf 3195149)) (node (lf 14161436819) (lf 1515681) (lf 9298154428528259072156) (lf 3539291)) (node (lf 85837127663781805736280084) (lf 129206375243915) (lf 1630362445917470762) (lf 10939990040)) (node (lf 56628003282983) (lf 8855446076609906966728) (lf 112434528969722038816768052) (lf 1876131)))) (node (node (node (node (lf 1204359) (lf 16107044910) (lf 1204359) (lf 1204359)) (lf 11879653513) (lf 1089990970954113170) (lf 942167)) (node (node (lf 43432789811215) (lf 126458467762266) (lf 43432789811215) (lf 43432789811215)) (lf 16443154611) (lf 51133398212635) (lf 3375405)) (node (lf 118207768879239) (lf 47834057990151) (lf 1089997568963535010) (lf 3178861)) (node (lf 1288046537603203086) (lf 15906513101) (lf 132507057873101) (lf 10469359644))) (node (node (node (lf 10134610055) (lf 16643981366) (lf 10134610055) (lf 10134610055)) (lf 7315365933) (lf 9003002018649834406036) (lf 1121530463204868280)) (node (node (lf 82209907429036952849072136) (lf 16107044965) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12416524441) (lf 68725987057755) (lf 3277117)) (node (lf 101715631349897) (lf 1646665) (lf 128108608643239) (lf 3375485)) (node (lf 123705863938193) (lf 114363102478478) (lf 1657386792527724592) (lf 1335326))) (node (node (node (lf 900812294652502150) (lf 14630469699) (lf 900812294652502150) (lf 900812294652502150)) (lf 1360113478899384334) (lf 118761685827734) (lf 3195139)) (node (node (lf 1204243) (lf 136355548954736) (lf 1204243) (lf 1204243)) (lf 12685058205) (lf 139103053766813) (lf 3457359)) (node (lf 50029859659787) (lf 8560262142083443769480) (lf 128108608430249) (lf 119856431841296)) (node (lf 1384611) (lf 132505178595529) (lf 7718199347) (lf 376867))) (node (node (node (lf 13624500363) (lf 133054732320846) (lf 13624500363) (lf 13624500363)) (lf 1080961228892078224) (lf 119311441666201) (lf 3375389)) (node (lf 117108257235091) (lf 12416589985) (lf 1585320401323098192) (lf 3473761)) (node (lf 121508719730843) (lf 129207314768011) (lf 130307900334251) (lf 10201096216)) (node (lf 88859811120682653817520134) (lf 8855446076609906933904) (lf 139104664576213) (lf 16241279011)))) (node (node (node (node (lf 1335443) (lf 475190) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 7852466261) (lf 712759)) (node (node (lf 43432789794823) (lf 136354072559706) (lf 43432789794823) (lf 43432789794823)) (lf 12685058197) (lf 1558295504352788506) (lf 3457327)) (node (lf 48929945346057) (lf 127007486189767) (lf 893029) (lf 3375473)) (node (lf 53328528793629) (lf 15906480269) (lf 130307900154029) (lf 113260167282716))) (node (node (node (lf 13355901063) (lf 14362001466) (lf 13355901063) (lf 13355901063)) (lf 12684992683) (lf 5973401623) (lf 1711436585663037500)) (node (node (lf 97316511015049) (lf 16644874360) (lf 97316511015049) (lf 97316511015049)) (lf 33539064487963) (lf 53332555767837) (lf 3195205)) (node (lf 7969822190145161576596) (lf 5973286921) (lf 127558852591782) (lf 3506557)) (node (lf 15100813465) (lf 62128917192783) (lf 132507057660081) (lf 548894))) (node (node (node (lf 5033271307) (lf 16107044931) (lf 5033271307) (lf 5033271307)) (lf 62125695688749) (lf 53332287348761) (lf 3350935)) (node (node (lf 10134659219) (lf 138555109113976) (lf 10134659219) (lf 10134659219)) (lf 16980091037) (lf 123709890863261) (lf 3277139)) (node (lf 120407060603027) (lf 58829979607051) (lf 9150666052579048063176) (lf 128652524994576)) (node (lf 1482921) (lf 132505178595473) (lf 134156727894226) (lf 1335354))) (node (node (node (lf 86321394720907) (lf 123159664394326) (lf 86321394720907) (lf 86321394720907)) (lf 63225878470707) (lf 136903762026649) (lf 3359007)) (node (lf 117110136348821) (lf 680003) (lf 1585320401054597152) (lf 3162467)) (node (lf 121508719730829) (lf 1679437) (lf 129758144315562) (lf 123155503644696)) (node (lf 1384489) (lf 102158438002440724053245970) (lf 139104933028021) (lf 16912769148)))) (node (node (node (node (lf 1543626759) (lf 14630469686) (lf 1543626759) (lf 1543626759)) (lf 58827831894059) (lf 16443416787) (lf 8121032793)) (node (node (lf 79174434898054) (lf 128657893703776) (lf 79174434898054) (lf 79174434898054)) (lf 3691405351) (lf 120410684874907) (lf 3408183)) (node (lf 119307280507029) (lf 127007083520135) (lf 1941733) (lf 3506545)) (node (lf 18143888220177) (lf 1504246261309063182) (lf 139104127393965) (lf 10469810204))) (node (node (node (lf 84122371432583) (lf 15435874362) (lf 84122371432583) (lf 84122371432583)) (lf 11879686285) (lf 119311441748167) (lf 139104664527037)) (node (node (lf 114910844559497) (lf 131956831289446) (lf 114910844559497) (lf 114910844559497)) (lf 1414163272302936090) (lf 123709890978005) (lf 3342661)) (node (lf 1269787) (lf 15638012103) (lf 66528037642313) (lf 85771570872336)) (node (lf 417827) (lf 53331750395921) (lf 1085497268139327664) (lf 15033171998))) (node (node (node (lf 10403029131) (lf 117661569302606) (lf 10403029131) (lf 10403029131)) (lf 62125695672337) (lf 103972048106303450790821912) (lf 3547567)) (node (lf 12013723795) (lf 1548473) (lf 9298167940976811344076) (lf 3359067)) (node (lf 119857237680266) (lf 129206509478091) (lf 9150666052578913616040) (lf 138548129792016)) (node (lf 1876149) (lf 132506252353737) (lf 1099011914909499570) (lf 14362632278))) (node (node (node (lf 95118293082253) (lf 128657222615126) (lf 95118293082253) (lf 95118293082253)) (lf 133052920774802) (lf 136903761928345) (lf 3522847)) (node (lf 30238650343447) (lf 1679561) (lf 1013430876934635680) (lf 3211625)) (node (lf 8117414157133615939724) (lf 7315628109) (lf 68727060930667) (lf 128653061865496)) (node (lf 7046832169) (lf 133604958691475) (lf 9150688575524852891828) (lf 13825065006))))) (node (node (node (node (node (lf 155655) (lf 1876014) (lf 155655) (lf 155655)) (lf 11342766217) (lf 981902380739747986) (lf 991319)) (node (node (lf 1171471) (lf 123159932829786) (lf 1171471) (lf 1171471)) (lf 12416622771) (lf 9150593986187843141784) (lf 3309861)) (node (lf 30238650327047) (lf 1876181) (lf 106994141352965631956762658) (lf 3457387)) (node (lf 1288047087694594070) (lf 15906480331) (lf 110016382146554406048989228) (lf 10469228572))) (node (node (node (lf 10134560903) (lf 15704342582) (lf 10134560903) (lf 10134560903)) (lf 7315234859) (lf 16443482325) (lf 136905574121688)) (node (node (lf 26940249612303) (lf 15435874405) (lf 26940249612303) (lf 26940249612303)) (lf 12416622745) (lf 1810525) (lf 3473723)) (node (lf 101715094446217) (lf 963883583378350214) (lf 6913024071) (lf 3252619)) (node (lf 10805813401) (lf 113813078204559) (lf 62129722499121) (lf 133051376877596))) (node (node (node (lf 110512261243017) (lf 16912449594) (lf 110512261243017) (lf 110512261243017)) (lf 26941189316623) (lf 972895731106496662) (lf 139104060407996)) (node (node (lf 7674638256168252850316) (lf 136355146301546) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 68723570860077) (lf 121510733455517) (lf 3342667)) (node (lf 50031738724379) (lf 15638143177) (lf 132506789404841) (lf 9664151568)) (node (lf 1859747) (lf 132505178595533) (lf 7852679219) (lf 16241279006))) (node (node (node (lf 13624270987) (lf 126457662455886) (lf 13624270987) (lf 13624270987)) (lf 16174686377) (lf 136904298930391) (lf 3457297)) (node (lf 1220629) (lf 1450145) (lf 9298167940976408625308) (lf 3318163)) (node (lf 85837127663781805736280076) (lf 129207314800843) (lf 1630362445917274154) (lf 10200924184)) (node (lf 30239724199943) (lf 8265082710607389065360) (lf 139104933028083) (lf 15436374118)))) (node (node (node (node (lf 1335431) (lf 16241279022) (lf 1335431) (lf 1335431)) (lf 15637815465) (lf 1744981) (lf 942135)) (node (node (lf 43433863553039) (lf 128657491050586) (lf 43433863553039) (lf 43433863553039)) (lf 12685090997) (lf 1558296054712647754) (lf 3359023)) (node (lf 83573018345606) (lf 56630151012359) (lf 1089999767986790562) (lf 3244397)) (node (lf 1318945) (lf 14027432077) (lf 132507057873069) (lf 10469425180))) (node (node (node (lf 11208351879) (lf 16912449590) (lf 11208351879) (lf 11208351879)) (lf 7315234829) (lf 1761367) (lf 136904768684216)) (node (node (lf 79724190736521) (lf 16108003440) (lf 79724190736521) (lf 79724190736521)) (lf 16711622825) (lf 53332555816989) (lf 3350935)) (node (lf 119309428007049) (lf 5973286983) (lf 127558852821190) (lf 3391869)) (node (lf 15100813469) (lf 114363102445710) (lf 1657386792259289136) (lf 376862))) (node (node (node (lf 1138699) (lf 15033172035) (lf 1138699) (lf 1138699)) (lf 1360112928808026126) (lf 118211594469526) (lf 3260675)) (node (node (lf 1543675923) (lf 138554572243056) (lf 1543675923) (lf 1543675923)) (lf 16980091061) (lf 139103322218709) (lf 3490127)) (node (lf 50031738740763) (lf 1663051) (lf 136905372803273) (lf 123154966773776)) (node (lf 1417379) (lf 114912858284177) (lf 134706483716307) (lf 1335342))) (node (node (node (lf 7453250302387237781643) (lf 136353267253326) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1466419) (lf 136903762043033) (lf 3391773)) (node (lf 99516339626131) (lf 103366442483872) (lf 12986944727638820388896) (lf 3490145)) (node (lf 103914386137229) (lf 981897982156300426) (lf 130307900137643) (lf 113259898847256)) (node (lf 92370185240710) (lf 8855446076609772716176) (lf 139104664576181) (lf 16241680498)))) (node (node (node (node (lf 89070240874630) (lf 548918) (lf 89070240874630) (lf 89070240874630)) (lf 1400875) (lf 7852433429) (lf 13798705061769037660214)) (node (node (lf 43433863667727) (lf 138553095848026) (lf 43433863667727) (lf 43433863667727)) (lf 16443220149) (lf 121510733439179) (lf 3506479)) (node (lf 88520954929301) (lf 113812943986823) (lf 958565) (lf 3408241)) (node (lf 18144022437905) (lf 8707854109071898132620) (lf 139104396091597) (lf 117658213859356))) (node (node (node (lf 13356032135) (lf 14630469690) (lf 13356032135) (lf 13356032135)) (lf 11611234445) (lf 5839151175) (lf 1711436585662906428)) (node (node (lf 114910844559503) (lf 16912449637) (lf 114910844559503) (lf 114910844559503)) (lf 33539064422427) (lf 68725987057741) (lf 3227973)) (node (lf 7969822186296669536392) (lf 7047028745) (lf 127008761233574) (lf 3539325)) (node (lf 15100813457) (lf 53331750412305) (lf 132506789224625) (lf 13825064990))) (node (node (node (lf 1812062219) (lf 16241279043) (lf 1812062219) (lf 1812062219)) (lf 26941189333009) (lf 53332287332377) (lf 3449251)) (node (lf 10403094675) (lf 139100905971869) (lf 139103322218653) (lf 3293523)) (node (lf 120407060603019) (lf 99739700883462732043010058) (lf 9150666052579048063144) (lf 131951059927056)) (node (lf 1876137) (lf 132506252353741) (lf 134156727894194) (lf 13825064995))) (node (node (node (lf 112709673787531) (lf 14362124374) (lf 112709673787531) (lf 112709673787531)) (lf 92487031301390908245950482) (lf 136904298930377) (lf 3408159)) (node (lf 954862087250813074) (lf 811075) (lf 12986944727638820388896) (lf 3195235)) (node (lf 6936696433977169445004) (lf 5436448843) (lf 1062978719843958954) (lf 10201374744)) (node (lf 3288670247) (lf 120410953392339) (lf 136905641074869) (lf 442414)))) (node (node (node (node (lf 4764852231) (lf 15033172022) (lf 4764852231) (lf 4764852231)) (lf 129204227498123) (lf 14295916693) (lf 66528306077785)) (node (node (lf 113259362508938) (lf 131956428636256) (lf 113259362508938) (lf 113259362508938)) (lf 3691405335) (lf 120960977617098) (lf 3424567)) (node (lf 101715631349911) (lf 127008023109831) (lf 2007269) (lf 3539313)) (node (lf 53328528777241) (lf 1504246261309030414) (lf 8855504637150434525356) (lf 15369207836))) (node (node (node (lf 92919001325703) (lf 15704342586) (lf 92919001325703) (lf 92919001325703)) (lf 15906250925) (lf 119311441748119) (lf 139104664395965)) (node (node (lf 114910844690577) (lf 133056342933606) (lf 114910844690577) (lf 114910844690577)) (lf 1414162721943142426) (lf 123709890977997) (lf 3211591)) (node (lf 32437673631771) (lf 13490512009) (lf 66528037642281) (lf 9663922192)) (node (lf 811043) (lf 62128917192777) (lf 132506990543024) (lf 1875998))) (node (node (node (lf 11476770955) (lf 119860592590926) (lf 11476770955) (lf 11476770955)) (lf 11879686289) (lf 123709622509781) (lf 3383707)) (node (lf 14161207443) (lf 1548465) (lf 8265136760400524181660) (lf 3391835)) (node (lf 119857170497674) (lf 113813212455051) (lf 1925227) (lf 85772107743256)) (node (lf 1026919682631073954) (lf 123709085524113) (lf 133605831098546) (lf 14630469667))) (node (node (node (lf 112710479126669) (lf 131955757547606) (lf 112710479126669) (lf 112710479126669)) (lf 1482805) (lf 9150593986187843240136) (lf 3178789)) (node (lf 47830836387863) (lf 1745097) (lf 123709823844512) (lf 3309929)) (node (lf 8117414155484147122316) (lf 6241755149) (lf 68726792478797) (lf 131951596797976)) (node (lf 7046897705) (lf 133605361377491) (lf 9298262528114529304756) (lf 14362001454))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15435874350) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749927) (lf 1089988771796639890) (lf 991287)) (node (node (lf 17043571204103) (lf 14630559834) (lf 17043571204103) (lf 17043571204103)) (lf 12685058227) (lf 9150593986187708924056) (lf 3326245)) (node (lf 47832447049751) (lf 125358554317000) (lf 133606435250403) (lf 3506539)) (node (lf 1288047087694594062) (lf 13758980237) (lf 110016824868412175078228012) (lf 10469269532))) (node (node (node (lf 11208302727) (lf 16107044918) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 14832803989) (lf 136905574121656)) (node (node (lf 44532435656719) (lf 15436914790) (lf 44532435656719) (lf 44532435656719)) (lf 16711622837) (lf 53332555817045) (lf 3506491)) (node (lf 119307280490633) (lf 1035941177416278150) (lf 56631493189671) (lf 3187075)) (node (lf 123705863938201) (lf 114363102478534) (lf 1657386792527921232) (lf 136349911810076))) (node (node (node (lf 756688309946753158) (lf 13825065027) (lf 756688309946753158) (lf 756688309946753158)) (lf 1360113478899417126) (lf 118761685926038) (lf 3162371)) (node (node (lf 7674638256168252850312) (lf 138554169589866) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 68723570860061) (lf 139103053766861) (lf 3359055)) (node (lf 32437673615379) (lf 14564270217) (lf 136904835915977) (lf 113259361976336)) (node (lf 434217) (lf 114912858316945) (lf 64329148424243) (lf 16643981342))) (node (node (node (lf 11476885643) (lf 128656685744206) (lf 11476885643) (lf 11476885643)) (lf 132503030800529) (lf 123709622509721) (lf 3490065)) (node (lf 29139004497941) (lf 12685090993) (lf 1843297) (lf 3375457)) (node (lf 103914386186389) (lf 120410416439435) (lf 1630361895557480490) (lf 10200989720)) (node (lf 56628540203047) (lf 8855378520966094717072) (lf 136905641320661) (lf 15704809578)))) (node (node (node (node (lf 1204363) (lf 16643981358) (lf 1204363) (lf 1204363)) (lf 15637881001) (lf 5973385299) (lf 843863)) (node (node (lf 25840603750411) (lf 131956025983066) (lf 25840603750411) (lf 25840603750411)) (lf 12416622741) (lf 1558296054712647706) (lf 3408175)) (node (lf 117657878806662) (lf 98531217821732469624815622) (lf 827491) (lf 3309933)) (node (lf 18144022470681) (lf 15906611405) (lf 139104127639757) (lf 10469457948))) (node (node (node (lf 13355835527) (lf 548922) (lf 13355835527) (lf 13355835527)) (lf 90673421238059478307651596) (lf 5973401683) (lf 2072701)) (node (node (lf 97316511015053) (lf 16241279077) (lf 97316511015053) (lf 97316511015053)) (lf 16711622809) (lf 68725718605853) (lf 3547567)) (node (lf 6789122479188201341064) (lf 5973352521) (lf 127558852821158) (lf 3416479)) (node (lf 10805780625) (lf 113813011087502) (lf 132507057856721) (lf 442398))) (node (node (node (lf 1006739467) (lf 15435874371) (lf 1006739467) (lf 1006739467)) (lf 1450033) (lf 1777753) (lf 3293443)) (node (node (lf 5570256915) (lf 136355683172466) (lf 5570256915) (lf 5570256915)) (lf 12684992669) (lf 123709890928797) (lf 3539279)) (node (lf 50031738707987) (lf 58829174317131) (lf 136905372803241) (lf 15369109520)) (node (lf 1482915) (lf 132506252353743) (lf 134706483585203) (lf 442403))) (node (node (node (lf 1155085) (lf 138552290541646) (lf 1155085) (lf 1155085)) (lf 32439284441139) (lf 136904298930389) (lf 3490077)) (node (lf 99516339658901) (lf 581699) (lf 1585320401323098144) (lf 3514795)) (node (lf 121506572181645) (lf 1053955576194228362) (lf 129758144512202) (lf 117657945423896)) (node (lf 126455112851618) (lf 1728595) (lf 134706483601589) (lf 16643981347)))) (node (node (node (node (lf 1105927) (lf 13825065014) (lf 1105927) (lf 1105927)) (lf 32438747504683) (lf 14564368595) (lf 2039929)) (node (node (lf 113809185431691) (lf 15369764960) (lf 113809185431691) (lf 113809185431691)) (lf 16443154581) (lf 121510733439131) (lf 3522863)) (node (lf 84122774184073) (lf 127008023060679) (lf 1876195) (lf 3457393)) (node (lf 53328528793625) (lf 1695823) (lf 139104396091565) (lf 119857237147676))) (node (node (node (lf 7305658333200028598407) (lf 15033172026) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218155) (lf 5839151127) (lf 1711436585126035516)) (node (node (lf 97316510998665) (lf 16913309820) (lf 97316510998665) (lf 97316510998665)) (lf 1414163272303001642) (lf 53332555702301) (lf 3260741)) (node (lf 7969822190145161576584) (lf 14027399367) (lf 1908841) (lf 3383707)) (node (lf 319523) (lf 62127843434513) (lf 132506990739664) (lf 14362001438))) (node (node (node (lf 5033287691) (lf 16643981379) (lf 5033287691) (lf 5033287691)) (lf 62125695688745) (lf 53332287234073) (lf 3482023)) (node (lf 12013707411) (lf 139100905906333) (lf 139103053717661) (lf 3342675)) (node (lf 85772310036618) (lf 99740291233316286277107722) (lf 8855486620552901755048) (lf 133050571571216)) (node (lf 1482925) (lf 123709085556881) (lf 134156727763122) (lf 13825761358))) (node (node (node (lf 95118293049483) (lf 15369683030) (lf 95118293049483) (lf 95118293049483)) (lf 133602810945683) (lf 123709622395033) (lf 3473695)) (node (lf 954862087519248530) (lf 696393) (lf 123709890896033) (lf 3309923)) (node (lf 8117288054694580748428) (lf 6241755211) (lf 129207784521898) (lf 15369175064)) (node (lf 2751782921) (lf 133605092925651) (lf 139104664330421) (lf 475182)))) (node (node (node (node (lf 2617434119) (lf 827446) (lf 2617434119) (lf 2617434119)) (lf 94569476931722) (lf 14832836821) (lf 136905641238745)) (node (node (lf 113259362508934) (lf 133055940280416) (lf 113259362508934) (lf 113259362508934)) (lf 3691307031) (lf 120960977617050) (lf 3522871)) (node (lf 101715094462601) (lf 118211393151111) (lf 1892455) (lf 3309941)) (node (lf 53328528777233) (lf 1504245711217672206) (lf 9298226494919463764140) (lf 126454307012636))) (node (node (node (lf 110511187370119) (lf 16107044922) (lf 110511187370119) (lf 110511187370119)) (lf 15906349229) (lf 119311441649815) (lf 139104597410012)) (node (node (lf 6493974569610265067656) (lf 136354877866086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1548349) (lf 139103322218715) (lf 3162443)) (node (lf 50029859676187) (lf 14564335817) (lf 108807751456828358694338600) (lf 10939924496)) (node (lf 1368227) (lf 53331750363153) (lf 132506722107568) (lf 15435874334))) (node (node (node (lf 13624254603) (lf 123159127523406) (lf 13624254603) (lf 13624254603)) (lf 16174686381) (lf 136903762043093) (lf 3178761)) (node (lf 12013756563) (lf 1548449) (lf 9298167940976811344028) (lf 3473755)) (node (lf 1286173) (lf 129207314784459) (lf 59930564976683) (lf 10200793112)) (node (lf 1368103) (lf 132505178546321) (lf 2007157) (lf 14631067738))) (node (node (node (lf 112711552966797) (lf 133055269191766) (lf 112711552966797) (lf 112711552966797)) (lf 4094074931) (lf 8265118743802991411352) (lf 3195173)) (node (lf 47832447000599) (lf 1876169) (lf 123709823778976) (lf 3342697)) (node (lf 8117414157133615890572) (lf 7315496973) (lf 68726792478765) (lf 133051108442136)) (node (lf 7046766601) (lf 120410953375891) (lf 9298276040562678857908) (lf 14630469678))))) (node (node (node (node (node (lf 1138823) (lf 15704342574) (lf 1138823) (lf 1138823)) (lf 12416589993) (lf 1089990970819895442) (lf 942183)) (node (node (lf 25840603766799) (lf 15369715802) (lf 25840603766799) (lf 25840603766799)) (lf 12148170901) (lf 1794139) (lf 3211559)) (node (lf 118207768879251) (lf 1630279) (lf 1053968771944571042) (lf 3539307)) (node (lf 1288047087694561294) (lf 14832771277) (lf 139104396091627) (lf 10940022812))) (node (node (node (lf 13355786375) (lf 16241279030) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 16443416725) (lf 136905573990584)) (node (node (lf 82209907429036952849072140) (lf 15705350250) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 136901614280857) (lf 53332555817037) (lf 3522875)) (node (lf 119309428007061) (lf 1035945575462789254) (lf 128108608643271) (lf 3219847)) (node (lf 10805813393) (lf 936862535504150670) (lf 1657386792527921200) (lf 138548935098396))) (node (node (node (lf 900812294115631238) (lf 14362001475) (lf 900812294115631238) (lf 900812294115631238)) (lf 1360113478899417102) (lf 972895731106496662) (lf 3187075)) (node (node (lf 7674638256168252833928) (lf 133057014022256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11658900734476825231388) (lf 121510733389981) (lf 3408207)) (node (lf 32437673615371) (lf 15638012041) (lf 136904835915945) (lf 117657408552976)) (node (lf 10773348927599370633250) (lf 123709085573321) (lf 7718330419) (lf 16912449566))) (node (node (node (lf 13624369291) (lf 131955220676686) (lf 13624369291) (lf 13624369291)) (lf 16174686353) (lf 136903762043081) (lf 3522833)) (node (lf 86321931657363) (lf 12685090977) (lf 53332555735073) (lf 3408225)) (node (lf 121506572230805) (lf 129206509461643) (lf 130307900334283) (lf 10201022488)) (node (lf 56628003266567) (lf 8855446076609906966672) (lf 136905641320629) (lf 16107462768)))) (node (node (node (node (lf 1335435) (lf 16912449582) (lf 1335435) (lf 1335435)) (lf 15637749897) (lf 6241853525) (lf 843831)) (node (node (lf 25840603750407) (lf 133055537627226) (lf 25840603750407) (lf 25840603750407)) (lf 16443187381) (lf 1558296054712582170) (lf 3440943)) (node (lf 1253401) (lf 118211393167559) (lf 860261) (lf 3285391)) (node (lf 18144022470673) (lf 14832738445) (lf 139104127639725) (lf 10469531676))) (node (node (node (lf 11208417415) (lf 13825065018) (lf 11208417415) (lf 11208417415)) (lf 11879686315) (lf 5973401671) (lf 1711436585663037532)) (node (node (lf 88520417992841) (lf 16242221170) (lf 88520417992841) (lf 88520417992841)) (lf 136901614182553) (lf 68725987057749) (lf 3178821)) (node (lf 7969714099905612644488) (lf 7047159881) (lf 1044962122311188646) (lf 3473789)) (node (lf 123705863905425) (lf 1712209) (lf 132507057856689) (lf 475166))) (node (node (node (lf 1812045835) (lf 15704342595) (lf 1812045835) (lf 1812045835)) (lf 26941189365777) (lf 66526963769431) (lf 3326211)) (node (node (lf 5570453523) (lf 138554706460786) (lf 5570453523) (lf 5570453523)) (lf 16980091053) (lf 139103322218701) (lf 3162451)) (node (lf 50031738707979) (lf 58829979639883) (lf 136904835670185) (lf 126453501706256)) (node (lf 1417385) (lf 123709085573265) (lf 133605898215603) (lf 1335350))) (node (node (node (lf 9887797121271134789642) (lf 119861129461846) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 32439284424723) (lf 123709622493337) (lf 3522845)) (node (lf 117108525703317) (lf 614467) (lf 1585320401323032608) (lf 3539297)) (node (lf 121508719730837) (lf 1053962173263995018) (lf 129758144512170) (lf 119856968712216)) (node (lf 126455045701766) (lf 63228026216531) (lf 139104933028053) (lf 16644333688)))) (node (node (node (node (lf 2617319431) (lf 14362001462) (lf 2617319431) (lf 2617319431)) (lf 58827831877675) (lf 14832804051) (lf 8121131113)) (node (node (lf 113809185431687) (lf 126458870415456) (lf 113809185431687) (lf 113809185431687)) (lf 9002857885867424759956) (lf 121510733373595) (lf 3162419)) (node (lf 101715094462613) (lf 118210990497927) (lf 1908965) (lf 3482023)) (node (lf 53328528793617) (lf 1504246261309063238) (lf 132507057627309) (lf 123155772080156))) (node (node (node (lf 9740205152083657170950) (lf 1876026) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12685025453) (lf 5839052823) (lf 139104664527069)) (node (node (lf 114910844559501) (lf 128658296356966) (lf 114910844559501) (lf 114910844559501)) (lf 1414163272303001626) (lf 68725987057693) (lf 3293509)) (node (lf 7969822190145161560200) (lf 14564270279) (lf 66528037642343) (lf 83572547584016)) (node (lf 352291) (lf 62128917192781) (lf 132506990739632) (lf 14630469662))) (node (node (node (lf 9597722763) (lf 16912449603) (lf 9597722763) (lf 9597722763)) (lf 62125695688721) (lf 66526963769369) (lf 3514795)) (node (lf 10403111059) (lf 1135011022027194524) (lf 139103053652125) (lf 3211609)) (node (lf 119857237680274) (lf 120410416455883) (lf 9150634525732254580904) (lf 136349106503696)) (node (lf 1876141) (lf 132505178579089) (lf 1099011914909499570) (lf 14362001443))) (node (node (node (lf 112710479093899) (lf 126458199326806) (lf 112710479093899) (lf 112710479093899)) (lf 98968060313746) (lf 136904298930329) (lf 3490079)) (node (lf 1237015) (lf 11953940565911115726914) (lf 123709823844560) (lf 3342691)) (node (lf 8117414157133615939732) (lf 5436448781) (lf 1941613) (lf 126454038577176)) (node (lf 7046766631) (lf 133605361361107) (lf 9298276040563618513108) (lf 548910)))) (node (node (node (node (lf 4765048839) (lf 1876022) (lf 4765048839) (lf 4765048839)) (lf 128654404575394) (lf 16443449557) (lf 136905641238713)) (node (node (lf 113259295359110) (lf 136354475212896) (lf 113259295359110) (lf 113259295359110)) (lf 11437233557518980268054) (lf 120960977551514) (lf 3359035)) (node (lf 119307280507017) (lf 127007486173319) (lf 7047274567) (lf 3342709)) (node (lf 53328528744465) (lf 114912858300615) (lf 9298240007367613317292) (lf 128653330300956))) (node (node (node (lf 92919001391241) (lf 16241279034) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 118211661586583) (lf 139104597409980)) (node (node (lf 7674566190327676371080) (lf 138553901154406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 33539064504349) (lf 123709890977949) (lf 3244363)) (node (lf 32437539397651) (lf 15638077641) (lf 136905372803303) (lf 9664053264)) (node (lf 1400995) (lf 62128917192721) (lf 1085497268139327664) (lf 15704342558))) (node (node (node (lf 10403045515) (lf 13825253454) (lf 10403045515) (lf 10403045515)) (lf 132503030833297) (lf 119311441764505) (lf 3178765)) (node (lf 14161240211) (lf 1515697) (lf 9298167940976811278492) (lf 3490139)) (node (lf 33537051025421) (lf 120410282221707) (lf 1630362445917470794) (lf 10200834072)) (node (lf 30239724216359) (lf 132506252353681) (lf 68727597867123) (lf 15033720928))) (node (node (node (lf 918828891648401546) (lf 136353804124246) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094107701) (lf 9150593986187843240088) (lf 3227941)) (node (lf 30238650327059) (lf 1745101) (lf 123709555343520) (lf 3359083)) (node (lf 18144022454287) (lf 14027432139) (lf 68727060930637) (lf 136349643374616)) (node (lf 11879653543) (lf 133605092909203) (lf 991347) (lf 15033172014))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ffa469c3fb0881 0x161246ac74b04ae 0xec41cb48d78a22 0x236e19e830491b3) (w 0x23761d683350751 0x91a46fc3070881 0x1cd433848e1810e 0x238e03080988ce3)) (q (w 0x20d2472c3c50751 0x141429548e78296 0x23ae234830491d3 0x1b92345c7350d15) (w 0x23be0c388ed8ce2 0x1d3a34fc7350d3d 0x1cea478c8b9077e 0x126a479c7c1077e))) (q (q (w 0x8142ac48f586c6 0x23e601483aa91ef 0xeac47dc37f11b5 0x23fe39a871091fb) (w 0x24061e283cb0609 0x19e2481c35b0609 0x24160c286798cb2 0x161435987230e15)) (q (w 0x1bb4332458585ee 0x241e2e5856c8ccb 0x19d2484c68b0e21 0x13c2485c6910e2e) (w 0x1122486c3bf033e 0x52c0c2490f8212 0x203430187fa9223 0x180c30888289227)))) (q (q (q (w 0x21fc3028816922b 0x23f41d6487f922a 0x1804302882091fb 0x20a430788bc922f) (w 0x86412348bd922e 0x19ec3928696922f 0x17f2139c1c704e6 0x940244697851e)) (q (w 0xcd419e84489233 0xc941e183049237 0x242c0c2491d866a 0x65407c8186923f) (w 0x248e14182769243 0x23ea492c5870b69 0x13ec27e8927882a 0x18aa494c49f093a))) (q (q (w 0x178c2ea492b88d6 0x24be23b8136925b 0x24c6395872d0dcd 0x1ca2499c3cd09fd) (w 0xb443e349358cb6 0x24e637686ea926f 0x13fa364c7170d91 0x1bb4365493b87b2)) (q (w 0x1a6a49ec6930d97 0x23b427746538ca6 0x5440a980128d37 0x250639a86d8927f) (w 0x195c35249438dca 0x1a8639686a0928b 0x251436f49478ce6 0x1f4449f8832928b))))) (q (q (q (q (w 0x1f763ee80129293 0x4a4a5c9410e51 0x1f7c009494d8fe2 0x1f463e880128fbf) (w 0x1a1417b86510d71 0x25461e38304929f 0x13ec27f84cf0996 0x255618d83a492a7)) (q (w 0xc124a8c4bb12a1 0x127a4abc4cf0996 0x23aa4acc4c506ae 0x195434848eb88be) (w 0x56400681568d23 0x5661e0830482af 0x1f8618287e10025 0x18f24adc26b056d))) (q (q (w 0x1c6a4aec5190a36 0x20524afc5ab0cb2 0x4324b0c86b0c0a 0x18443da496381ae) (w 0x1f3c00949658f5a 0x259e32c86948f9f 0x20a24b4c4c50609 0x25ae40d8817089e)) (q (w 0x19da4b6c72d0e55 0x11ac31346578cae 0x21d43ec81da8cef 0x25be35782f68fb3) (w 0x25c628c851b0c7d 0x1fc645a87f103b5 0x25ce232847710fd 0x1eb44bac6050f89)))) (q (q (q (w 0x71c328868492ef 0x1a1606d849c8ca3 0x174a4bcc5e30c4d 0x227a4bdc5150a36) (w 0x1a624bec81b0c0a 0x178c2e946998d42 0x24d649a86c492ff 0x1b124c0c5050add)) (q (w 0x261637289838e6a 0xeaa4c3c72d0db5 0xc3c1d549898636 0x24be156892e9317) (w 0x19d24c6c5e30c45 0x26461cd898f8d92 0x264e43d853f10ed 0x3d24cac5930b75))) (q (q (w 0xa46148842502de 0x1eac3fc8991030d 0xe940318098932f 0xe0418249998756) (w 0xf044cdc4fd074a 0x267e1b2849a933b 0x4a4d0c7cb0025 0x131c0ba47d58faa)) (q (w 0x145428d85d09347 0x9244858186934b 0x26a648e85bc934f 0xc1448e85970b69) (w 0x7fc10285bc923b 0x145c28d86249357 0xcf41a185bc935b 0x195632a8714935f)))))) (q (q (q (q (q (w 0x113c40647158b56 0x12b4441444f8ff6 0x15c24d8c7971142 0x167a4d9c231047a) (w 0xfaa4dac5190712 0x1bfa4dbc2fb05fe 0xc7c1d549b98e6a 0xb1410c82b89377)) (q (w 0x16c03080bc937b 0x1bfe47f86fe937f 0x110a4e0c5610b4e 0x79444449c387e6) (w 0xebc1d549c59032 0x272628c859c938f 0x19ec4e5c7250c89 0x92a4e6c1c7000a))) (q (q (w 0x2c409649cf8432 0x274e1a2804693a3 0x191632386450009 0x13ca323c335064d) (w 0x25b438944f388ae 0x275601883aa8e27 0x191e1d686470751 0x7b24ebc41709c5)) (q (w 0x86440641ed837a 0xf2418249d99082 0x196632c86a693b7 0x14260e185150a11) (w 0xeb2353c69f0e51 0x18c2ba49dd86c6 0x242412449df80c2 0x278e2c3856e93c3)))) (q (q (q (w 0x18f2362c8ff0d89 0x13044b448ff8b0e 0x23ac083844292d3 0x279638b87028887) (w 0x9c415b49e78d46 0x27a610c856284e3 0x279e2b189e70571 0x190a380c72d0e01)) (q (w 0x15042da49eb8aee 0x2426484824693db 0x1b3e35787250d9d 0x254235ec7250d79) (w 0xf3427b49518972 0x27c61b184a093df 0x18d24f9c5ef0c81 0x116c18249f58af2))) (q (q (w 0x27de2258445061e 0x27e6230830f0891 0x105c27b839f0891 0x27e44fb8305082a) (w 0x27f61fd84a093f7 0xeb24ffc5790b51 0xc3c1824a018636 0x281625d83049407)) (q (w 0x281e01780330895 0x1114504c41d0609 0xe92505c3871236 0xd5c1824a0d861e) (w 0x16ec1058556941f 0x107c1824a118b6a 0x116c23083049427 0x285e18e844a942b))))) (q (q (q (q (w 0xc1250cc4730609 0x105c1824a1b866e 0x18ac14785fa943b 0x12e45024a1f8c46) (w 0x14d42ee86229443 0x189c10685549447 0x7ac2964a258c46 0x5661e38158944f)) (q (w 0x4a34ac95f0d29 0x1ca431a47618ec2 0x272c357465b8cb6 0x2732357c2f7000a) (w 0x17f24afc26d04de 0x5ca4e5c63b0526 0x13ea514c075059a 0x4a515c445082e))) (q (q (w 0xf6418241c98392 0x13fc1c384fa945b 0x253e4a781c6945f 0x28c627e833d09f5) (w 0x141a519c41f0c79 0xcdc19145078a2a 0x137417f84de946b 0x137e1df84f089bb)) (q (w 0x111251bc6ed0e31 0x23ac4874a3987f6 0x28ee21185d0921f 0xe9251ec3f7093a) (w 0x12f43204a3f86c6 0x153c23386229483 0x188c10686269487 0x112c19b8444948b)))) (q (q (q (w 0x1fcc0438740948f 0x8ae115894e9493 0xe0c11e85670b35 0x292e320863d0ba2) (w 0x60c526c8ed09d9 0x12841c0849c949f 0x294e07d818294a3 0x13f252ac72d0ce5)) (q (w 0x14c252bc1b307aa 0xae252cc33f066a 0x118c2224a5b928e 0x297e11e863c94bb) (w 0x127424d806706d9 0x13ec0d483e486db 0x298617f82fb09ee 0x1b622cec38d0b39))) (q (q (w 0x16da32dc48b0cb6 0x26142744a6384c6 0x157a532c3b10732 0xcec0244a678af2) (w 0x14fc2de4a69804e 0x29b60a5818294d7 0x13b2537ca49030d 0x295436d4a718862)) (q (w 0x52c2478a6d0db7 0x11d4237830494ab 0x28662368a1894e7 0x123a516c3d31459) (w 0x167253ac34f027a 0x16762de85b50476 0x1c0e38187170db9 0x29de1a785650916))))))) (q (q (q (q (q (q (w 0x26bc2db85970609 0x29ee47684f094f3 0x2241d98a7d830a 0x2a0609d818294ff) (w 0x2a0e39b818f0eb5 0x31c06180210091 0x2a1e18d844a950b 0xea2544c4a9091d)) (q (w 0x13b2545c06700be 0x2a3e2468a8d9286 0x1baa548c58d0ad9 0xfec3fe4a37946e) (w 0x2a5613585d49527 0x13c454bc985072d 0x2a6e53d81829533 0x202254ec3b10b49))) (q (q (w 0xf7c39f4a9f8762 0x2a8e0ca87629543 0x4b235cc6b905ed 0x248c3134aa58072) (w 0x2aa630787f2954f 0x18044024aab900a 0x1fec3068804955b 0x2ac60a587f4955f)) (q (w 0x872559c1af09fd 0x18d255ac277001a 0x1fd416282b70d4e 0x24fc3c4813904d6) (w 0x23b40c1493f8f96 0x2ae63e58276956f 0x111234ec6ad0d39 0xe9255dc4410062)))) (q (q (q (w 0x9da55ec3a9005a 0x1f2c4ab8641050a 0x1c0aa4abf9006 0xb1415b4ac18012) (w 0x169451b84e89587 0x111406c8276958b 0x176c20f85ed0f96 0x244c55585050ba2)) (q (w 0x2aac28285d10bca 0x2aec1928440958f 0x934061873e9593 0x28e04180a30316) (w 0xc9e1d28abd064d 0x2892565c8ed0309 0x118c27b4acd88c6 0x2b46032821c959f))) (q (q (w 0x176c2ba82891569 0x164455585050ba2 0x1f2c56383050706 0x65c3d54ab59006) (w 0xe341c484f6958f 0x118c56ac30515a7 0x2243d54ad787ea 0x6440ba878895b3)) (q (w 0x248c3144adb8316 0x1cc431785dd0ba6 0x1bac29586ed0872 0xec456284e90a6a) (w 0x203c4aa84a90ff2 0x1ff41c1858d0712 0xfd41ff83fb060a 0x2ad42bb88030f96))))) (q (q (q (q (w 0x1fca56ecaab0a0a 0x2b863fd8adf8c22 0x18aa56ec80915ba 0x2b8e2a3852d0402) (w 0x76c2f38aa70ba5 0x164440187cb15c6 0x1fec1fa83ff060a 0x2aac2828ab51006)) (q (w 0x2a9e56e8adf089a 0x1644006821d0ae9 0x2b7618284030706 0x2a9c3ff8ad715c1) (w 0x127a553cab51006 0xe342c8857515a2 0x14141fb83050706 0x1acc17b4ad18ffa))) (q (q (w 0x4e456d87aa8d67 0x1b9c36c84ed091a 0x1cac394872d0e6a 0x17742fe82950c5e) (w 0x1b6640784a91006 0x1bb439886170c5d 0xec456284e90dd6 0x38420189550ff2)) (q (w 0x20341f686d90ba6 0x203c2548505090e 0x13bc0c581308c2f 0x1cb429586e7087e) (w 0x18bc0e8872b0ab2 0x177434b85fd052a 0x1694389862e8db3 0x14b419081ea8dd7)))) (q (q (q (w 0x2ae2395c5590a56 0x1b642e9872b03a2 0x25543b187f90762 0x1134227845707fe) (w 0xe4440784a90c2e 0xe0c2c6838d0712 0x15dc40187cb060a 0x20245558505156a)) (q (w 0xc8a227caa7101a 0x14b4019801306ce 0x8d42ac85750a56 0x1b942744617839e) (w 0x14b401983228db3 0x14d439ac52b0e57 0x113c1fa89129573 0x14ca227caa7156a))) (q (q (w 0x2b4247bc52b11ee 0x2aac55a87cb089e 0x10e456a444f9006 0x2b5655a880307ea) (w 0x121c55a87cb15b9 0x23dc22787ff15aa 0x2a9c55588030a0a 0x190416e84fa95af)) (q (w 0x174c55f859e95b7 0xbfc1fc84190c2e 0x2b5455a87cb15ae 0x141447b844f0ffe) (w 0x2b445538aab1006 0x2aac55a88030f96 0x185e29f8622889f 0xfd420a84191226)))))) (q (q (q (q (q (w 0x200c2278589060a 0x1eaa227caab156a 0x178c31e4aa78296 0x2a8e55187aa956b) (w 0x2afe3e58013020e 0x2b46109834b0ae1 0x1fd456ac14b0575 0x2b760c887aa95af)) (q (w 0x126a572c359064d 0x1cfa573c35d0976 0xebc1da84fd0352 0x2bae0a5848e95d3) (w 0x126a35bc6b705ed 0x2ab44064aed86ba 0x2bbe28085d0955b 0x17442ed82890bf9))) (q (q (w 0x2bce0ca87aa95e3 0x13ba57ac4631591 0x22457bc399130a 0x1b3e36782f695f3) (w 0x1cfa558cab10f55 0x11c43134afb84ce 0x2bfe37686de95fb 0x2b5a580c1b307c9)) (q (w 0x2b5e3d5826b0426 0x10a2581c1430fe9 0x116c5644b0581de 0x15b4034836a960f) (w 0x132c31e4b098ade 0x18f44074b0b8bd2 0x1fca586c4a30952 0x255c31e4b0f820a)))) (q (q (q (w 0x73c2ac87349623 0x374009821d1576 0x2c4e034836b093a 0x8740e78559144d) (w 0x179447b8b13063e 0x174417f841f0846 0x872513c0690bb6 0x37413b4b138462)) (q (w 0x1a43e5836b093a 0x107c2118a2713de 0xa2440187cb05fe 0x1cd2513c5d10bb6) (w 0x2c5656784f70c3a 0xd641bf864315e2 0x200c51383050702 0x15b40348b130ba2))) (q (q (w 0x113c55589810a0a 0x2aec4894a278f96 0x1f2c51e80dd0026 0x17442f2841f0bb6) (w 0x28f617f806906d6 0x1bb436f8aa71511 0x1b7e56b87f50d4a 0x1ff2553c31b0881)) (q (w 0x203c51e83630dbe 0x17442ed89810bd2 0x113c282856d0696 0x28f651387ff1556) (w 0x18ca36fc6df101d 0x190c36f4ad78d4e 0xc141ae83810ffa 0x200c51387ff147a))))) (q (q (q (q (w 0x15b40348b130696 0x2aac4c085050bb6 0x16d236fc7cb089e 0x6cc39f47cb8a7e) (w 0x28f60448184944f 0x61258bc3070735 0x24624c8c0891322 0x70c28349198406)) (q (w 0x7ae0de81ea8a0f 0x17da0f7c1bd03dd 0x146c2fc45f78a36 0x17ee28d85fa8bf3) (w 0x872285c1c30a15 0x6fc10f421d837e 0x9e60e08278843f 0x1a5a13bc1c104ed))) (q (q (w 0x146c2fe46978a36 0x166e28c859a8bfb 0x15422a9c5170aa5 0x145c2aa45518a2e) (w 0x156628b85588aab 0x155a2cfc5190b3d 0x70449145578a2e 0x272e21189ca9247)) (q (w 0xc32589c1c11625 0xbbc1aa430d85da 0xd4e177835286ab 0x178229ec50f0a79) (w 0x14442c145138a26 0xfc617883f08b07 0x140a0f4c1b503d1 0x6c449745038376)))) (q (q (q (w 0x9ce0dc82728bc3 0x2672497c4cd14c1 0x75c48e499d85f2 0x19363268004923b) (w 0x12327c64f0009 0x192c00246498c92 0x192e33d81c6800b 0x71a33dc67d038d)) (q (w 0x1a040e3467d8cfe 0x71e34181c68cff 0xbda116c6890459 0x1ad417b46818d62) (w 0x184e390861285ef 0x198a335c72d0cd5 0x1bb433646638e2e 0x199e35686668cdb))) (q (q (w 0x1bc2337c6ad0cdd 0x1c9430946838e4a 0x1a2639386f28c27 0x1922330c7270cc1) (w 0x1c9c33d46498e4e 0x1a0639386808cf7 0x1aca33ec7230cf9 0x1c3c00246ad8e46)) (q (w 0x19fe387867e800b 0x1b0217bc70f05ed 0x1b8c36946b18dc6 0x1936371864c8d67) (w 0x193a35ac6e30d6d 0x6f4009464f8d56 0x7360e68012837b 0x4a0e1c1c30025)))))))) (q (q (q (q (q (q (q (w 0x70400941bf837e 0x72e0e580128383 0x4a355c7a90025 0x1fac00946b78fc6) (w 0x1b4e3f380128d83 0x4a371c7870025 0x1f9400946ed8fde 0x4e39e80128de3)) (q (w 0x76a005c00b03b5 0x440ed400f801e 0x143417985028023 0x140e28a850a83b7) (w 0x29fa285c51b1395 0xc044ce46f3832e 0x1c5e1c084f68e1f 0x23dc390c9230c4d))) (q (q (w 0x6fc2e989ef063e 0xfe420a841906d6 0x1a418283f7082e 0x8740ea8276863f) (w 0xb8c2dd472381c2 0x244c21c88f70e4b 0x13f439185d3162a 0xd641bf806909ee)) (q (w 0x1b7c4c0831f0702 0x113c282856d1006 0x1c94404431f9556 0x1c9e4c386c68e47) (w 0x1902396c1431585 0x6ac3c4473d85ba 0x3c00581c08f0f 0x100c07085d28f53)))) (q (q (q (w 0x1f961c685ba8fc7 0x28ea159c2b30ac5 0x10642ed47e7882e 0x263c0c247eb8ba6) (w 0xdba4cec39d0fdf 0xeac1d289cb80c6 0x298630287f29477 0x149c3118a7f901a)) (q (w 0x1f9c56f87fb0882 0x2b0e20e84170846 0x111455d81130215 0x10a457080d509f6) (w 0x116c57041138baa 0x2a8440441138226 0x1eac4cb8a670112 0x3dc1cb86c70e02))) (q (q (w 0x1fec2208445060e 0x20341d7818b0c06 0x179427b84fb101e 0xd3c089841f0bd2) (w 0x201c1ca836d0ffa 0x2aac40183051586 0x9da089c501063e 0x1754214828701aa)) (q (w 0x16f411d89c8932f 0xb7427e4aa18b6a 0x116c50c8912962b 0x200c1828ac3132e) (w 0xa1413b49979556 0x179455389129587 0x44c3fc8997083e 0x44e5558803060a))))) (q (q (q (q (w 0x44c2e885e514fd 0x166a089c803060a 0x2b824cbc641047a 0x200c182811307ea) (w 0x18d44a5848e8227 0x2c6616284ad0286 0x2a9a58dc5e50c2d 0x12b453a4b1d87ea)) (q (w 0x2bbe1f68aee963f 0x289a590c6550b51 0x1b8433c81850112 0x62c3d5813d14ea) (w 0x13443c484a3145e 0x261c58f8786944f 0x1eac04483990d8e 0x13dc1d783d50e7e))) (q (q (w 0x289e1a78a2f144e 0x2c8e4dc85010abd 0xc7c4038a270225 0x2c964aa8ae0944f) (w 0x1fe41e084f70702 0x289e0898aab144e 0x299c2d285011571 0x1b1c4c187010e22)) (q (w 0x14042ed4ab98af2 0x76c32786f6964f 0xf540d484fc9653 0x2c643fa4b2b89a2) (w 0x29fa597c34f165b 0x2aac55c8b3188c6 0xe6255cc31f100e 0x2cac39f8ab915b2)))) (q (q (q (w 0x2cbc3c484d115d2 0x289c0898395069e 0xc7c40388090af2 0x2b660d584fc9573) (w 0x1e1a574c3c11649 0xd2c1c084fd165a 0x2ae43fc83c115d2 0x20242bc81131556)) (q (w 0x5e23c3c31f100e 0xb8c27e4ab98272 0x244c29f85bd0b3a 0x2aac316831f1006) (w 0x16f218fc11307a6 0x193c36a4ae995f6 0x1e1c598831e8dab 0x2c4d0431f944e))) (q (q (w 0x17523c3c00f0022 0x2c961358a2787da 0x2ad432083891629 0x203c26789130bc6) (w 0xe62596c113063e 0x2cbe04487ef8fde 0x2cc604483b50fdd 0x2c9e13583ed164d)) (q (w 0x2b3a599c0830309 0x2cb453f8ab50712 0x44c18f880f099e 0x294e09e8a52863f) (w 0x6c40d587630f12 0x1a9c15c4b2d8316 0x2cde0c98b30966b 0x1eaa59cc53f0b39)))))) (q (q (q (q (q (w 0xfec4894b0f961e 0x1ff425d837f0936 0x1c8a59dc113063e 0xd5c1c187f9166e) (w 0x294424d81390696 0x1eac3b1848107f6 0xbfc52b81b10e7e 0x1ff425d84f709fa)) (q (w 0x120659d8113063e 0x126a391c3570751 0x12ec56783fb06fe 0x1ff42408ae1166f) (w 0x2c6a089c113063e 0xc1c1cb431f88da 0x2cee4a5848c8903 0xd3c3178935072d))) (q (q (w 0x2cb43d549358af2 0xfbc24686e10cf2 0x17fc40643ef9606 0x15e41a7865a9607) (w 0x202c30587f28cb7 0x1e1a59ec113165b 0x2cfe40182a50556 0x18ca5a0c6db0919)) (q (w 0x2d0e0a18b3b9676 0x17142464b45858a 0x13ea2e2c6330e5a 0x12b43c48b478356) (w 0x120624084409693 0x15d45a5c2350b3d 0x11225a7c56d169b 0xac0de4b5181ee)))) (q (q (q (w 0x2d562c38b0896a7 0x160e2c186b50e19 0x26825abc0631341 0x19c2228abb01ae) (w 0xfcc5acc49b093a 0x2a2c55e89a096b7 0x12b45a244998932 0x16042bf894e968b)) (q (w 0x2d7e4b6863096bb 0x1cb25b0c5790b49 0xb843154b638cb2 0x163c145878696cb) (w 0x2914313863d0c82 0x18f25b3c8030bde 0x2da62f78997932e 0xd2c5b5c139093d))) (q (q (w 0x2dbe170862696db 0x126a5b8c6090ff5 0xd8c5a74b738696 0x2dd61f68444969f) (w 0x17125bbc5dd0dd5 0x12322e2c4ad0286 0x190a5bcc13d095a 0xa4c2fc4b7b8526)) (q (w 0x5e406980f296fb 0xb42254b7f82fa 0x18f45be86429703 0x1904168878896fb) (w 0x11025c1c4a30956 0x2e16245830707da 0x190a5c3c3810ad9 0x128c2c98b8985a2))))) (q (q (q (q (w 0x1e1a5c5c4ab0f12 0x1b3c1f847879006 0x2e361a7848a8d9f 0x16ea5c7c01b0619) (w 0x2bee1d783b315f6 0xc12558cab10919 0x122a5c8c4d509ae 0x14141f6856d0696)) (q (w 0xfd45824b938dbe 0x83c09a4b058bd2 0x28ce20e8a32972b 0x101a5c2cb8511b1) (w 0x2e5e224844101b6 0x15042954b99862a 0xbec5cc4b9b862a 0x2e761f6848c9733))) (q (q (w 0x14aa5cfc02f03d5 0x3341f84ba1862a 0xce419a85b49747 0x16ec19f85b6974b) (w 0x2ea6117821c974f 0x76c1f886b30de9 0x2a24245855f019a 0x18bc39489411372)) (q (w 0x2a245d1848a8d67 0xe645c783969747 0x1b743648afb171f 0xbdc35d86d11746) (w 0x2004359857b0d02 0x16f217bc34f0fee 0x1414578457b84ce 0x6c0668b2895f7)))) (q (q (q (w 0x123c245855f00a6 0xbd45c74b298732 0x192436886bb07e2 0x14c00d80cd000a) (w 0xe5c1cc848f0916 0x13a437289831282 0x14e282856c800b 0x3362f483f50ba1)) (q (w 0xe5c02a80190c9d 0xda424f46d18736 0x15b25d5c1531747 0x26825d6c58906ba) (w 0x126c24f83fd02a6 0x2ec6164800e975f 0xe6c1cb805506a9 0x2ed61c280be9767))) (q (q (w 0x2afe55f81091545 0x2d62000c0010619 0x99c1754b5987f6 0x2b7656e8788976f) (w 0x11025dcc6510df9 0x24c42764bbb862a 0xd0c2204bbd8c66 0x2efe36f831511d2)) (q (w 0x8725e0c1ff03d5 0x54c4fe4bc38462 0x8d417c859e978b 0x14140298575089e) (w 0x2f261448276978f 0x14b25e5c5dd0ba5 0x17f25e6c5330672 0xe045844bcf8526))))))) (q (q (q (q (q (q (w 0x11225e8c50500a6 0x2e942204bd38642 0x2f5634d8182974b 0x2f5e19e83431249) (w 0x10125d2c587174a 0x13f25ecc49f01be 0x342014bdb945a 0x116c27d4bdd86d6)) (q (w 0xcd45cb4bdf97b6 0x15045504be185f6 0x3dc5ba4be385f2 0x11244d58b9e97cb) (w 0x2f9e2a083150a62 0x2fa6339898716f1 0x2f2a5f5cbd71275 0x34407a4bcb8a02))) (q (q (w 0x244a07ac135026e 0x2f942464bed88c2 0x2d065a0818297cb 0xc125f7c2fb143d) (w 0x2d2a5f8c4c70986 0x2d2e2b68575071a 0xb1427789310c69 0xcc0f54931896e)) (q (w 0x20225f9c52d0a56 0x200c1d783b11672 0x2fde156876297eb 0x15b25fccae317e5) (w 0x152c1824bfb8b12 0x119c22e830497fb 0x1644032821c97ff 0x14aa2c8c56d0aea)))) (q (q (q (w 0x15145d04c018a8a 0x14ac19b87349743 0x11e423883049807 0x301e2118a1e980b) (w 0x236a604c53f0c2e 0x287a46dc41d070e 0x1202605c2fb0a96 0x2012240c34b0926)) (q (w 0x81c3c34c0d8c0e 0x2f665ec849a981f 0x3046321858d0609 0x61a609c2ad0c55) (w 0x1272088c0a90222 0x26841fe8c1582a2 0x2a6260bcbaf06be 0x1134183843916e6))) (q (q (w 0xbc10081ea96e7 0x18ac297c4490a5e 0x2a4260cc545062a 0xcfc50f4a9186ba) (w 0x14d42954c1b85f6 0x2f965f28182983b 0x19543178a230b49 0x288e373896d0dd2)) (q (w 0x190a60fc2930bf5 0x18aa610c58f05aa 0x17c43c34c238556 0x309e17d8b3c984b) (w 0x30a616982d50f0d 0x128c2558c210f11 0xec437384e89857 0x14fc5c98809130e))))) (q (q (q (q (w 0x12a4616caab089e 0x2012617c343089a 0xd743fd860d00a6 0xc1461787fd07f6) (w 0xd0c36f844f082a 0x10e436f4c2f9006 0x23a428283371806 0x29fc6178c319556)) (q (w 0x13ba617c395165a 0x1b9c1cc85ab0146 0xe141bf86c90caa 0xd2c58486dd130e) (w 0x2f1c2278b930762 0x141429f85451012 0x203c2548487072a 0xce422040a38a6a))) (q (q (w 0x2aaa36fc6df178f 0x28e53f8b2d0146 0x30ce402850517f1 0x29fc05187f30c1e) (w 0x28e4078c2f165a 0x2aaa36fc3fb0dbd 0x2b84617c3fb177e 0x2cb43ff80a30ffa)) (q (w 0x113c5868c2c8147 0xe54618844d0686 0x2f4455a4b0d8bc6 0x188c5558545089e) (w 0x1ffc1ca8487161a 0x25a455a4b0d8bc6 0x30c6401844f185b 0xd0c23388e9155d)))) (q (q (q (w 0x15145574c35866e 0x30c461a86230dbe 0x28c2f18b0d0ffa 0x2a7a051ca7f165a) (w 0x1fdc40280050a7e 0x15e456246df8f92 0x2aa436f4a9f8762 0xd3c59685c10856)) (q (w 0x29fc403844d0952 0x2b1429f8aae958b 0x29fc29a8a9f1012 0x2abe254844d100e) (w 0xec41d98ae91011 0x1f243fb8005075e 0x16fa002cb2d0b82 0x1212fc59704be))) (q (q (w 0x1134254842b1552 0x2abe5578807069e 0x2b82562c33d17c5 0x1ffc051880f155e) (w 0x19046148788955f 0x151c574c4a30956 0x1236fc8050dbe 0x10ac55486df1706)) (q (w 0x1134403834f0b82 0x2b845968a7f0bc6 0x1b7e05187ff155e 0x2abe4c189411709) (w 0xec42bc85a50e22 0x2aaa586c4a9069e 0x2c345c1c8090a7e 0x2e1629a880714fe)))))) (q (q (q (q (q (w 0x122a614ca3709dd 0x1ca43598941081a 0x288c317851f09d2 0xec42bc8b0d126a) (w 0x2c3621584a9069e 0x12a4403834f0009 0x15dc17b4005901e 0x170422a84530d66)) (q (w 0x2fdc254834f165a 0x2024315842b000a 0x2e1431185dd161a 0x2cb42e08807101e) (w 0x165708aa914fe 0xbde14582cf0f0d 0xc143888b230fcd 0x18fc2bb838d0b4a))) (q (q (w 0x20142a282f70c82 0x200c1d887f30c1e 0x14d45228627069e 0x29fc59685e30c46) (w 0x178c31188071706 0x1b7c53f8b2d000a 0x14f2002c0a30ffe 0x9da17ac51305ea)) (q (w 0x1754359c28301ba 0x3e40c146df8c4a 0x1bbc33c87ab1553 0x2c3657987f309da) (w 0x2c8e1c683830935 0x1cfc132825f0f0d 0x97e1d783b30b7e 0x11ac3b1844d1619)))) (q (q (q (w 0x29fc5ff8a510272 0x99659683fb1006 0x2b822dfc4c51569 0x143fe87ff04ca) (w 0x3dc1d88a9a84cb 0x149c29f844b1012 0x113430e85d10a0e 0x1e1e2358763032a)) (q (w 0x2dcc54d80f70895 0x2c3624e8139089a 0x202436f85e704bd 0x6543c38b0d0762) (w 0x2c8c3b181390f56 0xfec5ff846b093a 0x24e4382425f9006 0x2cb412f8ae08dbf))) (q (q (w 0x1ff405187ff14fe 0x97e13284a3000a 0x9961fd8b2317fd 0x20242e8857916ed) (w 0x2b245fa853f0a4e 0x201c1ca85350672 0x1e1e22084a3101e 0x12044fe815315b9)) (q (w 0x18bc55f87291306 0x188c51185dd09de 0xfec2228b590946 0x2afe40785790762) (w 0x2ce456ec3870609 0x188c2f28aab062a 0x11043c38abf1012 0x201c4018b5907f6))))) (q (q (q (q (w 0x1e1e53f8b2d15c2 0x2d641fd8bc712d1 0x178c3118ae11006 0x143fe825f0f0e) (w 0x1ffc53f8b2d0146 0x28e1d88b60800b 0x16fa12fc1d104ed 0x2f2132cbff04ca)) (q (w 0x162c60745bf80f2 0x18fa3c3c5b50b7a 0x1f8c2e84abf8b2a 0x44c2a28aaa8fc7) (w 0x2c3653f8b2d000a 0x1cfc5b9c1b309fd 0x14145d04b77876a 0x2e160898aab1707))) (q (q (w 0x2e8653f8005165a 0x2e843fd860d1865 0x2cb4002811308e6 0x26e45944ba194fe) (w 0x147c39489831282 0xd3c49a86eb0c5e 0x1fdc5d088070af2 0x177440785c10f92)) (q (w 0x44c2398b0d0c46 0x1ff453f8005165a 0x24d65c28ae08a3f 0x1284283893f0bb5) (w 0x234c2408abb062a 0x260c57083fb16b2 0x201c2bc862f0e52 0x188c2ee880f126a)))) (q (q (q (w 0x2cb40898473161a 0x1206002851f14fe 0x11cc24083af16ed 0x29fc59680050226) (w 0x179c3c38aa08903 0x28b42a586230c56 0x309c40184811012 0x2cb4089847305f2)) (q (w 0x1ff2240ca7f000a 0x1204251880f1692 0x2cb4002811308e6 0x2d64570451f94fe) (w 0x11cc24084a30a3e 0x29fc0028b2d0226 0xcfc5b784fe8903 0x44c23985e30c46))) (q (q (w 0x1428fca7f165a 0x11ac55140058902 0x171616285c48903 0x20c3d589110fe9) (w 0x24d659987aa8f0f 0xeb249fc9551819 0x16241824aa38f0e 0x2ca618d852a961b)) (q (w 0xc9e1d28337064d 0xc12599c41511e9 0x8d410e4b4986b2 0x2dde2f9862696df) (w 0x23e618e88f90891 0x28923faca550fe9 0xeb25c2c2fb0bde 0x105c5b34ba1812a))))))))) (q (q (q (q (q (q (q (q (w 0x25c04a89a096cf 0x2fd62c7863e978f 0xc125fbc3670439 0x2d5c1d54b6996d2) (w 0x2d5e18d895511f2 0x24d2606c1870f55 0x28dc2d449358272 0x127a618c4ef181f)) (q (w 0x3dc6064c3397e2 0x2d5c06d8448981b 0x30325abcaa70636 0x16345be4c0d8106) (w 0xc3c5cb4b7d860a 0x1841d44c3585f6 0x30e61b38575186f 0x61a599c41d1665))) (q (q (w 0xd645fd4c3b81ee 0x30e447c89a097f7 0xd8c49a849e987b 0x127c06f8498926b) (w 0x7aa24cc36311ea 0xc6c1d58c3f8056 0x177c3194c41840a 0x311617d84da9887)) (q (w 0x2aac5c1844f1725 0x30bc3fe86e51282 0xea25c9cae1165a 0x2d5c5554c2f8696) (w 0x120600287f90902 0x2e4c27483af09da 0x122a5c9cae10ffe 0xbd2577ca6715de)))) (q (q (q (w 0x89432886fd0e3e 0xa042d285a903f2 0x2bbc1ab87fc85eb 0x25545ab834b17fe) (w 0x200c28e82f5075e 0x20342e087c91002 0x195437289b91282 0x18bc2ee86350dd2)) (q (w 0x2aac2bc86e712da 0x143fc8ae1100e 0x11ac3b142f5901e 0x144a37ecaf316ae) (w 0x2b82289c6b50e3a 0x13b427483af0902 0x2cb43ff8b9305ea 0x14a17ac80d1012))) (q (q (w 0x334227830506b2 0x120628288031706 0x143fc8aab15c2 0x117460688fc8e3b) (w 0xc6c4018aa7150e 0x1b944a08ab08e3f 0x19e438f83ed1526 0x2c74182471f8dde)) (q (w 0x1d8c1e283cb08d6 0x2b1c57986fd0e7e 0x1ffc38f87c99006 0x143fc8aab0e3f) (w 0x2fa400cb2d101a 0xffc31f8bc7047e 0x174459f82f7068e 0x189c3118a45144a))))) (q (q (q (q (w 0x1bf439f846b0a0e 0x2bcc1d783bf0ec6 0x200427684e90316 0x202400287f91006) (w 0x203417a871d0bc6 0x282217ac7ff165a 0xbd457042f78702 0xd0c61e42f594c2)) (q (w 0x23a447b83ff067e 0xc6c4018505177e 0xebc3e484ee8dfb 0x1044289471d96ae) (w 0xce41d242818502 0x20061b383a88a27 0xfd4549c5e50ba1 0x18d4140862e9563))) (q (q (w 0x1fe438f871c8503 0xbd422687ff000a 0x1fec5558b2d101a 0xd6447242f595be) (w 0xbd653082f48e3b 0x255438fc3830b69 0x2aac472c3c30a7e 0x143fc880317fe)) (q (w 0xe92563c2f515c2 0xf0c4ed4adf86b2 0x2a9c2e58b2893b7 0x2a82577c53f0c2e) (w 0x2bce18283c90a96 0x2aaa59fca4d1221 0x2cb417a8ac715de 0x283217ac0050ff2)))) (q (q (q (w 0xbe45724ac78792 0x203417a8ae095cb 0x2f5c519830485eb 0x81c2de4aef8b0e) (w 0x25544e583aa9727 0x298417a49cb8636 0x29861a1847a85eb 0x2a9c5ab83f513b5)) (q (w 0x234c51d4bbf9006 0x1c7c5504bd7861e 0x298e2a18a628e3f 0x52c24786db0311) (w 0xffc083844a987b 0x2e9a5e3c3ab178e 0xe0450e4c478b0e 0x312e2a286229893))) (q (q (w 0x17443f1841516cd 0x18342f188050a0a 0x13c25b3c7fb1226 0xebc626c5a5146e) (w 0x2ca429985351882 0x14fc5944c418636 0x181c4068805189f 0x19e449a4c518bfe)) (q (w 0x13c418e86ef075a 0x12641b183af175e 0x1ff425b87890946 0x1fe43ff82f50952) (w 0x31044024935800a 0x201c28186070af2 0x1ffc00287f9126a 0x2d3a403c8091016)))))) (q (q (q (q (q (w 0xa45e985090b22 0x127c5d7831d075a 0x305c182459186c6 0x1124299833f005e) (w 0xc6c5948b5b16ae 0x16442818607100a 0x128c4018807089a 0x12a43fe84b70f12)) (q (w 0x1fe43ff82f5101e 0x202c5b8880b000a 0xc141f98b708b23 0x126447a83c30792) (w 0x12a43fe84a31006 0x1fe440587ff05ea 0x31443fd4499800a 0x2fca403c0050ff2))) (q (q (w 0x182440349358a7e 0x202c2c884990a06 0x271c54d4499901e 0xc7450b802901ee) (w 0x4e40a887ab1342 0xfec226899f093a 0x12dc3c484a316b2 0x1ff424c80050ff2)) (q (w 0x1ffc17a880f0952 0x100460a449995c2 0x1e1e3c383aa8b23 0xc6c22480db154d) (w 0x37c06b8a86900f 0x15b45fb856e9343 0x2e7a4e3c5871856 0x2d3e2958449040a)))) (q (q (q (w 0x2d6e295834311ed 0x2ebe2a382af0c55 0x2fde6158c2515d1 0x300260aca0703d5) (w 0xe241824c018622 0x2d9c24086fc982f 0x143fc8505138e 0x2cb43ff87fd05ea)) (q (w 0x290c22744818932 0x20342f18ab517ee 0x1ff42518b670c02 0x12645968481100a) (w 0x292a227c7ff05ea 0x30341d688fd0bd2 0xc6c4018a870882 0xc6c3c387fc8903))) (q (q (w 0x20342e58a428dfb 0x29643028b2903d6 0xc143f98007067e 0xfd4401837f06de) (w 0x1ff424086fd1546 0x2ad424244818636 0x2f1c17c82ff0706 0x1cfc4e58b5712aa)) (q (w 0x1b9427884df075e 0x1fe418d84810ce2 0xbd425187ff000a 0x202424c8b2d089e) (w 0x2e2c5ff8a7e8903 0x200c5708481177e 0xbd43ff80050ff2 0x12063fe8499165a))))) (q (q (q (q (w 0x10e41c483830749 0x17445218a45060a 0x3342f18ab515d2 0x183430087fb101a) (w 0x201428384a31006 0x2cb400287f90902 0x113c3ff82f50932 0x2914574444f8ffa)) (q (w 0x2cb424c8a7f0bc6 0x11343ff82f50ffa 0x99453f444f889e 0xbd4251880316b2) (w 0x2b842278499165a 0x113e51b85aa85eb 0xeaa240c3bf09be 0x1f2453f43138626))) (q (q (w 0x1ffc17a8aab15c2 0xbd659680050ff2 0x1fec3d580fb0fe9 0x286450a89128933) (w 0x309c0ac84ff1656 0x6a440180050ff2 0xffc22046fd85ea 0x56456c4787861e)) (q (w 0x143fc82f5184e 0x128c24c47c99006 0x285453987630ffa 0xcdc1d2834b097e) (w 0x1f242688b3d09fe 0x1fe417a8c2702b2 0x1eaa3fac803000a 0x29cc3b187f50326)))) (q (q (q (w 0x1fe4613815909fe 0x1bf439f8803000a 0x6ac17a87c909a2 0xc6c55646fd85ea) (w 0x143fc82f508c6 0x13f4270870f16e2 0xbd4613815909fe 0x1bf440180050ff2)) (q (w 0xbd42318b028e1f 0xfbe1f787fa8e7f 0x1ff425682f50e7e 0x1c3c37e8789101e) (w 0x13841c0893e8f93 0x5643e484f70dfa 0x143fc8803184e 0x251415c47c985ea))) (q (q (w 0x1c3c3e483ee8feb 0x1e2417a87fd095a 0x2dc21f7c80f0dfa 0x124c220470f8e7e) (w 0x309c0ac830f074a 0x2cf440180050ff2 0x13dc5b8849385ea 0x1fe44018c2702b2)) (q (w 0xfbc38782f5000a 0xe941a5849887df 0x11d419b818b0ec6 0x12b427b84fd08c2) (w 0x309c0ac87fd09c2 0x203c40180050ff2 0x44c17c86fd0f12 0x126617a83ef1016))))))) (q (q (q (q (q (q (w 0x202c089847317d9 0x12621f7c2f507de 0x5641f784f70926 0x143fc8803184e) (w 0x1102002cae105ea 0x124e1fd83ef861e 0x1224cc95716f9 0x2952002c2f50a3e)) (q (w 0x11cc4ab42f581f2 0x190228fc4ff09fa 0xe342da46fd8bd6 0x1f2c193470f860a) (w 0x28623b1c38d0e7f 0x107c2fd47898782 0x137a3fcc6250f93 0x1fa3fec3bf181e))) (q (q (w 0x50c24647ff870a 0x201628288f69007 0x202601780db0379 0x203640c83631045) (w 0x203e43f831b1179 0x112247bc5711045 0x1754413491388ca 0x260c58b8448927f)) (q (w 0x292e2828574938f 0x23f253fc2c50c69 0x285c18e8449082a 0x14e429d8b5c9547) (w 0x17742ef893e9557 0x5140a3864e8bbf 0x134426683048c9f 0x27ca556c4f7127f)))) (q (q (q (w 0xf5c4ca49f389aa 0x4400787ce932b 0x132c3214ae1903e 0x2c0e0158bc095d3) (w 0x2b8258bc4ab151d 0x140460e4ae18016 0x2cf60ca87ac965b 0x1d025abc57b0e81)) (q (w 0x10542e84b5984ce 0x23b44884b5d883e 0x2d9e0a586f291db 0x2d725b8c1910f15) (w 0xa143204b7d8a0a 0x2e2e0cb87ac850b 0x126a502c41d1409 0x122a5dfc49f01be))) (q (q (w 0x2f1e2768bc19286 0x120a5f6c9850731 0x2b8223fc47f05f6 0xf3c27e4483903e) (w 0x30c1048a6895c3 0xb242414bf7817e 0x34c0be4c0d859a 0xd1c54240d382f2)) (q (w 0x190a607c0c7041e 0x1f3a11bc2370476 0x2d3260ec097012a 0xc125a6c0530a0a) (w 0x2df46018c258686 0x186c3174c278a0a 0x35c54587ce8c37 0xa8c15484829857))))) (q (q (q (q (w 0x314609e81849883 0x2564629c3110609 0x31561c6857092b3 0x1e0a62bc1d50439) (w 0x2641d4419d833a 0x26f435389f498b3 0x25c1d546a7858a 0x25a424e4c5b863a)) (q (w 0xc1420e849c98bb 0x31860ee824898bf 0x1122603cc070c45 0x922631c4411012) (w 0xd9424f46958d2a 0x27fc10c890898cb 0x319e1bf83e29213 0x2b72634c0d90381))) (q (q (w 0x2b76250849f082e 0x31ae2ed8bc90ba1 0x249e1d589270891 0xc92636c57d0c61) (w 0x31be2258445066e 0x176a638c3fb0bb5 0x31ce1fd85d10512 0xfec63982770bb5)) (q (w 0x317e5288c5e98eb 0x14ac299820503d5 0x285c20a844898ef 0x2dbc2b6431d863a) (w 0x291c62f4c798aea 0xc6c2994c5f888a 0xea419a8adc98f7 0xc541824c7d875a)))) (q (q (q (w 0x320618d8c7698ff 0x7860f381e11399 0x190431f838d09b5 0x273612b874283cf) (w 0x22924d6c9ad1161 0x320e28a85171652 0xc6c5008927150d 0x32161a58564924f)) (q (w 0x1122643c31b0a61 0x189a644c3430672 0x18ec60f42e785ce 0xac01685328c77) (w 0x323618a84489917 0x1012617c3af185d 0x79444b4405882e 0x324629f852c991f))) (q (q (w 0x9b613682c10569 0x13fc649c4cd02b1 0x2c364d78b0c992b 0x189264bc54b0b69) (w 0x9dc49181d9184a 0x17440708721184b 0x18fa64cc5e30ba6 0x326264dc58d1586)) (q (w 0x38464d872116ba 0x32662f185d30ba2 0x174c2e880e11849 0xe0c2ba4c2596ba) (w 0xed44c84c9b8ade 0x31dc21c8322993b 0x155410e80071872 0x74417c83890b12)))))) (q (q (q (q (q (w 0x38464d827703aa 0x15b41b0821c993f 0x248c0ea8625193e 0x3846128c9b04ee) (w 0x1cea612c5d30ba2 0x1d1264fc08b0126 0x328664f87b3010e 0x3132651c3b50b55)) (q (w 0x323c40d4c4d8762 0xec45f684f0991f 0x329603d80c697db 0x21ba653c4b709d9) (w 0x1c82654c8190c22 0x174c2e880e1184a 0x30961d883988e43 0x32ae19e833f0c51))) (q (q (w 0x22bc007800b0d81 0x3c00587d0995b 0x1c9c1cc47d1906e 0x271e4e386e4995f) (w 0x1aaa3e8c0110fa1 0x443dd800b001e 0x1fac34b4cb18f76 0xe244e44cb38ba6)) (q (w 0x14ca4e4c5b70b7a 0x14142964cb58a0a 0x32e620b8402996f 0x219a65dc03d025d) (w 0x1e9a65ec3b3077e 0x16f265fc4a90956 0xd3c1cb4cc1945a 0x330e1a78398872f)))) (q (q (q (w 0x134427e838b02f9 0x331e1ff8c6e998b 0x332615282ab0015 0x32fc3ca84b71125) (w 0x13ec51784e0997f 0x33362f1863e9997 0x166a667c5e502b1 0x14d42964cd1871a)) (q (w 0x289e2ee8a2699a7 0x335617c82fb09c1 0x334a4d8ccbf1361 0x15e43df4cbf8a02) (w 0x18fc668864099a7 0x111455d810a99a3 0xf541ed830499af 0x336e11a8cb099b3))) (q (q (w 0xe1c4ab896909b5 0xda66ec4231722 0xfa201bc331002e 0x1aaa1f3c3e705f2) (w 0x13ba1f4c095012e 0x1f9c27b4cdf8762 0xa0c2e94ce196ba 0x1040974283851e)) (q (w 0x2fe2672c1ad19c7 0x28b45f14ce78a8a 0x2dec47f4ce985f6 0x33743214b7b8b0e) (w 0x14fc2db4cdd8c7e 0x33b6293844099d7 0x308a677c06702a9 0x28b427b4cf18a9a))))) (q (q (q (q (w 0x33d630587ac99e7 0x189267bc2a50c4d 0xd3c3db4cf98556 0x33f61a7848e99f7) (w 0x1ef267fc3dd0609 0x241924d018a7e 0x1902681c407172e 0x141439042d385a6)) (q (w 0x341e1a185589a0b 0x1582106c621041a 0x12a43db4d098432 0xd0c19b88e89a17) (w 0x9dc0068c789a1b 0x14142e885db0bce 0x344618d89649a1f 0x2fca689cae31961))) (q (q (w 0x87268ac1cf0ab2 0x242014d1780d2 0xffc3554d198646 0xd7468c4d1b8642) (w 0xda43554d1d860a 0x9da5eecbdd0802 0x9340604d1f801a 0x348612582451942)) (q (w 0xe6c1da85bd0f81 0x327e060873b193e 0x344a691c1ff17e5 0x2f740298575046a) (w 0x141417c83370632 0x25dc2f385e51a22 0x14c2a38cda8633 0xc1468e87351936)))) (q (q (q (w 0x14143dd8d1b0632 0x25dc2f385e51a22 0x336e68789768633 0x23643c18b630d99) (w 0x37406a87b902f6 0xc1c19186ab159e 0x9da06ac26b0f66 0x8c43d780d50012)) (q (w 0x1edc3e587c1043a 0xdfc1c08383070a 0x326c66d834b06ba 0x179468887bb060a) (w 0x14142ed89770bce 0x14140e78bf281ab 0x35419b85451a26 0x25dc28285e70632))) (q (q (w 0x38413b40d58f8e 0x25dc06a8d048633 0x2d8e2828c9881ab 0x35400685e704ed) (w 0x1414390897716c6 0x24f46904cdb92ee 0x1eac0ff8203193e 0x8d402d8cb1136a)) (q (w 0x327e0ee87b30426 0x326c182831517b9 0x1c68887bb0aea 0x176c4bb8b6301aa) (w 0x2f762828cdb0fd6 0x277c6888307193d 0x151c296806900a6 0x3545ee821b1962)))))))) (q (q (q (q (q (q (q (w 0x336c2e985e716c6 0x2b8a64fc50512ee 0x327c2c48305135e 0x32c42a3852d03fe) (w 0x2f74034821b00a6 0x336c2e987eb0bce 0x1eec4bb8b6301aa 0x150418240d58a0a)) (q (w 0x1c63b421b8b12 0x2dbc5eec0d50a0a 0x315e5ee8c5696df 0x100c64fc00918ed) (w 0x336e28280d50832 0x336a682c9670dc1 0x1874182835d18c6 0x174c3f585fd0a8a))) (q (q (w 0x14c5ee87bb0632 0x14cc62b862d16de 0x2dbe06a88e90a0a 0x25da5eecc9f04ed) (w 0x176c5b787c70bc6 0x141462b8bdd0ba6 0x2d8c4bb4b6f81aa 0x141406a8bdc98af)) (q (w 0x156417d85fd0ba6 0x3544748533040a 0x315c64d859f03aa 0x2f762828b6f0ade) (w 0x151418285e50e41 0x2dbc64d80d511d2 0x2dbe5ee87bb0a0a 0x23a45b7853f12ed)))) (q (q (q (w 0x151418240d581aa 0x2f76033815a96df 0x156262bc3630751 0xbfc1f24c9f867e) (w 0xd3c4624cdb85f6 0x110419c8ac89a1f 0x344e1a080469a23 0x346e16682c91961)) (q (w 0x24ea555caab0b51 0x32c268ec2f914e6 0x3402690c26304ba 0x34063d689770c1e) (w 0x34961e683df1941 0x11142e880d91791 0x2f263f58b5d07ea 0x349e15582a51961))) (q (q (w 0x34a63de80d50f85 0x2724312841f1619 0x15344e44b0d8c56 0x2aa60c68aa89a57) (w 0x34b622083390c55 0x11a697c96b09d9 0x23ac09b4d318676 0x2452699c07b016a)) (q (w 0x4dc69ac817180a 0x1ec40f80b51a66 0x2fc01489629a67 0x258e23d8345025a) (w 0xe0461589d10751 0x207c46d88eb18b6 0x258c6628a729a6f 0x207c46d841d1a6e))))) (q (q (q (q (w 0xbac699817302fa 0x8c05c8c2a9a6f 0x274269cc131026e 0xe040ad83a901ae) (w 0x34dc5458c05098e 0x5f440f8d3911b6 0x27461758d3302e6 0x208c4108bd1104d)) (q (w 0x20641a7860d0c12 0x2fc41c6809314ca 0x27440be88150946 0x1ec412848301da) (w 0x207c133825b04c2 0x1fcc16d82df05c6 0x23b440c4d378f5a 0x207c2518bf109d6))) (q (q (w 0x29c331867489d7 0x5f409c806d030a 0x23b60cb84eb02ee 0x34e61c283910e7d) (w 0x34e40be82f70ec5 0xefc1d98825102a 0x11ac23c844d11da 0x11dc40d881f180a)) (q (w 0x209439f88148ec7 0xe3427583bf0766 0x11e4226881105ee 0x65c40f8c0508d6) (w 0x13ae3d684771036 0x1cfe131825d0905 0x29c09c806d02f1 0x1bbc33c8667030a)))) (q (q (q (w 0x1cfc41283bf09be 0x65c3b180ed09d6 0x93469b8a490e82 0x20443d682db05c6) (w 0x207c6028479089a 0x11dc40d846b102e 0x10d433c8a8089d7 0x12ac2768a8f0dde)) (q (w 0xea23b1c1910276 0x292405f8815070a 0x23b63f980830126 0x20ac69cc58d0c85) (w 0x86425184b71046 0x1a44372824709da 0x11340c286750ce2 0x205269dc1910276))) (q (q (w 0x34ec04180930e46 0x1e2c22687631032 0x301440b881b09d6 0x93440f846b08ee) (w 0x20443d687f305b6 0x98453483aa89d7 0x24c52488ed102a 0x1eb43f982e30106)) (q (w 0x13f417b8c548e47 0x8644118d3b1036 0x19d434882470426 0x207c09d818d030a) (w 0x1fcc16d82e3049a 0xbe43b288110f5a 0x13f23b1c4eb0e46 0x2cfc40c48ed89a2)))))) (q (q (q (q (q (w 0x2cfe40f84a317e2 0x315641283b11029 0x54c0e18589157a 0xd7424f8bbf0ae2) (w 0x12a440c4d3d9936 0x20ac27884ed1a7a 0x84c10c88231a72 0x19c434886e5048e)) (q (w 0x5e269cc44d0cea 0x4e440c849f070a 0x2cfc69c81851222 0x1e2c476881b032a) (w 0x93417c87230ec6 0x1eb43f982db05c6 0x13ac3b2844d1022 0x2cfe4c088268ec7))) (q (q (w 0x99c304859f0aaa 0x82c02c823900fe 0x1084312817702fa 0xb8c182841f13e6) (w 0x2ffc40b82db05be 0x8644118213103e 0x20824f9c8110fe6 0xcdc2988d398c1a)) (q (w 0x1a4412389f30686 0x61c4d3867503ba 0x205c07d87f3049a 0x286440d819517fe) (w 0x13ac3b2881f0ec6 0x26ec0e049f38f5a 0x5dc14b855501ba 0xc1420f84210c4a)))) (q (q (q (w 0x120c19b8bf700ba 0x96c13083ab0752 0x24c524881504ce 0xb8c40f89f30106) (w 0x1eb43f982db05be 0x20524f9c76309d6 0x207c041809311fa 0x61a69ec7ad0fe6)) (q (w 0xc1419b8d3d149a 0x1eb440f84a3083a 0x34e440b4d3d889a 0x1904653882a9a7f) (w 0x286a6a0c44d0c3a 0x35043128531083e 0x1fcc4d381dd1a7e 0x2a0433886e51a7a))) (q (q (w 0x286440d81951022 0x207c5ff881701f6 0x1740404a1b8f5a 0x96c1d583a917ee) (w 0x20c0498a49102a 0x34f44f9878b1436 0x205c40d80fb032a 0x207c3b18bff1432)) (q (w 0xb6c16f82e3049a 0x13ac3b287ad0fe6 0x13ae10985708103 0x27fc12387639046) (w 0x20ac33a86550d22 0x2094321819314de 0xdfc1c4874101f6 0x295c3b28ca107a6))))) (q (q (q (q (w 0x1fcc23b87891432 0x207c46d83af0f5a 0x1d040cb8a7c93e7 0x1e2c0bc8d370272) (w 0xbfc1c5847d1a76 0x1fcc16d82e3049a 0xebc22688110f5a 0x205c19e881f11b6)) (q (w 0x1c544124a1b9036 0x61c29a85b30cea 0x107c07d81950c4a 0x286c60283050eca) (w 0xcf440f83af05be 0x20440b89f31036 0x1c5612682db0f5a 0x5f454d813b0f15))) (q (q (w 0x1d9421080fb032a 0x2dc1e28c05060a 0x1c540498a49102a 0x93440b89f31036) (w 0x20443f982db05c6 0x207c46d83af089a 0x1c563d68081067a 0x24c52483c51029)) (q (w 0x2ae43c549f38fe6 0x19e44f98d3b030a 0x206c0ca84f10dde 0x2ffc23187650716) (w 0xebc46d871508d6 0x93440f844d0102 0x1eb43f982db05c6 0x86447b40819022)))) (q (q (q (w 0x1c6c4b382470426 0xebc1bf83890b56 0xfaa38ac7f313e6 0x17cc27d848304b6) (w 0x209438a83050846 0x93440f833f0b66 0x189c40887ad05c6 0x204315820b0a6a)) (q (w 0x241438d43eb85be 0xefc3c585ab0276 0x29243a0817d032e 0x109c241825b0472) (w 0x1c5612684230be6 0x4ec482c1790f15 0x19e40c28a1b8272 0xefc11c85ab0e36))) (q (q (w 0x29243a08269032e 0x209a55cc825049a 0x120c2f38d378c0e 0x30a42d54d3b9042) (w 0x65c614c3bf0946 0x350612d87411572 0x1c5418285451a76 0xb6c126881f104a)) (q (w 0x14d431388110f5a 0x206c16f862b0416 0xb8c04083eb09fe 0x152c2f983048e2b) (w 0x189c40f87150e7e 0x17ce16f80810c56 0x14fc2f38d371041 0x2fc40bb47158e7e))))))) (q (q (q (q (q (q (w 0x4e409d88190f16 0x34de40f81851222 0x274407b8a810f15 0x24c39188150262) (w 0xbe43f982db1a6e 0x75413482950be6 0xb8c1f587150416 0xb7c04086270c56)) (q (w 0x2b7a69dc7ad1022 0x205c40a88230636 0x169c30483b10af2 0x350e33a86550b56) (w 0x205409c80930311 0x4c44e8817301ee 0x6543c5876500f6 0x209c6a18d3b0322))) (q (q (w 0xa542f382691056 0xb6c12681d50be2 0x17cc17c85550a6a 0x206c38a88250416) (w 0x18ac17183eb09fe 0x1eb416f80810c4e 0x350424145f38fe6 0x206c38a88250be6)) (q (w 0x14d410583eb09fe 0x93404086270c56 0x1eb416d82df05c6 0x30a455c40819022) (w 0x934241825b0e82 0x1ae21f5c73f104a 0x193c1bd8331081e 0x2a426f84ef003a)))) (q (q (q (w 0x9245378185014e 0x259c33c86671272 0xefc2d5871b0e32 0xfac1308a490e82) (w 0x93440e87cd1026 0xcc63f9873f104a 0x4e409d84a31209 0x29c0c284ef00da)) (q (w 0x1b633286571272 0x26041f5c5ff104d 0x84c10c85771046 0x1a4c38c82470b52) (w 0x29243a083bf00da 0x98424145f38fe6 0x14dc410471584b6 0x209412683310be6))) (q (q (w 0x24a2198c7150e7e 0x4ec40c878b097e 0x207c0c289110272 0x22f42bb8b3e8be7) (w 0x1e2c16286351886 0x20a425e84bf1056 0x292c45e49058946 0x17fc24788270696)) (q (w 0x128c48288190296 0x102c34049059052 0x7a42b8868711f6 0x14dc1be80170aee) (w 0x2a42d485390a76 0x13f41d785ab014e 0x864411890509f6 0x1a4412382490426))))) (q (q (q (q (w 0x261c4b686550cc6 0x206c2f986730cea 0x2074409881f0662 0x204416d82e3049a) (w 0x20a439f88250fe6 0x1d043d68a490102 0xe242b840178e2a 0x29cc1bec37f0663)) (q (w 0x22f229cc4fb09fa 0x29cc18284ff14b2 0x208c29c84d1099a 0x924109821903ba) (w 0x14e640f8693048e 0x6241a080f70269 0x29cc182814b09fe 0x12fc26884cd1032))) (q (q (w 0x25cc27d453b903e 0x14e432b853b120b 0x63c40d87650f16 0x93400b81970326) (w 0x1fcc40882df05c6 0x1d043d68a490102 0x116c0ac40178e2a 0x285427f453989fa)) (q (w 0x1184407899a8a77 0x13fc20e8081103e 0x1a9c412499b85c6 0x2044cd887e9573) (w 0x12ec50a887e9337 0xfb42ef4b3f903e 0x1cb4246863304d6 0x19cc350898712da)))) (q (q (q (w 0x1e2c162818d0be6 0x28544ab88ed1056 0x207c48a881708c2 0x20640a584a31052) (w 0x1d922efc4ff167e 0x205404985df12e6 0x20443f984ff1336 0x177e17187ad0102)) (q (w 0x2e4476c023008d 0x109448ac1370262 0x266e1c38cd509c2 0x2cfe5168cd904d1) (w 0x2bfc5f28a53102d 0x1d94352818d0cae 0x20644cd813b056e 0x12e43c5826b058a))) (q (q (w 0x132c26682971056 0x236c59f8423084a 0xb6c16f881f0bbe 0x5c0ea81d11022) (w 0x177e25182e30f5a 0x99c4128aab0b55 0x19e432a8d371492 0x65427986ef0dd2)) (q (w 0x93440e87cd1026 0x266c48a87649337 0x128c17d840b084a 0x245640f88db075e) (w 0x205a4cdc0ed026d 0x294e07b80fb1236 0xf2c555c0931029 0x19e45298a6f030e)))))) (q (q (q (q (w 0x1d940ca84f30dde 0xc1427183411336 0xb6c16f882b122a 0x74441488110fe6) (w 0xb8c3d6801704f6 0x2042ef881b0946 0xe1c40f88db075e 0x2064264878a89e7)) (q (w 0x1d9248ac14b0276 0xd0407b8a53026a 0x1d944cd878a94a7 0x294c5ea81950322) (w 0x30c2537c3af0682 0x16c43c588250322 0x29bc66e8b910aee 0xebc46d84f3122a))) (q (q (w 0xb6c16f824d103e 0xb8c3d680171022 0x13ce2ef881b0946 0xd2c2d8c3a91029) (w 0x61424780830126 0x1bbc37286791282 0x205462483a8922b 0x3dc0418093088a)) (q (w 0x29be40f8183030a 0x1fcc04180930b61 0x2d6441245b18f5a 0x2d662778cdf0766) (w 0x11045ac880f1029 0x19cc4c3848d07da 0x2454276896b14de 0x206c25187ad0fe6)))) (q (q (w 0x245627980810bbe 0x38c13585dd052d 0x25b40b082b70c66 0x19ae162866b0d42) (w 0x19cc3738a6f1a5d 0x25a43c5882b0cd6 0x207c48a881917e2 0x20443f982db05be)) (q (w 0x206c25187ad002e 0x245627980810bbe 0xbdc27685b11595 0x1eb440f8915089a) (w 0x13cc2ef881b0946 0x122b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12027736550504451858443),(2,46),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,12081045558),(27,9740281713278329225225),(41,1094504467595583690),(54,4783765764011270717102047631259836422908157966),(64,16711557174),(81,111225787599529900205940815),(102,1139544311555875029),(105,8117414157133615882380),(106,133606435250206),(122,534854176828936409132123234440),(136,47525417885100442990887960881211252750),(137,133605763907630),(171,14631010459),(172,1026944424327389391),(206,702614870398582801),(222,91819019944070),(223,94018043199622),(224,98416089710726),(225,124804368777350),(227,14905419600110310195234),(228,92918531571846),(229,95117554827398),(230,99515601338502),(237,194621209362531),(240,17115838850114959986196219847254360074),(243,76473561110659443088392348),(244,10847144912192706764806),(245,11275657350),(246,15436415143),(247,15436406918),(262,131957033476281),(269,72846525446946367144231124),(270,11544125578),(271,15704883371),(277,18112759891526742782501742838389424141),(278,124523344187269095199424524),(283,139102986313901),(303,12013871250),(306,76473745663674071132086487),(310,11585118260682304167978),(312,11585073225236054728730),(313,282280554095039643588122443794),(315,12081062034),(316,16241811602),(320,517249969341432039186687935647780430217282),(321,133605830893749),(322,1139544860908757171),(328,121508719665298),(345,109411771653769707727052827),(361,1139544860908757149),(371,1121530462130905249),(378,227808473021290068920909422617),(379,1026942225639629000),(390,12027736550504451858438),(393,936862535436583047),(396,14161445043),(398,968391031765778567),(399,9187573055923462873301),(403,8486479672687237652682),(408,1058460825156141226),(425,12175256455500821782538),(426,12175328519691929477130),(438,8634067138824709456076),(446,129206643695786),(459,12322906976431257542726),(499,1080987069898670224),(500,932325396946477086),(501,16241336374),(503,972895731106570441),(504,12470512451469814947858),(514,1089992620221554834),(545,68916704763853643288092819),(551,1589832797848731696),(575,1117015867454570648),(576,34155991763778151360233489),(577,98967590600758),(585,8966104026902922125513),(588,626472622208501129055070486728),(622,1135030266232520860),(623,12987016787981636993041),(629,129758144315435),(633,121510062071862),(641,16242262243),(643,15705358563),(644,16242229475),(645,136355885326525),(649,1049453076279804105),(655,9335174022963675136160),(663,70126220951342823417364665),(668,68917073743778261719703712),(669,8412728725739174199456),(670,13282196222757367775272),(680,1117024664621465800),(681,1117024664621465768),(682,1080992019110232232),(683,1117020816129196200),(684,1117024664621220008),(701,132506722107537),(705,2271899778577775247328590166507564),(706,2515288693821595292415957181939756),(712,1094495670428213395),(717,1080994218401956012),(718,76171219020335037466517712),(719,1135039063399170220),(728,114362765721615),(735,53199119357155448965939336),(738,940939013525403965817992208413),(751,123709890633782),(752,1121520012542247048),(761,708169710451814685787409342478),(763,1135043461982863572),(764,1117027414004367540),(765,1135041812513849524),(766,1135043461982617780),(777,14352107383980324208694),(779,1121530463808970968),(781,114852565094403134571905113),(797,1103514964445528253),(802,14351864145614343323654),(803,8486466158039661658246),(804,14499438098204019736582),(805,14315123789751604543522),(806,14942159955973048975366),(807,123615100291544634567647238),(808,15089887040847405711394),(809,3449143),(810,3481969),(811,3514655),(812,3547451),(813,309519165923766794971811274812),(816,3219725),(817,3481873),(818,3514641),(819,3547409),(821,69289822828910869351608530264234631194),(822,3514653),(823,3547421),(824,3383583),(827,1121530462063755417),(828,3547423),(829,14499591230488700059682),(830,14647165183078376472610),(831,14794739135668052885538),(832,14499591248083033849922),(833,3187043),(834,990912324880752787),(836,3219811),(837,3383599),(840,3481903),(842,34155991687194967395319822),(843,1135043461982617785),(844,2580791),(845,1292586425543950368),(846,3547447),(847,3383611),(848,3416379),(851,309519165923766777377276010522),(853,80273610948638),(854,14647165200672710262850),(855,2028448957264014187361744988487686),(856,3318091),(857,12416606363),(858,14942313105852063088706),(859,1035908187906162790),(860,15052993570294320398402),(862,3187019),(864,1089951383434608754),(866,3023183),(868,3481935),(869,3514703),(871,2312442308819152052944432278290450),(872,8296332496021207130562548075782162),(873,1080944184179867760),(874,12507189738243388162054),(876,1855536378965327952),(877,2842911),(879,2974049),(881,702641815480746012),(885,37783212016548400826384464),(886,1116972981198831736),(888,1053922586415644778),(889,3579064710499651502097),(894,1139544311153000629),(895,3023211),(896,3416427),(897,2974043),(903,72846340947973834312122568),(905,3121521),(906,98967925956662),(907,1013428677374484683),(910,1058459725644046478),(911,9298244509318241714379),(912,1121530463943221474),(913,7674768869903764471823),(914,132506990543009),(915,2842959),(917,70126220951341723301773511),(918,11585118278274758623261),(922,8560329705974331457736),(926,139104597278881),(927,132503232192566),(944,684627416971264024),(945,1062960569847824427),(963,8966090515553747280019),(964,9187505493132019638479),(980,8412526043962317013138),(996,1135041812513890484),(997,1121528814205984976),(999,80273610948662),(1000,1026919682631073850),(1002,927821796849270862),(1004,963869287847886934),(1006,981864992377716826),(1007,1008886590141939808),(1008,7822338331537795268742),(1009,9003105606939157643476),(1010,1085489020191482032),(1011,133605831188693),(1013,133605831123122),(1015,24181431311140196295327758),(1016,1135006073687965820),(1018,1562782060006162458),(1020,76171514204269013099806900),(1022,34156139337730741036646417),(1023,914325292021031050),(1024,1058460275534053515),(1025,12765561280206010277917),(1026,614091710584585833374241325254),(1027,1040450275608486035),(1028,116009685147786),(1030,932356730410188854),(1031,16644694215),(1087,2031830),(1118,2031846),(1129,1094495120471548102),(1130,1008885488952279089),(1131,13429788191944845393964),(1132,12322934001327489499206),(1133,125359158403281),(1134,113813011112078),(1135,118761685925959),(1136,11142049619144025038865),(1137,94017909022854),(1138,9187564043225576104141),(1139,1008859099196284955),(1140,1094503917638443206),(1141,1026940026482163865),(1142,900812294585450633),(1143,1589788262728384526),(1144,8855473062466563088465),(1145,1080943081916342302),(1146,1058466873409683663),(1147,1062960574143217718),(1148,972895730972352647),(1149,1026940026280878283),(1150,8412692695292820635790),(1151,1139544862318485724),(1152,1026937277300465809),(1153,8412670174545636294795),(1154,123709823385753),(1155,9039999100585275711690),(1156,309519165923712734181814820878),(1157,2482463),(1158,12987016787981636935697),(1159,8412683683694915035271),(1160,10551947470165694996494),(1161,1013428126947156118),(1162,8154361697815499112474),(1163,11142315338119512449038),(1164,109962371203209),(1165,118211527385238),(1166,596757225119548087985425981574),(1167,1364608281359892494),(1168,10551974489564368805902),(1169,12416606354),(1170,1139543212648366288),(1171,8523422700980246069390),(1172,8412728728488691105946),(1173,1121523864993988761),(1174,1139547611231568050),(1175,8855450584058294812829),(1176,37782916796570231252451357),(1177,1085491219751624864),(1178,1121528813870399656),(1179,103914385932318),(1180,3514721),(1181,1085491219751575712),(1182,2744623),(1183,1026944424931295389),(1184,3383643),(1185,2892123),(1186,2842939),(1187,2580767),(1188,707150362641645626),(1189,3121499),(1190,1134987379708313724),(1191,2028448957264014187371642338213922),(1192,8412728729038447321295),(1193,9335079445721628926112),(1194,1040449725382910154),(1195,1139536065151606984),(1196,626467483757186866425871523994),(1197,1414228693312036890),(1198,16980418780),(1199,16616688732438838669006218255830958086),(1200,16644685902),(1201,22655773357491886298596674340346466100562147549324),(1202,1753118),(1203,3547439),(1204,1139536064883155144),(1205,1117015867252219958),(1206,3416445),(1207,14315123807345938333762),(1208,16980418748),(1209,15101272217),(1210,16643448862),(1211,2031646),(1212,1139547611231617208),(1213,16309330098),(1214,16644833376),(1215,1139547611231699122),(1216,1094504467595583658),(1217,3383631),(1218,2892111),(1219,3416411),(1220,1040449725382910094),(1221,968388282987126926),(1222,1139547611231748312),(1223,2744607),(1224,24181431293125797785845777),(1225,9187528005075795230806),(1226,1139543210634641553),(1227,9335151511563212128460),(1228,936862535235272838),(1229,65288783476248604570755208),(1230,23879015370781403396653070),(1231,990912328639307915),(1232,1040449725315375251),(1233,66196252509633430609363084),(1234,16309330130),(1235,14508844000472858901004302),(1236,596757225119620152176533700742),(1237,132505111175335),(1238,15369437304),(1239,132505715417264),(1240,1135030266030686301),(1241,129206173802669),(1242,1135039063399211180),(1243,1080987070167130256),(1244,3383659),(1245,1040445877024571527),(1246,94905289007684416478355482),(1247,6494024117452704669832),(1248,34156139382775536758947882),(1249,8080646800016091431062),(1250,1035947767102824487),(1251,106695673542787255820214286),(1252,9298244509318241452204),(1253,70730683825120790760251596),(1254,648580472641036335),(1255,11142315338119445266446),(1256,4198924309027158448266236249907254),(1257,977373487780929670),(1258,936862532081139847),(1259,9298167940976341516444),(1260,136347495784491),(1261,1085492868750647503),(1262,1058466322848465038),(1263,129207784038539),(1264,1661854653933207566),(1265,1139543212648317098),(1266,3481963),(1267,32644945066126123295129626),(1268,13355929156954310008879),(1269,139102986403949),(1270,1085497268072218825),(1271,1085491220020134095),(1272,1058466323049865370),(1273,941365025686413327),(1274,14020088508102268911676),(1275,68917073721256414755258518),(1276,1013428127551529110),(1277,68917073721254765286482070),(1278,1094495120404332698),(1279,13577366650333239574576),(1280,1040449725315760270),(1281,8412683688093565944007),(1282,8412728729038447386824),(1283,118211594215559),(1284,1026942225639637192),(1285,8412710711340798976150),(1286,968388282987135177),(1287,8412701702492075417800),(1288,74962293209726508034818248),(1289,1103507267595632840),(1290,1026944424662982860),(1291,968389382498336903),(1292,1121521666642092236),(1293,544750442702677848500931387419),(1294,1026942225236984008),(1295,76171514204269013838266580),(1296,1026944424931451080),(1297,874060931337305936670510252112),(1298,75264635363109006095352008),(1299,133602609111123),(1300,6383294111765882896523),(1301,8302007728900605739158),(1302,1085492869623087313),(1303,123709555318944),(1304,123709823721632),(1305,139104060383445),(1306,977398780709625990),(1307,3023201),(1308,1094495120471548054),(1309,8634058125577939419334),(1310,10551893412126692425745),(1311,1058466322915647686),(1312,1139544861244612796),(1313,1121530462063894697),(1314,136905573990569),(1315,118211594494102),(1316,79168461332495),(1317,1094503917571096746),(1318,1292586425544015904),(1319,29319845722898681519357974),(1320,120410617782426),(1321,534853270761779011058030338071),(1322,27808651491856696322809878),(1323,123709823754385),(1324,127007620407462),(1325,1292566082363932698),(1326,1121520016703504534),(1327,1139544860908822701),(1328,9150634522432981614804),(1329,132506990731433),(1330,34155733486843123370377230),(1331,13356005721448725102666),(1332,109412682498185),(1333,1121528813870252208),(1334,10551947470165694996502),(1336,12986944727638752886807),(1337,1026944424662892697),(1338,104576031414278396255133725),(1339,32342381650910976496230442),(1340,72846340947971635288604845),(1341,1292586425275514912),(1342,29319698112917294823981070),(1343,14020088505352482938909),(1344,10551803340134145040406),(1345,5756068777307792465944),(1346,515043509127709532471063355532),(1347,1040449725517127830),(1348,12765709902292852490266),(1349,114363102093451),(1350,1562802403186245664),(1351,29319845736440270149648410),(1352,1139539913509396685),(1353,1121529913046376658),(1354,134156727762995),(1355,1589814654229102662),(1356,29319698112943136233275424),(1357,29319698112917294823981078),(1358,13577312604388730871887),(1359,309519165923820841466545766479),(1360,9298244509318241714380),(1361,8412683685340961161351),(1362,55616491349509745386070151),(1363,1040450275608510671),(1364,10551785325185745502233),(1365,927771213206642703),(1366,8412728726288929980573),(1367,8377170021389043374715695199281226),(1368,1121529913046393045),(1369,1013428677374058641),(1370,1139547611231781084),(1371,1589788262728417302),(1372,4868087822228382388159026053750810),(1373,118761685926023),(1374,114363102478471),(1375,1139544862318100653),(1376,10470252679),(1377,12685041810),(1378,9298244509318174679241),(1379,1085485721589465289),(1380,8486475169637500305608),(1382,616567892894588977933727752392),(1383,1121520017039089872),(1384,129758143275051),(1385,130307229155533),(1386,11584965138294637936671),(1387,1418702609883824188),(1388,123709823778973),(1389,1139544861244621016),(1390,8412701700842472407194),(1391,1058460275534569670),(1392,1013430876330262673),(1393,1121523315976634537),(1394,8671005660219488985293),(1395,1058469622188753101),(1396,1139540463198052540),(1397,12765561280205473407007),(1398,1058466873409683661),(1399,9335137998015148269772),(1400,76171477315282266889027794),(1401,623997044324487280414646984908),(1402,75264118786712700272099528),(1403,29319845686895725909377038),(1404,240188175867049786649616834577),(1405,623996742166823858302160109778),(1406,1121530461929537689),(1407,3514715),(1408,72543851153076505290539169),(1409,11879637135),(1410,626471110239484295984830455961),(1411,69521536631065378811396296),(1412,8707921672962785788108),(1413,1139544312227045589),(1414,5111783787106310499644423416447148),(1415,5838848023),(1416,9335151509363786260680),(1417,103915862712458),(1418,123709823779005),(1419,29319808829438021958082586),(1420,4612172457219889520669),(1421,9187573055923462799573),(1422,8966158070098450620623),(1423,104576695564619044209549341),(1424,1914091971287842864),(1425,130306826453197),(1426,134156726722611),(1427,133597307232307),(1428,1044962122311327951),(1429,123708816728209),(1430,127006881423459),(1431,24181431311140196295327761),(1432,34155069322960886986653713),(1433,1058466323519676623),(1434,1715904447336759322),(1435,9187573047126564462797),(1436,623997044324487282064988283088),(1437,37783211921963461326110746),(1438,53329938096153),(1439,68917073707745064103805096),(1440,27808651527870649867649046),(1441,309520072064724675183499501597),(1442,4612208486017445355549),(1443,123709823844509),(1444,8670996651920655474888),(1445,9298240006267967611082),(1446,76171292834334579537576138),(1447,8523413694331284406439),(1448,118761685827607),(1449,91819019985034),(1450,76473450479738995181469900),(1451,1085495067504197648),(1452,106392002710389207247274016),(1453,74962256293719262833090758),(1454,133605831155925),(1455,1878069771875745852),(1456,13577366650333239771216),(1457,1139547611231772903),(1458,136904768684193),(1459,29319808829436374502596625),(1460,626472924366164552817562976456),(1461,120960977551387),(1462,120960976511003),(1463,9187528014429429596364),(1464,702614871807893535),(1465,123709555343505),(1466,118761685434451),(1467,1121515068766748853),(1468,12765709898993713274909),(1469,1139543212648267957),(1470,1094503917571219669),(1471,544757697290793403921059741836),(1472,968389378673074311),(1473,9187573052624927908041),(1474,76473745650164372365574357),(1475,1062978719844114637),(1476,139104060407965),(1477,53329938096145),(1478,12765628834750780817487),(1479,827042477460455760500823244872),(1480,1139536064882999453),(1481,1085495067505270953),(1482,70427898814747242860322966),(1483,8929206035155875692742),(1484,8929264583050610270409),(1485,1085494518957662409),(1486,1558361475721682970),(1487,11275657367),(1488,932356186828841099),(1489,1058466873409224843),(1490,9335137998014275797193),(1491,132506990485680),(1492,11879669898),(1493,1058466873409249419),(1494,1085496717980950733),(1495,1121523315305160857),(1496,8412566572510404124811),(1497,827043686533867342118183862342),(1498,62871706699349633019265160),(1499,1085470876638642321),(1500,13318999609771288756258),(1501,1040450275608510665),(1502,37783211944482009621430304),(1503,120960977551507),(1504,1589821252104241226),(1505,12684976266),(1506,8966104026352293486731),(1507,29319845736440270149992480),(1508,133605831139541),(1509,133602609111139),(1510,127008761258150),(1511,1135043461982617789),(1512,73450951463264434129682638),(1513,1040450275608019079),(1514,29319845686869884500394006),(1515,601709589223104097533208133833),(1516,8929215044004330766538),(1517,8892357587952868163744),(1518,119860391796882),(1519,8892357587952868188320),(1520,8929206035155875668169),(1521,9298244509318174605513),(1522,7018421889855875977725857430233114),(1523,8892371093803612373193),(1524,10588994098295986184221),(1525,9335137998014946812064),(1526,34155733468823776722681870),(1527,76171514204269013838266569),(1528,1026942225773822109),(1529,127558852821160),(1530,1139544861915447469),(1531,62871485144761566481203340),(1532,1121523866068074712),(1533,1085496717980852429),(1534,9187564044325960188108),(1535,1121521666105204940),(1536,1121523315976560841),(1537,8560329705974532849870),(1538,1121521666105114777),(1539,76171514204269013838307544),(1540,623997044361412295409798979800),(1541,76171514204273961640591561),(1542,103915124400182),(1543,70427603630808318149271692),(1544,76473229087281614337671356),(1545,136904768684185),(1546,118211594223783),(1547,1067478470241165512),(1548,9187519004480590504137),(1549,76171514204266814009647305),(1550,932325396946477110),(1551,1135041812513849533),(1552,1139539913106366621),(1553,136904768684201),(1554,12322934001327489499150),(1555,601709892008019875145216278732),(1557,7674777865008324853814),(1558,76473745663678469782593736),(1559,113808983597131),(1561,8412701696994047139994),(1562,8929206035155875651785),(1563,936862535503929483),(1564,1058470171206344843),(1565,1288112508703596558),(1566,27808651491856696255627278),(1567,11275657359),(1568,101716369547318),(1570,8265136760399987286172),(1571,1139543212648112304),(1572,1026942225236975816),(1573,1121530463137759433),(1574,34156139369260888915304480),(1575,9187564043226314367183),(1576,10551947455322220896270),(1577,8523422699330979070151),(1578,1080977166776803382),(1579,1058466322915647630),(1580,7674777890846378377350),(1581,968388282986668167),(1582,9335079442422691332250),(1583,8412701704141543784598),(1584,1360178899908419598),(1585,972895730300936330),(1586,990912328437547147),(1587,8265082710607321956496),(1588,98416425255046),(1589,133605831098514),(1590,14020088509751536091181),(1591,8486470663288824971398),(1592,1094498968963571890),(1593,1094498968963571893),(1594,1094498968963571858),(1595,127008761233542),(1596,129207784521866),(1597,1040455773166624934),(1598,8412701699742960402574),(1599,8523422700980582056135),(1600,1040455773166624902),(1601,125908511481958),(1602,1630414672719790122),(1603,1044962121573064870),(1604,128107534688406),(1605,127008760782983),(1606,1040450275608436886),(1607,1035951066040360999),(1608,1121528813870399654),(1609,8412728729037776216221),(1610,68917073748281311054004381),(1611,1121528814205796553),(1612,1139547611231772898),(1613,129207784546474),(1614,34155069304946488477171729),(1615,1117024664621293736),(1616,113259361722383),(1617,13577312602188029493265),(1618,62871706577752443885592712),(1619,12987070831177165439005),(1620,14631485530),(1621,1121530461661241528),(1622,8929034874177625145458),(1623,1562793056464879630),(1624,98967590600734),(1625,9298276039463032791218),(1626,1094503917571063974),(1627,1094503917638443174),(1628,995415378779332754),(1629,65289410570967669760229511),(1630,1080977166776803345),(1631,127004733939811),(1632,8892375604000980631728),(1633,12322906976431257542670),(1634,8301958174457740894356),(1635,73450730012249808406995078),(1636,1121521663957368967),(1637,76170628652458287555674268),(1638,1139547611231781052),(1639,75264672270106852683555023),(1640,9335151511563211866284),(1641,1053911039865626654),(1642,1135028616763613340),(1643,972895731106119826),(1644,1026944424327389329),(1645,1080981022584717456),(1646,9335115476167445512380),(1647,12987016787981905813536),(1648,1094498969366208720),(1649,65289410570967669760229521),(1650,7969898747490334834833),(1651,1121523315976634569),(1652,76171219020334487710736585),(1653,1121528814205984944),(1654,8597223194671640666322),(1655,111610900471954),(1656,136905372663977),(1657,8892357587952868196564),(1658,942110),(1659,136905573990581),(1660,136905574121641),(1661,981843547941068830),(1662,12765628834750780792858),(1663,8892357580805304320145),(1664,16175144990),(1665,4908912642396202648349303235002568),(1666,2842927),(1667,1117024664621359272),(1668,13355929156955920621615),(1669,981853444753825822),(1670,1094503917571219657),(1671,9298212923638247186507),(1672,8597218685024632193230),(1673,941344690761965702),(1674,9150666051479267770541),(1675,13624508587),(1676,65894353330339971014918343),(1677,103915124400158),(1678,8892357587951592669337),(1679,12081062027),(1680,132503232192542),(1681,1044962122311016615),(1682,1085491219280551951),(1683,136901614207006),(1684,129200267509790),(1685,76171514199766510232502441),(1686,9187451444438463226040),(1688,896308694488260742),(1689,3732401646208640133980036894138422),(1690,8412692696392130568246),(1692,15435751478),(1694,66801158339423905769586710),(1695,15436791862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261233,get4 s2261233 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261233 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11244cc80db1839 0xc3c47c83ab0882 0x2d64226896b102a 0x177c40d84a309da) (w 0x1d92537c4f30102 0xcec40b813501f6 0x20541d5830f066e 0x61407b80830126)) (q (w 0x29bc37786790306 0x1eb43f982df122a 0x317a48ac4f305c6 0x234c1fd8d3d01ee) (w 0x22f443f8827062a 0x1e2c5f884c70bfe 0x4e40a5813b1032 0x20a4408881f122a))) (q (q (w 0x2042ef881b0f5a 0x266c2348962922b 0x258e07682fb0082 0x209c1c680531045) (w 0x17fc182834f117a 0x113420e82f714ca 0x29be2518829103e 0x15d441385051179)) (q (w 0x194565c8230bfe 0x30f45ee815b069e 0x29bc09880f701ae 0x24c4b18bf11032) (w 0x2744699881502e6 0x1e2c13380ed104a 0x6540c887410eca 0x206c2798915032e)))) (q (q (q (w 0xb7c40f84a30bbe 0x20a440887f305b6 0xb8c3d680170102 0x4c469988ec89e7) (w 0x744076899b02fa 0x23b655e8c588bbf 0x34c0788a0f17b9 0x2a2c47687ff02fa)) (q (w 0x207c3a086f3102a 0x13f440d81d50f5a 0x141441149158272 0x209c5f9821912c7) (w 0x1a442ff88bd048e 0xc1439181850cea 0x2044126881f01e2 0x7442ac8139032a))) (q (q (w 0x1d9422b891504ce 0x20427e88291036 0xb6c3d6801709e6 0x10a2391c7f305c6) (w 0x21fc41383f50bda 0x1ec18288290bfe 0x207c48a872302fa 0x5c2ef876508ae)) (q (w 0x13f440d82df05b6 0x20441482e309e6 0x20645b388148853 0x1dc24f88ed0e82) (w 0x3c4182838500f6 0x115c214817702f2 0xb7c40f85df0eca 0x5c414881105b6))))) (q (q (q (q (w 0x13cc27e881b0f5a 0x1212078c08105c6 0x22f21c2c42101da 0x9e462d836d16fa) (w 0xa5c06e81c102b6 0x11fc242841f082a 0x2454699805900f6 0x11341c2817702fa)) (q (w 0x5c16d82df01e2 0x20417184f309fa 0x26f45f2880c81e3 0x16c440a844d12d6) (w 0x2d64276869f1282 0x19cc3738669030a 0x12dc162866b02c2 0x38c14a86411056))) (q (q (w 0x5c3f982db05be 0x644408813b0102 0x13cc27e881b0f5a 0x4c43b240e385c6) (w 0x13b407b844d08ae 0x19ac33986e70306 0xe160c8813b096e 0x20ac32085eb07d5)) (q (w 0x1e2c0718385870a 0x204416d82df01e2 0x206c3d680171052 0x20417184f309fa) (w 0xb6c16f838481e3 0x1eb400b88291022 0xb8c27984fd1036 0x203c1d543858102)))) (q (q (q (w 0x24c1d88a7c87d7 0x115c0ca83eb102a 0x2b469988250eca 0x4e402c807f04ce) (w 0xe143c5817702fa 0x20a43f982db05be 0x206c3d6801703aa 0x20417184f309fa)) (q (w 0x13c21c2c0f105f2 0x10a641284218762 0x1d0433882670dca 0x11fe04986f3030a) (w 0x209c2a088e917c5 0x9a42ff88bd101e 0x11fc40a83eb183a 0x3c40ea81d10fe6))) (q (q (w 0xb6c14a864101d6 0x654040882908ae 0x38c3c580ed0eca 0x13f440d8385002e) (w 0xa563d682e309e6 0xc4c40a809317d9 0x1fc13380ad104a 0x127c1a5805d039a)) (q (w 0x4e40a581791032 0x1d9422b8195052a 0x38c3c580ed01d6 0x206c07882f9070a) (w 0x20443f982db09fa 0x5c0ea80811052 0x38e27982e30f5a 0x15dc10c834b0ec5)))))) (q (q (q (q (q (w 0x1b242d482470732 0x294a075c6550d22 0x17d418240f1867a 0x7544da83890c82) (w 0x209c4b18bf2852b 0x20ac2ff88bd1212 0x62407882950c86 0x327c50d80eb0cea)) (q (w 0x207c13380b7104a 0x204416d82df049a 0x5c0e880811052 0x38c1d784f305c6) (w 0x3ae3d687f30126 0x1d9427d846f167d 0x207c0cb81931036 0x1eb400b81d503a2))) (q (q (w 0x3c607184f305c6 0x17fc45e88e9104d 0xc4e4148991060e 0x20641c58ba300fd) (w 0xc4c09c814b1436 0x206a03fc741075e 0x1a4c32b806d0be6 0x1fc4118219048e)) (q (w 0x1d0413485b301e2 0xb6c126809301d6 0x74404088110fe6 0xb8c3d6801703aa) (w 0x1fe07183af09e6 0x77445e880f0a61 0x206c03686930492 0x9a407883cd0b66)))) (q (q (q (w 0x1fcc16d824d0e82 0x7540e880811022 0xebc17187ad002e 0x1b603f881501c6) (w 0x22f44078805104d 0x20ac48488230bfe 0xf2c41282950c86 0x93440f806d04ce)) (q (w 0x20a440887f305b6 0xebc27980170102 0x1b603f881501c6 0x203c4938b9f0a61) (w 0x99c64f88bd10fe 0x205403680831492 0x5c0e880e300fe 0x5e40f87ad0102))) (q (q (w 0x11b4313842309f5 0x19041c48a1280db 0x1fe19e88db19ba 0x18ea040c4611409) (w 0x1743ff40e38846 0xde0fa803681d7 0x2c12078c0110f51 0xcf45f041f588be)) (q (w 0xc4e17e8c0a852b 0x34b210dc5190435 0x2694578438588ce 0x115e17886ce87d7) (w 0x34aa23fc3031709 0x75c53c44f3839e 0x7860da81e08b63 0x26e04d80070139))))) (q (q (q (q (w 0x30d204ec4d503e9 0x6443d341f588ce 0x20dc3e845b39142 0x1fac2fe85d28bbf) (w 0x17ce0148b808bdb 0x17d647485050e55 0x2c2231dc34f1631 0x145418086698a32)) (q (w 0x145c28c85b68cd7 0x1c8e4b689f48d9f 0x1562395c5790ac1 0x1cea3b1c52d179a) (w 0x15b23d4c7b90366 0x2ea23e8c56f1a2e 0x1ffe4c0805300d2 0x1892406cbb90a79))) (q (q (w 0xed442e480f8526 0x326c2cf48ed8e96 0x4437649158ade 0x258e458800b001e) (w 0x25ae00383670c8d 0x42a4e8c34f0ac9 0x1c0c2b24a0581ae 0x284e2688a14941f)) (q (w 0x2c00780110385 0x440de4a1b8a2a 0x17ee20c85fa94a7 0x29be3aa83b510d1) (w 0x29e63d284ad1121 0x144e2aa833f0a25 0x1c8a578c3fb1575 0x27fa391c6e7096e)))) (q (q (q (w 0x2822582c9f50e26 0x2cfe222844b066e 0x2d662f7841d0c4d 0x2d9e19f833d0c55) (w 0x15be48a823b0add 0x1aaa5c0c2570e75 0x289c3194b8581ae 0x3543df4a27891a)) (q (w 0x1f2431540d58f86 0x1f2615585470c4a 0x33e45d1c2a51435 0x1a44fe4ba98c4a) (w 0x443b04bb980ca 0x1dd40058775001e 0x297e52f864097bb 0x44007800b0de1))) (q (q (w 0x2c0df46f1914e 0x2c3ea4be18022 0x2f8e4308011001e 0x18e631286390b6d) (w 0x2f96315807f0b79 0x2fb60e982630a9a 0x2f9630a89ad17c9 0xc142c98cdd0b75)) (q (w 0x2d641824c0b8bde 0x302c31f86410b26 0x18544d68be50a96 0x18fc2d7862496b3) (w 0x2f9609d87948b5f 0x2d62605c1851222 0x182c39f45af8b5e 0x178c2f88011195a))))))) (q (q (q (q (q (q (w 0x9745f685af0a36 0x182c65645af96b2 0x4450d80f112fe 0xb3c30a89ad16b3) (w 0xb3c24185af0596 0x1e7a4d6c5af0596 0xad415b82190276 0x2fb660586730d42)) (q (w 0x279a614c5e30c49 0xd3c44149e78432 0x52c5f24c3190ba 0x98c2a6863897cb) (w 0x13ea2d7c5af135a 0xd3c52a463992ae 0x1b0630586c0935b 0x14642ca8b590905))) (q (q (w 0x2d662d782ab054a 0x120c61ac60f0d6d 0x310e2d782a50556 0xa94155860f0905) (w 0x310c00588a50b5e 0x310e2d782ab054a 0x310c007860f1149 0x16bc15282ab0906)) (q (w 0x145c17285b69887 0xaac5ac8c430022 0x146c31f85af054a 0xa945ac8c430022) (w 0x286c49a85af0556 0xb962d782a50556 0x2afa50eca1d1575 0x9742d785b70c3e)))) (q (q (q (w 0xb965ac82e5059e 0x1db22d7c60f1175 0xaea45dc10501f2 0x86441146998d32) (w 0x2c3ef4abf9022 0x1e0a5acc00f0022 0x1e32621c1430296 0x3ec40b4c59827a)) (q (w 0x205207dc8bb0eca 0x1d2a45dc8231986 0x244264fc193032a 0x2d62656c2471216) (w 0x2c35b4895912a 0x2d66452800f0022 0x24f6123893d0731 0x65c67cc0871959))) (q (q (w 0x16f2695c2191a2f 0xfec62f4d2d87a2 0xce41a188d298bf 0xcd419e88d29a5f) (w 0x7041b28d109a67 0x234c2ea852701b2 0xbdc21187e715e2 0x317c4fe8d2f060a)) (q (w 0x34be1fd849d14a2 0x23be66f809311dd 0x167a69bcc690889 0x7dc29e43918722) (w 0x151c61141f78a42 0x308e049885c8a43 0x17da69dc093134d 0x1ec26c45f7883e))))) (q (q (q (q (w 0x190269ec17702e6 0x220443787930992 0x182c308887c9a83 0x146c28b86229a87) (w 0x208c0f288b69a8b 0x34226a3c249122e 0x347c5894d498af2 0x176c4ab85eb0c86)) (q (w 0x123a589c51b07d6 0x30c3a347f58fea 0x2960c583af014a 0x52c6a5c0870309) (w 0x353e0d584fe9a9b 0x1ad26a8c21919f1 0x76a259c4b3095e 0x186c2744d538dea))) (q (q (w 0x29604180a48c37 0x183c6a1850510ed 0x25e04b89ba9aab 0x13ba2c2c3790b09) (w 0xd8c5df4d578952 0x356e1b18abc9ab3 0x26e415c8b6d0ac9 0x51c3224b6d8d3e)) (q (w 0x357e29f86249abb 0xeaa6b0c4770c4d 0x358e1e685bd0a4e 0xd8c437814b1511) (w 0xd642b84d658696 0xf3c27f4d678b12 0x13ec2668cd89ad3 0x35ae5958a7309fe)))) (q (q (q (w 0x35b631a855d091d 0x2cee1f685dd1675 0x289a6b7c31f1459 0xaea513c96d130e) (w 0x6ac494426f84de 0x4e409d8793097e 0x1b9466f492990ea 0x35ce1e68a6a9ae3)) (q (w 0xae46bac9470311 0x52c494886e9aef 0x33de2f38cf69253 0x19126abc3bf1aad) (w 0xf045394d798206 0x6419686ae9af7 0xddc02684130196 0x60c27684ef0c66))) (q (q (w 0x1ca40b18161030a 0x1a7c33686571272 0x4ec25b82b70d4a 0x12a45ea4019858a) (w 0x56427b404d8296 0x13ec03f84fc8197 0xdde2a58cc082c7 0x13ec27e846f19b1)) (q (w 0x19b62f186408827 0x1f62000c00106a9 0xa6415a46af859e 0x16c26bfc2451afb) (w 0x357c586862b083e 0x21d443d899319d6 0x1a7c6bf45b190ee 0xe341824d818d16)))))) (q (q (q (q (q (w 0x5ea4d7c5bb135e 0x31f4201841b0fce 0x277c032805b18d6 0x14145258c79001a) (w 0x20c46b2817b90ea 0x35941cc88589b07 0x61c02984e70696 0x18c4319829b0aee)) (q (w 0x25b432b86cb056a 0x1a3434986a1130e 0x5e2273c60f10ee 0xb3403c8bf1034e) (w 0x1f6443787930e8e 0x4e40a5813b04ae 0x14b46bb89930a8e 0x92c0ee829d179a))) (q (q (w 0x355443a84e7048e 0x31aa273c60f10ee 0x315c63c800d0806 0x300418283c506b2) (w 0x24c04388590e8e 0x179c2f284e70106 0x21d46aa87210bba 0x21dc44087fb1062)) (q (w 0x18c2273c8170c1e 0x16c25e5cd091796 0x2f2c2bc887b04ce 0x61c15681970e8e) (w 0x2484135829b0eda 0x1c044b68657056a 0x220434686930d42 0xab42d84bcb8c1e)))) (q (q (q (w 0x76c4908d490eda 0x1a9437b89e50cae 0x35dc15a864f0d46 0x9340f1829d0532) (w 0x211c5e582470496 0x183c2e088810fae 0x21ec4c98d2c8b63 0x1bd435883529797)) (q (w 0x76c1ba84a906a7 0x1ca46a4856313ea 0xad4351869f13ca 0x15e4128825512be) (w 0x21cc423824d1796 0x76a358c8590fae 0x158c1bd84a906a6 0x15f411686351a12))) (q (q (w 0xeec406422d8e52 0x15e44ff85a704f6 0x98412d887b0fb2 0xd4e3eb887304ce) (w 0x15e46a48cbf0b4d 0x279411683531796 0x35fc0ee81df0d46 0x21642e08615048a)) (q (w 0x3604388860f10ee 0x76c6428c7c845b 0x52c327886f0dee 0x1a8438082b90272) (w 0x1d1c358822d0d1a 0x23c049808710b2 0x21e42d88083011a 0x1f5c43a884709ce))))) (q (q (q (q (w 0x170441888810ff6 0x1d1a116c8170c1e 0x187c12b82eb034e 0x9340ee852d1326) (w 0xdee43b82470496 0x1f641058c030a41 0x68c17587ff0476 0x360c490876d055a)) (q (w 0x1a3434989870cae 0x22043fd881706f6 0xdee39085e710ee 0x21640bd8c011691) (w 0x1c842f2837b0126 0x21dc3fd88751aaa 0x35720bdc8170c1e 0x35d415d437b828a))) (q (q (w 0xa640ef864b06f6 0x622273c1e3053a 0xac615885b18536 0x357c49a85cb0941) (w 0x35242b2887b0696 0x1bdc32581db03e2 0x21cc423864f06f6 0x21dc2e087fb0fae)) (q (w 0x1ac60a5886f0272 0x21ec0fd85790b4d 0x65c3a3826706a6 0x1ac4081829f134e) (w 0xbac12682b10576 0x24843b682ad0346 0x1c0432986570e22 0x1a3c349868b0d42)))) (q (q (q (w 0x211c273824b0d1a 0x18543fd87d710e6 0xb0c15e88170c1e 0x40e16287930582) (w 0x257c1bd8699053d 0xab412a80fb0c96 0x9341758bcb0542 0x1f5c4398847048a)) (q (w 0x35245e541fb902e 0x1a8c32a89e506a6 0x1a0c1bd81db0576 0xa640ef82430c96) (w 0x18543eb8873108e 0x24c42c808f0c1e 0x2f2a121c0870e8e 0x9ba150c87b04ce))) (q (q (w 0x1bd437b864d0c9e 0x1c041508d4903b6 0x90c0fd868d0d42 0x21c42c8747034e) (w 0x40c046808f0126 0xb043c9817b10f2 0x8b415e82c50586 0x205c3eb88470c1e)) (q (w 0x170441888810ff6 0x15146868bf88207 0x1c842f28c9b060a 0x21e43078d5510ee) (w 0x21d408182130432 0x21c43fd88171062 0x5ee1bd864a8207 0x205c43f81031a85)))))))) (q (q (q (q (q (q (q (w 0x3fc6bc41038f6a 0xa74348824a81ff 0x7ee15c8d770d46 0x1a8432b82b10575) (w 0x139c125868d0d26 0x7ee0fd82c30582 0xea427e83811431 0x1d1c0d983cf1ad2)) (q (w 0x20c049808710b2 0x21d4439884703f6 0x1ed449488170fae 0x2864673830483f7) (w 0x21dc39085e51936 0x205c43a860f1aaa 0x7ec109821910f2 0x40c44087fb10fe))) (q (q (w 0x40e40b8d431062 0x13f427f84d11431 0x205c6aa8c9883f7 0x6060c087b4845b) (w 0x205a121c2cb0d5d 0x151c5d4426f8c1e 0x13a2150c2cf0486 0x113412584ed014a)) (q (w 0x1c1431189671272 0x8ec11f85450e0e 0x15dc2cd83051a12 0x3334251838d082e) (w 0x175428082a10c82 0x21dc172887512fe 0x29643c82190bc6 0xa8468485771999)))) (q (q (q (w 0x2da2150c5e30a02 0xac617d82ff0fce 0xb2c2a289690c81 0x1f8c49182771852) (w 0xa842e882b101c2 0x9ac15a86a313ca 0x8642f182e510ea 0x20c40818b6310f2)) (q (w 0x19646be42b18ff6 0x25fc05282a10e0e 0x2d8c43c82190562 0x21c41378877102e) (w 0x21fc41887fb0206 0x1932158c8171a86 0x71c3da808f011a 0x92c122825104aa))) (q (q (w 0x21ec3eb8873108e 0x75418c408d85ca 0xa842cd897f0ba2 0x33343368879071a) (w 0x1fec4188b630bc6 0x40c17282b1057a 0x23e137887710fe 0x3ec15681ad05d5)) (q (w 0x93412b87470f6a 0x2920c0c181048e 0xa866a1826b0532 0x9dc13f80c90119) (w 0x75434e80a5053e 0x3334336838d0b36 0x21c415082bb0302 0x8b443c82190cb2))))) (q (q (q (q (w 0x350c047870712ce 0x9bc172887b102e 0xac415e887f0206 0x1932046c8310ff6) (w 0x1aa41638141027e 0x1ed2052c1c70cfe 0x29415f8d410296 0xaec04681e303be)) (q (w 0x166c32c82210542 0x21e41c687070432 0x178c666866d011e 0x21fc1728d43045a) (w 0x1f5c439884704de 0x18b43fd88171062 0xac415e88710206 0x23e07d87b4811b))) (q (q (w 0x26ba052c1b315c1 0xf342de4181883a 0x8861568d60838f 0x1f8c50c8c4b0a0d) (w 0x163c2cc89570996 0x1f64666866d1482 0x21d415282ab0486 0x100413b422d8bc6)) (q (w 0x141c4bf87e30ba2 0x163416582430a8e 0x11b42678b110cda 0x25e46148a1908e6) (w 0x40c43a85e3045a 0x205c6a1887f011a 0x40e4858246811b 0x8b6254814b144d)))) (q (q (q (w 0x15d44ef806518f9 0x52c4ad822c8487 0x9fe1a78aea845b 0xa7e34086d708b1) (w 0xa86117823b0ae1 0x16ec2de859717f9 0xafe1eb8cfe8563 0x2e42163c2190569)) (q (w 0x25e4614866d0686 0x15041ee85bc86a7 0x1166380856487bb 0x2442273c01d06f5) (w 0x1c0468445998126 0x19361a789e88b37 0x255a327ca1909f5 0x6bc209465387b6))) (q (q (w 0x19fe03c817c8827 0x1a0e2548a4d1a99 0x2242347cb0d0b6d 0x14c234cc8d10952) (w 0x242c125469d860e 0x153441246a3830e 0x10d455b46a98906 0x2d0221aca8f09da)) (q (w 0x10d621a842d0862 0x1c82357c4a90c65 0x20922e6c5cd0b9e 0x11a2e7c8210a7e) (w 0xec43a94347868e 0x293a358ccbd0e8a 0x184469c46d7827a 0x10741a1847c8deb)))))) (q (q (q (q (q (w 0x1eb223ec6270c4a 0x77434e47479556 0x3ec07e875c8d3b 0x24c0c340fd8856) (w 0x1e4e0078be08edb 0x1ed62f882a70c4d 0x1b5a3ebc5e30fc5 0x269445746d78956)) (q (w 0x1fee59086748fb3 0x113e1d8844f19bd 0x111a3ffcd0b0f8d 0x19e46284325864a) (w 0x10d60a58434902f 0x20c642d81430f21 0x21663c586050f49 0x5e2437c53f0c55))) (q (q (w 0x12dc3d1487180f2 0x1c004815a90e7 0x21ee0a5881090eb 0x4b2440c07b02e9) (w 0x2764461490b81da 0x163c16a8ccc9253 0x26be66f88249327 0x14d468080a30f81)) (q (w 0x183c3058d2893d3 0x140422c868c9483 0x189a122c1dd048a 0xa9e15384598bce) (w 0x2936432857910cd 0x9be37a826f10ed 0x3c00580110dc5 0x1f1430087bc8dc7)))) (q (q (q (w 0x2c00886d290ef 0x21244a746d3801e 0x222a4a7c8850fb6 0x248a527c8c50952) (w 0x2aae2e885d301c2 0x189255bc7330c65 0x86456a4ae18bce 0x29d62558a7495ab)) (q (w 0x283e10c8a0f15d5 0x5260a483510921 0x1e4a586c94b0c5d 0x2d061058b21845e) (w 0x2c00780110d81 0x33d43e146c18906 0x2da630388209693 0x16bc4134bcb8c16))) (q (q (w 0x6443c645af9796 0x64440b86e097c3 0x29d6049881794ea 0x2fe61a7813d1661) (w 0x20ec3df8d4d0ea1 0x1ecc6a6874497fb 0x321612e8a1a9803 0x32f616782cb1435)) (q (w 0x310465fc60512c5 0x3142673c2a30552 0x206267fc4ab0d36 0x32f2685c8910c0a) (w 0x65c39c4d298a8e 0xb2c4b14d2d8322 0xb2c6684d39859e 0x7ac3b14cd183aa))))) (q (q (q (q (w 0x2e065c087c09a83 0x1e943e2813b1379 0x1f1a6aac84111a2 0x86446045b38b66) (w 0x18144684d5d907a 0x67439d4d619056 0x24c3d7419d9a5a 0x24243e04d2d905e)) (q (w 0x20f26b2c7af0f8e 0x64454049cd939a 0x35e652087ac9aeb 0x35f640886051081) (w 0x14c26bfc18f0f2d 0x7226c0c53503ba 0x2ff44454d8386d2 0x1a0e0cb86829b0b))) (q (q (w 0x20426c3c1970099 0x362640a88190b32 0x362e41286051191 0x36363b2860f0eed) (w 0x44007800b0fb9 0x6540c8875a8fbb 0x1d740cd87829b1f 0x22ac3694d8f9b1e)) (q (w 0x22440a588408da7 0x1f7644387dc9157 0x44633c86670221 0x1b4e12d82670da5) (w 0x36460cb819f0eb9 0x364439d81950e6d 0x364e12b82489b23 0x1e426caca4d10d9)))) (q (q (q (w 0x1e826cbc76b0336 0x18d26ccc77b0336 0x3ca6cdc86d149a 0x3ce0b98179084a) (w 0x36760d3825b05d5 0x367e16682c90fb9 0x24226d0c0f112fd 0x368e04383bf04ae)) (q (w 0x15526d2c9b50ae1 0xdac2b94da788ce 0x8ce119807d047e 0x115a2b9c2cd1b39) (w 0x13b4067845308aa 0x261c3728ad5091a 0x19cc33883730d42 0x6545368a55009a))) (q (q (w 0x224a1b9c14b0952 0x16ea6cec8430296 0x36a64e589550706 0x13626d5c3d104ce) (w 0x18044204dad870e 0x52c3a14daf9072 0x61c0c180870e92 0x36ce17f84849b63)) (q (w 0x2ec26dac6a70f21 0x35544614bb1859a 0x20bc600885a9aab 0x210c10c88c49803) (w 0x2e861b38ba09b6f 0x14aa6dcc383093d 0x10645cb4dbb8a2e 0x11226dec31b154e))))))) (q (q (q (q (q (q (w 0x2c5294dbf8636 0x52c42d4a53801e 0x61c0c180931a5a 0x2fd61678bf49b83) (w 0x20fa6e1c31b11f9 0x69c0bb4dc58296 0x98c2a189c89b8f 0xe0c51d49c9839e)) (q (w 0xc421e8a349b93 0x68c5d882ea9b97 0x1e3409e88329b9b 0x374604f80c29b9f) (w 0x12026e9c24d05d5 0x29b43ca448184ae 0x6fc2ba4dd59502 0x247e48f82469baf))) (q (q (w 0x1e82371c79b0dc5 0xe423cdc739077e 0x145c697423f847e 0x339e1568ce68723) (w 0x33a2369c2610da5 0x7443e44ce985fa 0x306e17e8c1a8f93 0x160a287c50f1019)) (q (w 0xbec1bb45838a22 0x1616288858486ef 0x2fe2406c1a11ad5 0x1b3c4d44bf9831e) (w 0x660c880189353 0xac24afc1b912bd 0x64c08842b183ae 0x1a3e367868e8223)))) (q (q (q (w 0x3472589cb130ba1 0xcf460d4d1d85fa 0x6063678180867b 0x33fa36bc1910dad) (w 0xecc1cc4c1b8322 0x8d611a879299ff 0x22623c9c143162d 0x86448f4b178af2)) (q (w 0x357412b8750923f 0x50c3d34d2f8432 0x37660c987389ad7 0x1e9c043818f18a1) (w 0x376e3e387591126 0x1e9a541ca830eb9 0x1e826eec7c7031a 0x22526efc7c1031a))) (q (q (w 0x6345404de18592 0x379653984fe9bc7 0x3766541818d1bb1 0x11be27d846f17b5) (w 0x1a9a5edc3b51211 0x50c4444de78286 0x19e46054de98f3a 0x1d2c6bf87b89bd7)) (q (w 0x344c09b419d833a 0x377c3bd4d1389fe 0x377e0c687969aff 0x2d426f6c1930ead) (w 0x2c944014b51860e 0x37be34f8941056e 0xfec5738a151591 0x2f6e12b8bda95cf))))) (q (q (q (q (w 0x35926f8c3fb0935 0x2e0439d87b3076a 0xada6f9cca10f7e 0x379a6fac2c50276) (w 0x1efc3c187b7095a 0x6343d14de78f5e 0x28545154df78efa 0x1f02515c3d519b2)) (q (w 0x4ec64e4de79bce 0x37ce6f987c0993b 0x31fa5ddcbbb0609 0x2dd26fcc449145e) (w 0x26246504b75889a 0x6024c4c0831a4a 0x262427f84fd04ce 0x21c62849899a4a))) (q (q (w 0x3146419878d0e86 0x7a2692c7e707d5 0x19ec13986870006 0x144468440038372) (w 0x9f40f980030a1a 0x2b5415c824b044a 0x1a440dcc219122e 0x19cc33a86a10e02)) (q (w 0x9ac56a42738296 0x146407885d28a23 0x19ee5fa863f1436 0x2a0c3c181990e75) (w 0x12ac44841999bb2 0x337c4a18cfc9507 0x1e726ecc1430956 0x1eba6fdc7bd1502)))) (q (q (q (w 0x9cc2cc4c5198a2 0x35c0df4dfd8126 0x24560df89149bff 0x2002700c1531865) (w 0x6840964801812a 0x14941ce4e0381ce 0xfd42ea45258496 0x381e0d081729c0b)) (q (w 0x4b2704c4c90939 0x2fa4e9c13113a6 0x2e746374e0b8082 0x2f5437280f71282) (w 0xe5a5cec3b119be 0x1a461b47278e4e 0xa161448284986f 0x176a144c9db0749))) (q (q (w 0x1362637c0dd01be 0xd5c50c4e0d8fce 0xd8c56e8a3e9c1f 0xc742038a169c23) (w 0x1634588431d8012 0x17a47024b1185f2 0x384e03183aa9c0b 0x27da70ac5e51599)) (q (w 0x27de1e0815907ea 0x126a70bc43f0941 0x14642da4e1986be 0x36ec5ad4e1b8a2e) (w 0x318c0e18c7a96b7 0xdb26ddc31b100e 0xda424d4e199c32 0xd5c50a4e1d86da)))))) (q (q (q (q (q (w 0x388610c85649c3f 0x7aa047c0fd011d 0x14c41a489ab004a 0xb8c4d440258a82) (w 0x25541c089ca81fb 0x388e18789569353 0x1f9c1f58c491695 0x46c4bc8cd49c4b)) (q (w 0x22c5ed411b834a 0x4fc0a0864497b7 0xbfc1fb836c827f 0x70c0e589148283) (w 0x245663f88d28c8b 0x208c3c589bd1021 0x14b40ff84f29c4f 0x2bd2714c9350a7e))) (q (q (w 0x38ae2318b1b07ea 0xb9e2f182e70cd9 0x2b32716c93f09f5 0x351420b8423154e) (w 0xcd42204e2f88c6 0x8fe11f85709c63 0x33f2719c6051045 0x2ae43c547278e4e)) (q (w 0x224a55cc82b1046 0x38d6462886d19fa 0x11226b5cd6b1125 0x18ea71bc02d0052) (w 0x33f43cf463b8af2 0xae416287910f2a 0x375433986a1130e 0x18ec3e04e3997ca)))) (q (q (q (w 0x1edc3d987bf0f06 0x1dac31d876e9c77 0x38ec0c68d7f0ef2 0x35fe0a5848c8c77) (w 0x35fa71ec0890eb1 0x39065368e3f8db6 0xd3c0448caf19f9 0x1eec453874d0296)) (q (w 0x28b41ef888710c2 0x128c6a7874d875e 0xbd43dc48a7899a 0x206c44c87711862) (w 0x216c695874485eb 0x34ae42e87b310ca 0x36443b88c9f0f71 0x26b40268898993f))) (q (q (w 0x1c9e0a587269a9f 0x181441c8b391081 0x362a6c8c8370c1e 0x390e4a0872913ea) (w 0x39161a78c430fe9 0x391e0a182c50fe9 0x1a741244e49869e 0x38ce71988c28d3b)) (q (w 0x25041a782b319f9 0x1f9c27042b39372 0x392e5e88505071a 0x393627f83df0e91) (w 0x38e46bb818b1311 0xfb42228ac901ee 0x8643528aff1006 0x21941628005137a))))) (q (q (q (q (w 0x216c3d987911062 0x86472246a590da 0x26f44a38c0a9313 0xa57fcbe50126) (w 0x92c29181f3053a 0x24c48b8189073a 0x1e643c18ad50aca 0x19e432c86c913ca)) (q (w 0x391c16082c312ce 0x8644c486e10dba 0x38cc621834f19fa 0x26f43c141f38b82) (w 0x19e432c8d850b32 0x2b241f6848d0dc2 0x332c59c818b0366 0x7cc6a28e2b0e9a))) (q (q (w 0x128c66a86a51886 0x63c7264523800a 0x222c3ca8aff0316 0x1a9400285230f6e) (w 0x2dca291c4a319aa 0x19e40028ddb07be 0x224c6b58cfd0dc2 0x128c3528523118a)) (q (w 0x2b4c392452399aa 0x105c66584e109ea 0x33542918e4b1592 0x19a628a86688a47) (w 0x19cc350895b144d 0x24fc0d5893a8d4b 0x148c26888a70cd2 0xbe417d84d88a47)))) (q (q (q (w 0x1594593848a8e9b 0x1a7c1a78219058e 0x185a34fc9b91282 0x1b6c67e48a78bce) (w 0x1ef430787ac92b7 0x14141c68e0c95a7 0x1a6c51e4b2797a2 0xe1c3f24c0b8766)) (q (w 0x2ce458d8dac8fcb 0x348469384589b0b 0x13643f28dad84ba 0x25dc6c285070fce) (w 0x1662706c5230f76 0x38e60028cfd0db6 0x1942722c2190009 0x1bdc12581b903be))) (q (q (w 0x19644f282c10586 0x6ec28681db12ce 0x283c37086dd0fea 0xd3c67e80930432) (w 0x25840a58e33000a 0x6e62e084a30a3a 0x6ee1c3838d1421 0x141c3f384d90602)) (q (w 0x22620dcc74d0372 0x52c251885d1c72 0x99c69580048a1b 0x34ae3f286f7849a) (w 0x1d440028093123d 0x166248fc24d04ce 0x2b2400283ed1c7e 0x302c48f87e49c73))))))))) (q (q (q (q (q (q (q (q (w 0x52c251850d1a56 0x225c307881a8a1b 0x1d3c3078016923f 0x1f9c26c87e504ce) (w 0x143448f81970a0e 0x361428387e709b2 0x148c70681b91a8a 0x136420b8ac88a1b)) (q (w 0x2c9c3a681bb1a57 0x38363dd85230a1a 0x38346d687e51a55 0x148c2868b270e9a) (w 0x36b659388bc9a57 0x1f92706c5230a1a 0x247a71fc3810542 0x148c2868e47964e))) (q (q (w 0x218c30788149c9b 0x394630787409c9f 0x128c71c4e538e9e 0x189c1c689069c73) (w 0x105c62482ad09b2 0x38e40ca8ac91b1a 0x38346a28e4d1c9e 0x1434593874d1a56)) (q (w 0x116450d450d8a46 0x15b4131825d05d2 0xc92174c38d0fca 0x1f92192c00901b2) (w 0x183c40c445984ce 0x342c6c28d2b9112 0x2c9c6954887910e 0x1436291850d110e)))) (q (q (q (w 0x3582192c3251245 0x11643ac48878a1a 0x1f9c71c84d9032e 0x22843a68d850a0e) (w 0x224c3e3886d116a 0x221e44385230a1a 0x22d645f860f1055 0x148c4438e0d964e)) (q (w 0xc94313450d8a1a 0xc9620b84230baa 0xe5a291c9a51775 0x1ca42208983060e) (w 0xec432d89f507da 0x221e4be8d8b1c66 0x25dc7198e4304fd 0x2794326800484ff))) (q (q (w 0x148c1f6848b0dba 0x2c6442c84cd09a2 0x362c2bc8961069e 0x14342518e33117a) (w 0x186c3f6850e9777 0x16944ff832f03f2 0x1b94388872909d2 0xec428e85790566)) (q (w 0x362c71982c10586 0x143e443897d117a 0x258230dc9e50c99 0x14342518bbb0a1e) (w 0x73c5cf450f9a16 0x167c7128bcd1bf2 0x13345e885050cd2 0x17b23f6c1ab09a2))))) (q (q (q (q (w 0x9da443c1d90a2a 0x221e4438b9f87fe 0x22f43f6c7ed1c95 0x1d3a5ddc50f0a1a) (w 0x37e60c581a71816 0x143e2878bbb1b59 0x13446a28b6f0c45 0x36d44324b6f899a)) (q (w 0x35747244bbb90ce 0x2cb26d6c8c10f42 0xe5c2af80a3060e 0x1cbc4c189b90caa) (w 0x27d42bc83b10e52 0x183c4114397869e 0x364491455f916e 0x11141c285db0e5f))) (q (q (w 0x2bd459d8a24916f 0x35142518cd51886 0x15e45868cfc965b 0x28966a28a249677) (w 0x252e4fa894b19f9 0xc545b385cb0a5d 0xc94665452f8a8a 0x105c54a4db599aa)) (q (w 0xb8431d8ccb17da 0x1471d86270442 0x1ccc0c58dea8c77 0x177421186331996) (w 0x2624049879f0c76 0x310c25180051776 0x186c36e463b9c76 0x36b43cf8cfd0af2)))) (q (q (q (w 0x310c31d8bbb058a 0x1428684a31c96 0x14bc27f461b8a1e 0x6ac49f8b6f0a46) (w 0x186c297c4cd09a2 0x244230dc50f1a8a 0x37cc650814b0d4a 0x2cd231dc18b034e)) (q (w 0x21946cd814b0432 0x1a8411646a58f66 0x166417a8673045b 0x303a17acdf3193e) (w 0x1f9a4c4c387071e 0x262426c841719da 0x188c15682df05ea 0xb7e00284a30c4e))) (q (q (w 0x52c04985b1056d 0x196434f87bf1046 0x18cc39987290cf2 0x137431d82df0bba) (w 0xb7e25180050d4a 0xbd631185270ba1 0x353c46083b11131 0x17743178a4d19fa)) (q (w 0x111422080f705ea 0x261c4b68d7f07da 0x32840a589110ce6 0x140c581a71be6) (w 0xdce07c83728b63 0x1ecc432876b102a 0x27a231dc85d10be 0x1efc2bc864d0dfe)))))) (q (q (q (q (q (w 0x174a352c7c10f72 0x1b8428086590a22 0x52c1a78cfd141e 0x65407c8d4e8a23) (w 0x22643bc88230762 0x18ec35285111182 0x17043138623055a 0xab42b987448dff)) (q (w 0x21945f1863b1b46 0x18ee42e88670f66 0x1a9412d8c131509 0x2b52352cdf31962) (w 0x1b8432c89898536 0x2cec67e8c3d104a 0x27a6049814b069e 0x283e0ca80f911dd))) (q (q (w 0x9343a88197089d 0x304c17585730a6a 0x208c5078779055a 0x27a446088990de2) (w 0xe1c1c7863b0d4a 0x177421185e709b2 0xb7c15e85b10dfe 0x1704251842b000a)) (q (w 0xb7e3a684dd0a42 0xb7a2d8ccd30f81 0x143c286861b164e 0x174c1528b9e85bf) (w 0x1e7a30dc6270ba2 0xb143c887a11676 0x18ee2518c43165a 0x393c352c0930009)))) (q (q (q (w 0x52c37086790312 0xfb407b8ad31afe 0x24fc27f88b71236 0x186c2ee863b0356) (w 0x143c6a284a30a0e 0x7ea31dc50d05be 0x335419f86ff8356 0x22de6a28acd0c46)) (q (w 0x39043ad80f90f15 0x62c0d883ed0f06 0x2cb46da8ac9058a 0x143c16f84a319aa) (w 0xb3407949e98a1a 0x1c43a8cc90466 0x11041ff85cb0216 0x2d9c19a891b055a))) (q (q (w 0x27a40d5893f09fe 0x143431d88b70bce 0x3ce16f850f1a8a 0x1ecc5268b0d1afd) (w 0x22e430788248467 0x52c2af8b3b0c77 0x172c2b6823315a6 0x28942ee8ac907da)) (q (w 0x37e46058e508467 0x69c0c5814b123e 0xe341c08232916f 0x3cc3a68325060a) (w 0x351428684a305be 0x351429740f38a1e 0x108c17a84408467 0x2bfc6f342df882e))))) (q (q (q (q (w 0x332c002888b0316 0x8cc16f87951c96 0x143c079885b0a1a 0x374a192c0f31a56) (w 0x24c3b78909055a 0xec400287b7032a 0x337c0c585211b3e 0x2c9c44585791446)) (q (w 0xec426e850f0946 0x223442d83251106 0x34aa192c50d01e6 0x376a079c32501e6) (w 0x14043f38ccb0366 0x1b7433c89e50aca 0x38d46db834f0dc2 0x128c7258d6b118a))) (q (q (w 0xc96002889310da 0x3cc19282331ac1 0xc963528c248467 0x1f1c57586dd0d92) (w 0x228459388c5069e 0x232c44984a30466 0x22d4079886d0a1a 0x7cc00240f381e6)) (q (w 0x128c72589611a16 0x26920f9c0f308c6 0x22f2119c1d9110e 0x118c1198a1303e6) (w 0x2c5c44d41f381e6 0x143610e85708467 0x1932287cb8d0f7d 0x226459c80050466)))) (q (q (q (w 0x1b744f2897d123e 0xd3c25187b915d6 0xc04441885d1132 0x14be20e84d9070e) (w 0x6e60f981b912ed 0x15e41d882b30db1 0x6e46c58e3304fe 0x11340f9852f12c2)) (q (w 0x6e668584a301e6 0x1be213fc5790c99 0x3e440a42b38cc2 0x13b437786790306) (w 0x1dac3d981950296 0x1cea330c44d0946 0x260c1a7891119fe 0x1bbc372855f0cf2))) (q (q (w 0x327c00284ed1942 0xc042518b3908b2 0xdcc41246d9870e 0x1dec46087c11152) (w 0x208c50787be86e7 0x1b944dc827f0ef2 0x141b983b109d2 0x10ac33086d90b82)) (q (w 0x107426c844d0946 0x36221b9c46b0a5e 0x2ce444480050c1e 0x1b6650780048cc3) (w 0x19e4330888d1032 0x1edc0ca84ed0dde 0x11ac1b9885b0ede 0x1134251852f0372))))))) (q (q (q (q (q (q (w 0x7cc26c83870602 0x22320dcc0f3083a 0x6e21b9c85b0762 0x32b2297c1f31c8e) (w 0x141098a411942 0x327c2b8824d002e 0xe341c384590302 0x2fdc3a044598702)) (q (w 0x17cc07b80f90896 0x2a3c5ce804d07da 0x22dc1d881950de6 0x35e431d8d8d0296) (w 0x393c1c7838708b2 0x34ac251844d08d6 0x136459388bd0a5e 0x3cc20e81f309ba))) (q (q (w 0x16643dc41b98372 0x118c6b041f39106 0x358222cc1b901e6 0x654546452f8372) (w 0xd3c25187c715d6 0x11344368893118a 0x14bc706846b0f02 0x3cc0dc84591142)) (q (w 0x6e61ed84fe81e7 0x2fca22cc317121d 0x145e28a81d30a2e 0xd3c66f8aaf0dc9) (w 0x14be6c58e3312fa 0x111463580d90bb5 0x1be629185070cc3 0x4ba287cd7f0a1d)))) (q (q (q (w 0x136a443c0e7020e 0x2f44282838d019a 0x22de17c8c449153 0x22e63d983b10f81) (w 0x2b240dd841709b5 0x25046b841bb92ae 0x25842888976921f 0x142518d0b1c66)) (q (w 0x26945cf85d28a23 0x26964ab81d90a2a 0x22f24f4c21914ed 0x205c44a4a779736) (w 0x328437187dd0de2 0x99c37b825d1a42 0x255c5088a630fca 0x17a428d830519ba))) (q (q (w 0x14442f5850b0c6e 0x1ef2378c0f3000a 0x8641a789e90a4a 0x1b245fe8c01030a) (w 0x1b8436e89670cf2 0x14966508c43091a 0x8640f280f90d45 0x22243db88190ede)) (q (w 0x19841f685251116 0x6cc0d885071942 0x28b449d8be70316 0x146c25186f1116e) (w 0x3cc00285110bd2 0x21640c889768a4b 0x342c4be89610a5e 0x146c07984a312ae))))) (q (q (q (q (w 0xe62297c5250a22 0x193404982470b46 0x362c1a780050432 0x2794719896112ee) (w 0x1b8436e89670d92 0xfb46858c43091a 0x149429782f90df2 0x3cc28885e90946)) (q (w 0x362c1a783248a4b 0x1b244be8e3312ee 0x2584685850f0dba 0x1be41f685cb14ee) (w 0x135c26985e90946 0x146c07985251722 0xb8c62343258a22 0x133c33481bb17d6))) (q (q (w 0x6ea287c58717a2 0x2f4428788b70cd6 0x146c18241bb8b0e 0x143e26584cf134a) (w 0x141418a8b4f1799 0x6e60d981b88a23 0x143c292c5111179 0x22f2297c0f3064a)) (q (w 0xc9429785a39152 0x146c33d452f81e6 0x266a0e9c1d903a6 0xc1228dc2771246) (w 0x135416881d30a4a 0x3cc192852f09ae 0x258453a8976864b 0x13564be8e3310b2)))) (q (q (q (w 0xada292c5351539 0x105c220452f9886 0xe342a28527060a 0x32f45fa8ccd0a0e) (w 0x291430d82a51436 0x178c4bc8d450c46 0x255a192c0f3064a 0x914298461b88c2)) (q (w 0xd0c19b8b9b049a 0x145c46d8b910302 0x38cc4b08219069e 0x1592122c005117a) (w 0x1a2432481db036e 0x6c35d814f029a 0x23645c78cfd05da 0x1b944c189411372))) (q (q (w 0xd3c1d88a6509d2 0x38cc4b08d8b0a3a 0x1184287401b917a 0x536079832512fa) (w 0x53427284d50009 0x53c1228324829f 0x170400d41b781e6 0x25c45c88329036e)) (q (w 0x128c215814f05a2 0x5340798325089a 0x13942d180f28037 0x22f20a6c01b029a) (w 0xb440e98b911a1a 0xc94079801b029a 0x39143fa401b9a16 0x22643cb8c310286)))))) (q (q (q (q (q (w 0x20c415c414d88c6 0x1bbc37286590d3e 0x2c94246414f8432 0x1bbc32c8c430a5e) (w 0x13b20dbc6e51282 0x74e4328d97029e 0x1e7c0edc1431bdd 0x36620a7c6e5029e)) (q (w 0x74c27684e90762 0x5341728005029e 0xaf4235844d0946 0x3cc2f1841d03ce) (w 0x536192801b08c6 0xaac61485471a55 0xb9466882cf0fba 0x118c20e81e7029a))) (q (q (w 0x3cc00d85e3064a 0x2e441688970829b 0x119c079814d029f 0x35fa0a6c3250036) (w 0x1a844c3852f164a 0x1ee40c681f30ce6 0x1dc43cb885d000a 0x183c3c541d38bc6)) (q (w 0x76e0ed879d048b 0x76c3728d8f09d9 0x178c231844d03a6 0x5820e9c2bd08d6) (w 0x2ecc072830b027e 0x1c2438586bd0cfa 0x2a74227822711ae 0x19bc4c186550a6a)))) (q (q (q (w 0x1bbc37286e91852 0xec466f81f10556 0x2fd4165888d0fba 0x1e54444819b05ca) (w 0x1f6c42d88830ede 0xaf40e98849110a 0x22a426d81e706e2 0x118c20e862d0946)) (q (w 0x6c23580f30bc6 0x3960a6855b064a 0x39426b86691721 0xc9400d8467029a) (w 0x105c583401b81e6 0x3ce00d8d7c81cb 0x1f14414813d1551 0x314209fc77f0f4a))) (q (q (w 0x210c3c687af17d2 0xfb40d981131066 0x332c59c818b15ea 0x335400d8e2b145a) (w 0x3cc26e84631a8a 0x351416f8e14829b 0x2fe43a1416188c6 0x20ec3c6883d0f5e)) (q (w 0x57c05341d3905e 0x1c6c33c8667030a 0xed412b85a9160a 0x22343db87490af2) (w 0x216c44987951116 0x62c0898ca103a6 0x5340b08ccb0366 0x118c66a801b0946))))) (q (q (q (q (w 0xba2089c4dd01e6 0x13846a28af51892 0x44c72580e51996 0x1374079846319aa) (w 0x5344838a24829b 0x39462484e1071a 0x35140898e4b15ea 0x335426e80f308c6)) (q (w 0x13641808b3881cb 0x44e3a6841d090a 0x36120a6c3b315f1 0x33a449f415f9a8a) (w 0x74e4ad818482c3 0x11ac26c83870225 0x582089c15f083a 0x13fa089c113106e))) (q (q (w 0x57e23181ab145a 0x13641c38d911021 0x141c3f3883702be 0x39400d80f30226) (w 0x57e1d888c08227 0x35142e58c19127d 0x13442318b6f0a46 0x29342b04161899a)) (q (w 0x57a0edc86d10ca 0x57e1ce839b069e 0x337a0f8c2331141 0x65c0a642279272) (w 0x304c3888524829b 0x29943b38983089a 0x1ebc6968a0f184a 0x15e40028811105e)))) (q (q (q (w 0x210c41e8835069e 0x584251882f1076 0x39400d80f31066 0x183c40841138226) (w 0xba600d82df9072 0x183c41c41138226 0x24ec3f682de8617 0x394509893f0356)) (q (w 0xc9600d88370226 0xca620b841d1591 0x6c1928b271b5d 0x58417443258226) (w 0xba2072c32501ca 0x39608980e5164e 0xebc27f818b18a1 0x1d0c002808b0732))) (q (q (w 0x1b7433c86c90372 0xfb41a7848b0dc2 0x20cc25186f91076 0x255c26984cb099e) (w 0x328a089c8370c36 0x20f44e6853713c2 0x1d0c04588410376 0x394002801b105e)) (q (w 0x290c5fa8ba282c3 0x5842f18c9912f2 0x14288883903ca 0x255c30d81130372) (w 0x20bc41b80e509a6 0x205a089c01b1022 0x1441787af1a5a 0x1eba0b0c83b1066)))))))) (q (q (q (q (q (q (w 0x1e320ddc767032a 0xc2a0b0c01b02c2 0x135c5c88bff1896 0x39407985e302c2) (w 0x44c41a8811106e 0x3dc4e341138036 0x5861d888ef19be 0x44c0798b630615)) (q (w 0x6e072801b1022 0x1efa072c6790e0d 0x286c6d040f399f6 0xba62a685b48227) (w 0xc2e1a78caf0915 0x6c56483291a05 0x181430588cc864b 0x113e2ff88288653))) (q (q (w 0x2e62242c329104e 0x269a245c93f1426 0x288419241e583ca 0x118c56783131812) (w 0x2dda192c8af10fa 0x1fe467844cd854a 0xb940e8854d0556 0x2ad42c9830489ab)) (q (w 0x23c3d644db92ba 0x386c707408f81f6 0x3ee23183cd064e 0x16ea158c25d0561) (w 0x20e2150c58b0542 0x27ba26ec79d058a 0xddc6b980fb1442 0xf4c2d68b0881f7)))) (q (q (q (w 0x143e4a2880286ef 0x14460c18a6d18b1 0x223a291c089030d 0x2f54182813d07e6) (w 0x25c1d783cb078a 0x2a9c40384490216 0x1df45a480f9115e 0xf2e2d78d430636)) (q (w 0x223c292c35712a9 0x11345ff86d7078a 0x350c19488af0796 0x1df45a480f90b5e) (w 0xf2c36c88688797 0x22745a487a30efa 0x62c0d981a7035a 0x2545ff8dba8797))) (q (q (w 0x14be5008955078a 0xa7433c8dc50311 0x95c2d586950e36 0x14c429a853f118e) (w 0xc6c447880b03d6 0x20c4aa83af1692 0x16bc29787551402 0x14de45783291a86)) (q (w 0x22746fb89b117a9 0x21d427d81770296 0x18f417082d9107e 0x36f450e841b0c4e) (w 0x159c5ff8305154e 0x14cc1d7837f0a06 0xa40178b490756 0x7d418e80f70212))))) (q (q (q (q (w 0x350c18d88af111e 0x31ea0fac3290b5e 0xd8c5ff850318c6 0x7d418d88af06ae) (w 0x16bc6a18329000e 0xc762818c7683eb 0x22bc6dd8bff06b2 0xd9c18e45a38636)) (q (w 0xc6c19481f50b46 0x2ffa0fac5af1a86 0x22bc29b85210662 0x280403089550652) (w 0x1c0fa8c810a06 0x36ea18ec5af1a86 0x24843e143319c6e 0x1d5448686ef0cf2))) (q (q (w 0xa243be83c5118e 0x11742358bff113a 0xca4457844d08c6 0x280404189550636) (w 0x14de6a185af03ea 0x95c0cb81dd134d 0x3844463889d14b2 0xfcc281828902b2)) (q (w 0x1d544058c811692 0x3dc297805f063a 0x2a9c2248e370662 0x255450080830a6e) (w 0xca4457831b03ea 0x1db20fac5af1a86 0x16ac14e871b0cf2 0x29bc12b831d8d2a)))) (q (q (q (w 0x7d443480930eaa 0xec427f889c8a5f 0x24c18e4537875e 0x233c25b8160863b) (w 0x15cc167889d0f46 0xa4c07186c109f6 0x14dc18e824d05d6 0x22bc049852f035a)) (q (w 0x189c29081f510d2 0x21bc4638c130a6a 0x16bc6a1846b055a 0x8540bd41618652) (w 0x259c33c82470312 0x77c0f1871b04f6 0x1a542d586c1053a 0x22b4457824d04b6))) (q (q (w 0x21a404987e910a6 0x6443d1417b83ea 0x1b0427d8573113a 0x5ec175829301c6) (w 0x14d431388af107e 0x5840c585371826 0x21bc46385211692 0xca423585af055a)) (q (w 0x38e6a181f510d2 0x63c44e8e2d0f45 0x62c0718755032e 0x15144578b4902c2) (w 0xca46a1846b1826 0xe6a071c0050b5e 0xa3c2fd416196a2 0xa5213dc61710de)))))) (q (q (q (q (q (w 0x13ec27f8957097a 0x12fc24545a3915e 0x17ee46f839a8917 0x1134447827b0935) (w 0x13c41a584a30952 0x21a41d98cff09de 0x233c2d7832903ea 0x9ec1d785fa8c37)) (q (w 0x186c44e8463064a 0x19d433886c90dca 0xca40448193030e 0x21a42d786111a86) (w 0x38c3be80f903ea 0x162c2818934864b 0xc145ff84cd0d82 0x15ec1ee8ceb07ae))) (q (q (w 0x1354192875504ce 0xca4457853f05ca 0x13ea192c5af1a86 0x287c17f83e10366) (w 0x1b5226ac33d180e 0xe6c1f880550122 0x261c364848d091e 0xc1c55486730cea)) (q (w 0x42c220813d0192 0x288450e8417111e 0x28ac27d87a30946 0xc140d9892f0816) (w 0x1fa442988af07c2 0x7d443486111a86 0x2d2419280e30efa 0x1aec0004091875e)))) (q (q (q (w 0x115435686810d7e 0x337c27884af0952 0x1b94051839b0732 0x19d433886550d92) (w 0xf2a000c195030e 0x21f8c1a710e6 0xdc41ea889d0d4a 0xcf426a85350122)) (q (w 0x214c45688af075e 0x7d443486110c1e 0x231c071877d01f2 0xca43aa8b49064a) (w 0x303c5f74001919e 0x12dc5074091950a 0x1e43d18b73113a 0x189c60f82ea867b))) (q (q (w 0xcf436082a5099a 0x7d443488af0122 0xc9446380e30efa 0x233c2d783290a42) (w 0x2dcc0ca88348123 0x18ac29a831d02f6 0x93412d86c1054a 0x38c3be88af0122)) (q (w 0x14dc2d783290a42 0x7d44348325118e 0x2272048c755000a 0x404881b307e2) (w 0x2d2419288c7119e 0x5418640018eaa 0x2efc340810b0d76 0xc1c1a584550892))))) (q (q (q (w 0x1b941cd839909e2 0x1db433a86710d92 0xec4447880b0126 0x128c25a84ab0962) (w 0x69c1e5889d0f46 0x214c456818b0366 0x21a43088d430c1e 0x38c3be80f903ea)) (q (w 0x2465a48325118e 0x14f454e855d11ad 0x34ec351825504a2 0x1aec186801f000a) (w 0x1ad434086fb0e1a 0x13c41ba845308aa 0x1b941cd839919be 0x19d433886550d92))) (q (q (w 0x1a9444e8921032a 0x18b404885a30a6e 0x183c42988ad0002 0x21a430886051a86) (w 0x38c3be80f903ea 0x1d545a48325118e 0x19e43b680048003 0x6541d884f10dde)) (w 0x42268463113a 0x7d44348d430652 0x231c071877d01f2 0xcb49064a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,133048557821968),(1,2312447264809442618846977190068263),(2,46),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,1450038),(12,2535548817783202240660741470543901),(13,1094496220117393614),(18,8892371093803142553798),(27,1188999232510689289),(38,309514329630138465305336471574),(41,1094504467595583690),(54,1121520016569073824),(63,1139536064614637756),(64,8412728729038447386839),(70,1753174),(71,14362542103),(75,1040445877024596103),(77,13825605775),(78,9335146994218279608473),(81,111225787599529900205940815),(82,123709823770769),(101,8412728728488490205391),(102,1139544311555875029),(105,8117414157133615882380),(106,127001244287006),(113,133051175551031),(114,2973983),(117,111611974123661),(120,1026919683100868776),(121,1053962164874338334),(122,534854176828936409132123234440),(125,75264524628598618926473392),(126,72846340956976084891738246),(127,117570471175457090184601610),(129,1292559484488859662),(136,1072082975572320985181528924174),(137,76473745663674068514472104),(141,41377150551479012773752150068397547671),(159,10552654588641559904347),(160,8966171583096624423118),(164,12765628834200420605963),(166,3579082724901046706193),(167,139103053611165),(171,14631010459),(172,1026944424327389391),(175,827016490425324027076103684110),(176,100953275899579284265820174),(177,9335079445721897205920),(192,1085489020795486384),(204,85772108693537),(206,123155772473377),(219,874059421176295198406792937531),(220,123709555286161),(221,83569393745953),(222,91819019944070),(223,94018043199622),(224,98416089710726),(225,124804368777350),(227,1085495068646301872),(228,92918531571846),(229,95117554827398),(230,99515601338502),(233,264946977058585738679398121486),(237,896344759624742151614636867626),(240,2089335797133173826439968242941962),(242,255032272593907155633241767950),(243,76473561110659443088392348),(244,10847144912192706764806),(245,11275657350),(246,15436415143),(247,15436406918),(248,9298240005718076661856),(249,708169410360348741612343779360),(250,133054799429687),(251,1621361843598065703),(253,9187505493131415257245),(262,131957033476281),(269,8892398125847945208020),(270,11544125578),(271,15704883371),(272,136905574064281),(275,15827815375333176762400),(277,18112759891526742782501742838389424141),(278,1032515439619671655611281924127),(281,8855491120847081283680),(282,1067478468093370536),(283,139102986313901),(287,9298240006266356580493),(289,71032804635591001771688075),(290,10469826588),(303,12013871250),(306,76473745663674071132086487),(310,11585118260682304167978),(311,1884374),(312,11585073225236054728730),(313,47688366808428672603897123629693132814),(315,12081062034),(316,16241811602),(317,76171514204273961841918163),(319,896306371543924372040243961903),(320,517249969341432039186687935647780430217282),(321,133605830893749),(322,139102986346675),(324,8892357580805170086086),(328,121508719665298),(330,1089990971021205705),(335,2434136767347830231678982132613144),(336,1085496716772851885),(339,1121529912375025817),(344,1121528812595183789),(345,2957581),(351,1085492868750647441),(355,11585037196439035723823),(361,1139544860908757149),(367,1884218),(370,16980582641),(371,9335174031209676865697),(372,1121528814205796521),(378,75264635376620353927921863),(379,1026942225639629000),(389,32342160285473544417697806),(390,12027736550504451858438),(393,9298280542513911234761),(396,14161445043),(399,9187573055923462873301),(402,1090003608625668127),(403,8486479672687237652682),(408,8523368657784717566090),(419,1049431081818857606),(425,76473745663674069051441309),(426,12175328519691929477130),(438,8634067138824709456076),(441,8855419053355559501905),(443,596758131924656327539518218446),(445,117570471193471488694116358),(446,129206643695786),(450,1121514518809747640),(456,1094502817254269082),(459,4685546137609459657245335354990652),(494,1085494517279621265),(499,1080987069898670224),(500,932325396946477086),(501,9298276039463033012434),(503,972895731106570441),(514,1089992620221554834),(521,1026944424863801489),(528,12987016787981637378080),(532,106394327000140295627522080),(538,29319845736439718850330655),(545,68916704763853643288092819),(551,16643940406),(555,282280555275775397087943393298),(556,8412683683695116361863),(567,8892357587952867737753),(574,75264635291046463315312792),(575,9335174029561080512725),(576,34155991763778151293124625),(577,98967590600758),(578,2031858),(581,73148535509391543813988509),(585,8966104026902922125513),(588,626472622208501129055070486728),(601,122408351372412926619615298),(621,76473745663681218024734920),(622,1035913684591624253),(623,12987016787981636993041),(627,963137300016940955029874106391),(629,129758144315435),(633,9298280541963685331113),(641,16242262243),(643,15705358563),(644,16242229475),(645,136355885326525),(646,1062978718233100426),(647,11621863147636018077725),(648,10552240221733660123158),(649,8855486620551492485288),(651,1892581),(653,65288598914230625764524168),(655,9335174022963675136160),(656,136904701575337),(657,10551893412126692392977),(658,8523382168583667310797),(663,4908699685273573723696596567457823),(668,68917073743778261719703712),(669,8412728725739174199456),(670,13282196222757367775272),(680,1117024664621465800),(681,1117024664621465768),(682,1080992019110232232),(683,1117020816129196200),(684,1117024664621220008),(687,15705358442),(695,9298240006267967250602),(697,101166680875153),(705,277331515939597768003812868140),(706,307042076882487431396084695084),(712,1094495670428213395),(716,86441553765684210439553055),(717,15385071005063971299375),(718,76171219020335037466517712),(719,1135039063399170220),(727,1982694),(728,1080992561818869790),(729,1135030261869674529),(735,53199119357155448965939336),(738,940939013525403965817992208413),(742,1121529913650340019),(743,1121524407836917814),(751,98967590600762),(752,1121520012542247048),(758,9298276039463032750258),(761,118211594018951),(762,73450914556265487358607560),(763,1135043461982863577),(764,1117027414004367540),(766,1135043461982617780),(777,14352107383980324208694),(779,1121530463808970968),(796,9335079445721628868768),(797,16108011632),(802,9298240006262598221958),(803,8486466158039661658246),(804,14499438098204019736582),(805,14315123789751604543522),(807,9187505493132220924064),(808,15089887040847405711394),(809,9335079445721964486801),(810,3481969),(811,3514655),(812,3547451),(813,309519165923766794971811274812),(816,1094498968762245330),(817,3481873),(818,3514641),(819,3547409),(822,1139547611231649980),(824,3383583),(827,1121530462063755417),(828,3547423),(831,66497856833787026402869393),(832,14499591248083033849922),(833,309514329630174494103362068497),(834,990912324880752787),(837,3383599),(839,76171514199765411257778348),(840,3481903),(842,34155991687194967395319822),(843,1135043461982617785),(844,9298276025712023183453),(845,1292586425543950368),(846,91282459710525253729247246),(848,3416379),(849,14206428078128464511811598),(850,5301854223),(851,309519165923766777377276010522),(852,9187527986388124172342),(853,80273610948638),(855,14020088509750865256508),(856,1080977169931051089),(857,12416606363),(859,1035908187906162790),(860,15052993570294320398402),(864,1089996466230231208),(866,3023183),(868,3481935),(869,3514703),(871,16175112368),(872,8296332496021207130562548075782162),(873,98967925956720),(877,2842911),(879,2974049),(881,810742502202245148),(885,37783212016548400826384464),(886,1116972981198831736),(889,3579064710499651502097),(890,1884247),(894,1139544311153000629),(895,1121521666642018461),(896,3416427),(897,2974043),(903,72846340947973834312122568),(905,3121521),(906,98967925956662),(907,1013428677374484683),(910,1058459725644046478),(911,9298244509318241714379),(912,1121530463943221474),(913,106692315775975040330727453),(914,132506990543009),(915,264946977058590268120166260767),(917,13356005721448725102634),(918,11585118278274758623261),(919,12416606359),(922,8560329705974331457736),(926,139104597278881),(927,132503232192566),(931,113253321924623),(934,1135030266232520905),(944,684627416971264024),(945,9150666051479267508390),(950,10551893420373096783894),(963,8966090515553747280019),(964,9187505493132019638479),(969,29319808829438023770046493),(973,8855139796093801996316),(980,88517128732688),(986,1139547609419391129),(996,1135044011537260713),(997,1121528814205984976),(999,80273610948662),(1000,129758144512172),(1002,927821796849270862),(1003,76473745663672971553325268),(1004,15369650290),(1006,981883686357368922),(1007,1008886590141939808),(1008,7822338331537795268742),(1009,9003105606939157643476),(1010,132505983885488),(1011,133605831188693),(1013,133605831123122),(1015,24181431311140196295327758),(1016,1135006073687965820),(1021,1292595222710714416),(1022,34156139337730741036646417),(1023,1135026959375114270),(1024,1058460275534078091),(1026,614091710584585833374241325254),(1028,116009685147786),(1030,1026944420635943057),(1031,1121523863249158325),(1068,16644276252),(1079,1121528813870317752),(1080,66497856833787026402918545),(1082,14631002247),(1083,16644882462),(1085,50031403196443),(1087,2031830),(1088,66498483964537087903039633),(1091,65289927079803932852248712),(1098,1008905284121591904),(1107,9187573055923462799541),(1109,1117012562408628251),(1114,16913318012),(1115,1008927827197239452),(1116,1080977166776803358),(1117,100953939941839588544659470),(1118,2031846),(1129,1094495120471548102),(1130,1008885488952279089),(1132,12322934001327489499206),(1133,125359158403281),(1134,113813011112078),(1136,11142049619144025038865),(1137,94017909022854),(1138,9187564043225576104141),(1139,1008859099196284955),(1140,1094503917638443206),(1141,1026940026482163865),(1142,8265069165717538734161),(1143,279803768724178316658479456278),(1144,8855473062466563088465),(1145,1080943081916342302),(1146,1058466873409683663),(1147,1062960574143217718),(1148,972895730972352647),(1149,1026940026280878283),(1150,8412692695292820635790),(1151,1139544862318485724),(1152,1026937277300465809),(1153,8412670174545636294795),(1154,123709823385753),(1156,309519165923712734181814820878),(1157,55617266144289887205113992),(1159,12802549347244810297376),(1160,10551947470165694996494),(1161,1013428126947156118),(1162,601708682971479263127449272524),(1163,11142315338119512449038),(1164,109962371203209),(1165,118211527385238),(1166,596757225119548087985425981574),(1167,15436873824),(1168,10551974489564368805902),(1169,12416606354),(1170,1139543212648366288),(1171,8523422700980246069390),(1172,136355146301483),(1173,1121523864993988761),(1174,1139547611231568050),(1175,8855450584058294812829),(1176,37782916796570231252451357),(1177,1085491219751624864),(1178,1121528813870399656),(1179,103914385932318),(1180,3514721),(1181,1085491219751575712),(1182,24181431311148993462222862),(1183,1026944424931295389),(1184,3383643),(1185,2892123),(1187,2580767),(1188,707150362641645626),(1189,309519165923766794971609792538),(1190,1134987379708313724),(1191,539769061058762446553242501160),(1192,8412728729038447321295),(1193,9335079445721628926112),(1194,1040449725382910154),(1195,1139536065151606984),(1196,626467483757186866425871523994),(1199,2028404386284037923462673126735878),(1200,16644685902),(1201,1116991675178483832),(1202,1753118),(1203,3547439),(1204,1139536064883155144),(1205,8671005660219421343883),(1206,3416445),(1207,14315123807345938333762),(1208,16980418748),(1209,15101272217),(1210,16643448862),(1211,2031646),(1212,1139547611231617208),(1213,16309330098),(1214,16644833376),(1215,1139547611231699122),(1216,1094504467595583658),(1217,3383631),(1218,2892111),(1219,3416411),(1220,777458686794466667999950790679),(1221,968388282987126926),(1222,1139547611231748312),(1223,2744607),(1224,24181431293125797785845777),(1225,9335174031210683146397),(1226,1139543210634641553),(1227,9335151511563212128460),(1228,936862535235272838),(1230,23879015370781403396653070),(1231,990912328639307915),(1232,1040449725315375251),(1233,66196252509633430609363084),(1235,14508844000472858901004302),(1236,70730683838633239379574991),(1237,132505111175335),(1238,264946977058585753522872246294),(1239,106394327000142494650777632),(1240,1135030266030686301),(1241,129206173802669),(1242,1135039063399211180),(1243,1080987070167130256),(1244,3383659),(1245,1040445877024571527),(1246,94905289007684416478355482),(1247,6494024117452704669832),(1248,34156139382775536758947882),(1249,8080646800016091431062),(1250,1035947767102824487),(1252,1135039612953878697),(1253,70730683825120790760251596),(1254,1080943079298834479),(1255,11142315338119445266446),(1256,13355924648408021327914),(1257,455612715245090992391564951686),(1258,936862532081139847),(1259,9298167940976341516444),(1260,136347495784491),(1261,1085492868750647503),(1262,1058466322848465038),(1263,129207784038539),(1265,1139543212648317098),(1266,3481963),(1267,32644945066126123295170586),(1268,264948790484262719457119920175),(1269,139102986403949),(1270,1085497268072218825),(1271,1085491220020134095),(1272,1058466323049865370),(1273,941365025686413327),(1274,14020088508102268911676),(1275,73450656270314461604733078),(1276,1013428127551529110),(1277,68917073721254765286482070),(1278,1094495120404332698),(1279,13577366650333239574576),(1280,1040449725315760270),(1281,8412683688093565944007),(1282,85222352937094),(1283,118211594215559),(1284,1026942225639637192),(1285,8412710711340798976150),(1286,968388282987135177),(1287,279803768724178321057532600345),(1288,74962293209726508034818248),(1289,8412728729038313152669),(1290,1026944424662982860),(1291,968389382498336903),(1292,1121521666642092236),(1293,124806650757288),(1296,1026944424931451080),(1297,874060931337305936670510252112),(1298,9187577558973267247304),(1299,1032515441575152628765896966170),(1300,6383294111765882896523),(1302,1085492869623087313),(1303,123709555318944),(1304,123709823721632),(1305,139104060383445),(1306,977398780709625990),(1307,3023201),(1308,1094495120471548054),(1309,8634058125577939419334),(1310,10551893412126692425745),(1311,1058466322915647686),(1312,15771033630),(1314,136905573990569),(1315,118211594494102),(1316,79168461332495),(1317,1094503917571096746),(1318,8855491110951476633678),(1319,9298212975316300472413),(1320,120410617782426),(1321,1026919682631073959),(1322,27808651491856696322809878),(1323,123709823754385),(1324,127007620407462),(1325,1292566082363932698),(1326,1121520016703504534),(1327,139104597278893),(1328,9150634522432981614804),(1329,132506990731433),(1331,13356005721448725102666),(1332,109412682498185),(1333,1121528813870252208),(1334,10551947470165694996502),(1336,12986944727638752886807),(1337,1026944424662892697),(1340,9150566931049000927325),(1341,1292586425275514912),(1342,29319698112917294823981070),(1343,14020088505352482938909),(1344,10551803340134145040406),(1345,9150566911255912357917),(1346,515043509127709532471063355532),(1347,1040449725517127830),(1348,12765709902292852490266),(1349,114363102093451),(1351,29319845736440270149648410),(1352,1139539913509396685),(1353,1121529913046376658),(1355,1589814654229102662),(1356,29319698112943136233275424),(1357,29319698112917294823981078),(1358,13577312604388730871887),(1359,309519165923820841466545766479),(1360,9298244509318241714380),(1361,8412683685340961161351),(1362,55616491349509745386070151),(1363,1040450275608510671),(1364,10551785325185745502233),(1365,134156727894201),(1366,8412728726288929980573),(1368,1121529913046393045),(1369,1013428677374058641),(1370,1139547611231781084),(1371,1945623766286172220),(1372,5111761502066994175337067939487770),(1373,118761685926023),(1374,114363102478471),(1375,128646484713515),(1376,10470252679),(1377,12685041810),(1378,9298244509318174679241),(1379,1085485721589465289),(1380,8486475169637500305608),(1381,9150494881151275843638),(1382,616567892894588977933727752392),(1383,1121520017039089872),(1384,129758143275051),(1385,1884190),(1386,94904624852840169098043423),(1387,1418702609883824188),(1388,123709823778973),(1389,1139544861244621016),(1390,8412701700842472407194),(1391,1058460275534569670),(1392,1121529913448792245),(1393,1121523315976634537),(1394,8671005660219488985293),(1395,4929207435027467398317500863725768),(1396,1139540463198052540),(1398,1058466873409683661),(1399,9335137998015148269772),(1400,1094495120471548039),(1401,623997044324487280414646984908),(1403,29319845686895725909377038),(1405,623996742166823858302160109778),(1406,1121530461929537689),(1408,72543851153076505290539169),(1409,11879637135),(1410,37783101309053563100954672),(1412,8707921672962785788108),(1413,1139544312227045589),(1415,5838848023),(1416,9335151508814030446797),(1417,5030639291899669258963435803705515),(1418,123709823779005),(1420,4612172457219889520669),(1421,9187573055923462799573),(1422,8966158070098450620623),(1423,104576695564619044209549341),(1424,1026919682966642856),(1425,130306826453197),(1428,1044962122311327951),(1429,123708816728209),(1431,24181431311140196295327761),(1432,34155069322960886986653713),(1433,1058466323519676623),(1434,1715904447336759322),(1435,9187573047126564462797),(1438,53329938096153),(1439,8412710711340798935190),(1440,1049464069583937707),(1441,309520072064724675183499501597),(1442,4612208486017445355549),(1443,123709823844509),(1444,1982494),(1445,9298240006267967611082),(1446,76171292834334579537576138),(1449,91819019985034),(1450,76473450479738995181469900),(1451,1085495067504197648),(1452,1035926881885814886),(1453,9150666051479267909830),(1454,133605831155925),(1455,1878069771875745852),(1456,13577366650333239771216),(1457,1139547611231772903),(1458,136904768684193),(1459,136903225057464),(1460,15435980854),(1461,120960977551387),(1462,1022604971449958754996294475818),(1464,702614871807893535),(1466,118207567044691),(1468,12765709898993713274909),(1469,1139543212648267957),(1470,1094503917571219669),(1471,544757697290793403921059741836),(1472,1080943078694838302),(1473,9187573052624927908041),(1474,698140964632444958),(1475,1062978719844114637),(1476,139104060407965),(1477,53329938096145),(1480,1139536064882999453),(1481,1085495067505270953),(1482,70427898814747242860322966),(1483,8929206035155875692742),(1484,8929264583050610270409),(1485,1085494518957662409),(1487,1094492921112461491),(1488,1058459725174284427),(1490,9335137998014275797193),(1491,132506990485680),(1492,1121530463204958380),(1493,1058466873409249419),(1494,1085496717980950733),(1495,1121523315305160857),(1496,1026924630164873355),(1498,62871706699349633019265160),(1499,1085470876638642321),(1500,1094495120404078731),(1502,37783211944482009621430304),(1503,120960977551507),(1504,1589821252104241226),(1505,12684976266),(1506,8966104026352293486731),(1507,29319845736440270149992480),(1508,133605831139541),(1509,1884275),(1510,127008761258150),(1511,1135043461982617789),(1512,73450951463264434129682638),(1513,1040450275608019079),(1514,29319845686869884500394006),(1515,601709589223104097533208133833),(1516,8929215044004330766538),(1517,37783101309046414865981457),(1518,810742502202212376),(1519,8892357587952868188320),(1520,702614872076328991),(1521,927840490828922958),(1522,981870484633411611),(1528,1026942225773822109),(1529,127558852821160),(1530,139104597401773),(1531,62871485144761566481203340),(1533,1085496717980852429),(1535,1121521666105204940),(1537,8560329705974532849870),(1538,1121521666105114777),(1540,623997044361412295409798979800),(1541,29319845682366284873023505),(1542,103915124400182),(1543,70427603630808318149271692),(1544,76473229087281614337671356),(1545,136904768684185),(1546,118211594223783),(1547,1067478470241165512),(1549,3579078221848289452046),(1550,932325396946477110),(1552,1139539913106366621),(1553,8265069139324829949967),(1554,12322934001327489499150),(1555,601709892008019875145216278732),(1556,1139547611231748280),(1557,7674777865008324853814),(1558,76473745663678469782593736),(1559,113808983597131),(1560,8265123242997524987979),(1561,8412701696994047139994),(1562,1035908187906162743),(1563,114363102224523),(1564,1058470171206344843),(1565,1288112508703596558),(1567,11275657359),(1568,101716369547318),(1569,85768014356507),(1572,1026942225236975816),(1574,34156139369260888915304480),(1575,9187564043226314367183),(1577,8523422699330979070151),(1578,1080977166776803382),(1579,1058466322915647630),(1581,968388282986668167),(1582,9335079442422691332250),(1583,8966144560948835467414),(1584,1360178899908419598),(1585,972895730300936330),(1586,990912328437547147),(1587,8265082710607321956496),(1588,98416425255046),(1589,133605831098514),(1590,14020088509751536091181),(1591,133605830647955),(1592,1094498968963571890),(1593,1094498968963571893),(1594,1094498968963571858),(1595,127008761233542),(1596,129207784521866),(1597,1040455773166624934),(1598,8412701699742960402574),(1599,8523422700980582056135),(1600,1040455773166624902),(1601,125908511481958),(1602,1085492316847087784),(1603,1044962121573064870),(1604,128107534688406),(1605,127008760782983),(1606,1040450275608436886),(1607,1035951066040360999),(1608,1121528813870399654),(1609,8412728729037776216221),(1610,68917073748281311054004381),(1611,1121528814205796553),(1612,1139547611231772898),(1613,129207784546474),(1614,279798327746243231345021263889),(1615,123155504037921),(1616,113259361722383),(1618,62871706577752443885592712),(1619,12987070831177165439005),(1620,14631485530),(1621,1121530461661241528),(1622,225322920576877649162462814222),(1624,98967590600734),(1625,9298276039463032791218),(1626,1094503917571063974),(1627,1094503917638443174),(1628,995415378779332754),(1629,65289410570967669760229511),(1631,1116991675178483767),(1632,8892375604000980631728),(1633,12322906976431257542670),(1634,8301958174457740894356),(1635,73450730012249808406995078),(1638,1139547611231781052),(1639,75264672270106852683555023),(1640,1139544862251368629),(1643,972895731106119826),(1644,1026944424327389329),(1645,1080981022584717456),(1647,12987016787981905813536),(1648,1094498969366208720),(1649,65289410570967669760229521),(1650,7969898747490334834833),(1651,12416549017),(1652,9298244509318174744777),(1653,1121528814205984944),(1655,111610900471954),(1657,8892357587952868196564),(1658,942110),(1659,136905506881717),(1660,225322920576877649162462814225),(1662,12765628834750780792858),(1663,12322861933837510909966),(1664,16175144990),(1666,2842927),(1667,1117024664621359272),(1668,13355929156955920621615),(1669,16644784218),(1670,1094503917571219657),(1671,9298212923638247186507),(1672,8597218685024632193230),(1673,4564077006535383658608659358941318),(1674,9150666051479267770541),(1675,240187872860692005465337618449),(1676,65894353330339971014918343),(1677,103915124400158),(1678,1085491218744606873),(1679,12081062027),(1681,1044962122311016615),(1682,9298276039463033086162),(1683,136901614207006),(1684,9335174025712857014461),(1685,15436824666),(1686,113253590360079),(1687,72544182901655031775617067),(1688,896308694488260742),(1689,1094495120404390089),(1690,8412692696392130568246),(1691,7969961829223145488518),(1692,1139547057851531384),(1693,23878056036510077672480790),(1694,41875225666782005104206695762565955729),(1695,15436791862),(1696,9150666051479267508358),(1698,16711983320),(1699,91282533492991351870316558),(1700,109412398870107956040917039),(1701,10551749296938616569873),(1702,86441553675605619815735313),(1704,264946673646399610962649014289),(1705,222109000056931),(1706,94909975115782900746747951),(1707,106390084321065885076029457),(1708,1058466873409659027),(1709,1058466322915647623),(1710,1080992560945946667),(1711,1121530463808970936),(1712,16913465468),(1713,72846304049984285953097870),(1714,623994319296972082435108093966),(1715,1085496716705767594),(1716,1013428677307007121),(1718,7708172341677700124820318760296474),(1719,75264598474125008059506897),(1722,10551974491763392094230),(1723,18136064199188363872485390),(1724,1925150),(1725,8412728726838752960665),(1726,2031674),(1727,12765561280206010277919),(1728,127006881423399),(1729,8670956114573656211590),(1731,309514329630138465305269288977),(1733,16644964464),(1734,15436283928),(1735,85772108308513),(1737,11142342353119535570958),(1738,9298240005716868702286),(1742,1135026961186545691),(1743,981888633891168346),(1746,76171182131337843545833642),(1747,75264487757631218289139880),(1748,596757829619378413292138127536),(1749,72846414748459278966317201),(1752,86446239531406310368337942),(1753,9150593986187239162008),(1756,1067474072664383642),(1757,8523368657784717525126),(1759,1040450275608486038),(1760,86446239810629487265308694),(1761,69823878775441777262977166),(1763,8117414155484147122321),(1764,71637488870292356540752070),(1765,119310837670039),(1766,68915560912578892004532363),(1767,981870484566302747),(1768,515045322516402917370663878790),(1770,86446239585456102966550550),(1771,8670987639219748421766),(1772,279806791223248854758038175773),(1774,1134992876326101017),(1775,8264843959342521901081),(1776,8264992619920727711840),(1777,10551803339584254976022),(1778,8412728721890614706329),(1780,8486484144393913065499),(1782,9150233644879191466009),(1784,1094495670428688586),(1786,11585118260681968443421),(1789,86446682307337513307734038),(1790,18943669410329915909079727572120764447),(1791,770200758566076550),(1792,8412701696994047139979),(1793,55616380669045303061651592),(1794,1139544310817661106),(1795,56825306493165181198278796),(1796,1139531116342124698),(1797,62871558931738411075223692),(1801,936862535571259531),(1802,5050921702712394336472547949453512),(1803,8080642289268698595479),(1804,8634067138824709456011),(1805,16175112400),(1806,8117553796213143863435),(1807,68917073739274662092333259),(1808,13355924648406880313391),(1809,76472970819354333479035079),(1811,94909310618605151255388186),(1812,9298280541963685781730),(1815,616566683415326501548989210824),(1816,972895731106586825),(1817,16644915306),(1819,118761685377159),(1822,9297807599670978142223),(1823,1085496717645291693),(1824,27808651527885493341773846),(1826,7181131819),(1828,309517351981630540618521722909),(1831,15436726350),(1833,15436218384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2261233 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95c2978d811a75 0x1b241cd83071016 0xed40c981870cea 0x231c00080a10112) (w 0x7d443485af064a 0x38c3be8b4901f2 0xd3c10c893c8003 0x24604a83aa803f)) (q (w 0x2f7c071c18109fd 0x1034216845682f7 0x13bc1bc85a883eb 0xc761db86e50e22) (w 0x2a2192c0930735 0xdfc1f04329877e 0xde66448554867b 0x61a1e5c13b0309))) (q (q (w 0xfc604381038206 0x102e3b683b114f5 0x29aa216c5ef0c2d 0x209a229c7cb0476) (w 0x236c09b44558002 0x236c06344af82ea 0x2dc0be44b5825e 0x58e2698162899b)) (q (w 0x31a26ac4750371 0x61a092c175024a 0x7442ac452f8cf2 0x92c0f1895e8a6f) (w 0x94c350869115aa 0x35443398675049e 0x15ee10c80871a9a 0xe6a024c3450091)))) (q (q (q (w 0xec42d1c4f1130a 0x17ee12b88e08bdf 0x190230dc6c50731 0x19362f886270516) (w 0x1ee2334c6db0921 0x19ae3a588991aa2 0x88e11482230571 0x1fba114c93b0c71)) (q (w 0x126c62e834b0272 0x52c33489108c73 0x13dc1d783988cdf 0x74c33a84a30d92) (w 0xb7a0e9c34f030a 0x1444419467b9a8e 0xdfc58445119baa 0x8c4321467d8ada))) (q (q (w 0x1a262ca89e31c7e 0x14aa34fc4a309dd 0x16ea356c735066a 0x134444046b587a2) (w 0x347449f846e8d7b 0x1b1625484ec8d7f 0x16f236ac34f0299 0xf5c06346d78a86)) (q (w 0x184441146d980f6 0xa2c40746f190f2 0x1be61528ae08def 0x8aa384cc0512f1) (w 0x29c0fe8333081e 0x137c34a85a909de 0x19941df831d0652 0x1a2c38886931272))))) (q (q (q (q (w 0x314a0fec2570492 0x24041d483ab06ae 0xc761df84ee8457 0x199620984d512ad) (w 0xc12247c4ab091d 0x6cc52b81411462 0x69435f468b814a 0x125406f8402834b)) (q (w 0xd3c2484695882e 0x1c2e51084fa8d7f 0x232386c3810749 0x4e455c47358c12) (w 0x13042618add0a0a 0x128c40f82fb0fce 0x1d040ee8d928983 0x1304182890114b2))) (q (q (w 0x209427786ef12ce 0x206c1c383af0946 0x21fa260c81f12a2 0x209c26082891636) (w 0xeb404188db0e6a 0x1eb2260c81f074a 0x1d0448084c316e2 0x207c4a8881b1716)) (q (w 0x3dc0c387ac8eab 0x1e5604184490efb 0x236c3ca84c10fe5 0x1d5427786ef0cf2) (w 0x254440d84a3075a 0x20441d283af103e 0x13061d6805f093e 0x128452c840116a5)))) (q (q (q (w 0x108c480440195ba 0x70c06e80990baa 0x145c200849518ee 0x2b0224ac3a5075a) (w 0x12540158a5917e2 0x145c1d283ad0802 0x92c69789cc8803 0x184404644958492)) (q (w 0x17c26089fd0eab 0x123a200c3ad0802 0xf64510448f8286 0x13c433186e88983) (w 0xcdc17b4663814e 0x13fa3cac3a90756 0x33bc24e47a388ea 0x4a402247c38936))) (q (q (w 0xeac10080af0042 0x13fc31583490a62 0x8623985450622 0x37d2022c3fb0b5d) (w 0x1fec0c240af928e 0x90a094c087077e 0x186c2d4424386c6 0x186e1bf8bb48b5f)) (q (w 0x338a342c0d70d09 0x24bc1f047e98342 0x15262a4834887c3 0x4b409883451411) (w 0x2ee05d84cc868b 0x269a266c0930739 0x6b406347ed810e 0x2284612886c8feb)))))) (q (q (q (q (q (w 0x127c4eb84a08ff3 0x60646d81808ff7 0x1ef444b81950eed 0x2cac0d4864e8eef) (w 0x1064203464f927e 0x201e45c86ea9007 0x1332405c7ff0f71 0x226a407c76d131e)) (q (w 0xcf2358c6b111da 0x23c45ea433d867e 0x10bc1cd48178f7a 0x209e25486d4885f) (w 0x1d2c46a8c9f0fd9 0x20c625484348e97 0x75e0eb8d6f08a5 0x2ab241bc3b50735))) (q (q (w 0xeaa41fc623199e 0x1ee2429c3ad06fe 0x21a644d88d5134e 0x1a3a057c0af1501) (w 0xfcc62e468f8a9a 0x146411a487385f6 0x14660488998846b 0x21e613082a905d5)) (q (w 0x1742000c60b0001 0xf1c010487d8bc6 0x21e60d688788043 0x2c4235ec1a90d79) (w 0x267c70c43018602 0x223e4cf8e1c9103 0x38ba44ec4ad1c91 0xbe422c48a985f6)))) (q (q (q (w 0x606367818088b3 0x1672439c30310e5 0xbec70a459d9c36 0x22be0cb8c0a915b) (w 0x1462070c0e10889 0x11dc08d4519800e 0xf8617d83e08237 0x18e2094c2570251)) (q (w 0xbf422c463992d2 0xc0e18188ac88b3 0xdda070c0d901c1 0xbfc1f04377879a) (w 0xe5e254839687c3 0x22b615482a30015 0x3332463c9390841 0x316a466c641071a))) (q (q (w 0x370c63148cf9202 0x31ec645831b000e 0x305c1d448d79902 0x172c22048df91ba) (w 0x23b62e58aa691c3 0x16ea483c2c318d9 0xb2c37e45978b2e 0x6cc71e87c68597)) (q (w 0x22c3a946fd9142 0x24362bc89308ea7 0x24be02f806315b9 0xbd2498c72f0ba9) (w 0x377c3b842f58bca 0x1b6c0c2493b9b1e 0x2d042da46db891a 0x326c2c4867d0b76))))) (q (q (q (q (w 0x1dbc07c8818927b 0x55c02c817c928b 0x6b4023415782b6 0x111a099c1330262) (w 0x6b61908533005e 0x1afa223c90f0919 0x3842ed46bf8296 0x347c10e40e187fe)) (q (w 0x256e02f815a921f 0x210c462834f0cdd 0x257643687c71126 0x232c3fc8d0f1125) (w 0x24f45aa47f990da 0x1b7e36f8cde92bf 0x2ad24cdc41f0bf9 0x1324cfc66d047a))) (q (q (w 0x24a44e849a581f2 0x271e0838e02934f 0x1ee2443c8eb110d 0x34e432049cd9846) (w 0xfb45bc49d791a2 0xb7c6a6800493c3 0x278e6af82671ca6 0x11020abc15702ed)) (q (w 0xec46ca4a099c46 0x128250ec5ab0b4e 0x15d2202c49f080a 0x380211ac56d046a) (w 0x684534456d86ca 0x2ffa060c0c30182 0x1945ec85710b1a 0xda424d849f082a)))) (q (q (q (w 0x190c5e18570882b 0x131420a835d0b1a 0x287e6028c12882b 0x1c3e20e88db0e1d) (w 0x11e43da82af0225 0xda45e242af85fa 0x155406e825e85fb 0xfdc21186290baa)) (q (w 0x2fc428283050ff6 0x97e1b18b4b0a2a 0xfec4fe8dff0889 0x2b942b88abd186e) (w 0x141412f838d070e 0xaba12fc3631696 0xbe445b87091326 0x14561d8883c855f))) (q (q (w 0x1ed62828ae30469 0x1c82174c58905d1 0x70c2ed47fb8bce 0x111424e8c6901ae) (w 0x37c41fd8abb06d2 0x8d63fd8234916f 0x264e1ae8bff1179 0x9ac6388507116e)) (q (w 0x37c424e8139056e 0x2bc2515c3fb114a 0x3640e088bd17fe 0x27f462f8a5106d2) (w 0x141c13582b70272 0x18cc2ee85d10baa 0x22941fd8a2b0946 0x1112515c96d0d42))))))) (q (q (q (q (q (q (w 0x2b1a518cabb170a 0x290e18789db1c26 0x7ee0fd83db0c9d 0x18d21edc0390b7d) (w 0xf7c1f0464f966a 0x2cac29d8a1519b2 0x2cac1e7853a87c3 0x384c4aa43e187c2)) (q (w 0xc6c553841702b2 0xeac1c08a0294cb 0x280e3dd81590752 0x118c3de8a650661) (w 0x6c3d689770c1e 0x280a532c7bb1442 0x312455348a99152 0x28041d583c711b6))) (q (q (w 0x1eec45488770636 0xf1c2308bd690ef 0x21dc6bc8a6505f2 0x118448a8ad290ef) (w 0x6c51084bb0972 0x21de4b287bb10ee 0x188c00d88ed189d 0x34044b289770e1e)) (q (w 0x21dc3dd8a210f76 0x4ba3ddcad31692 0x42146c135051a 0x310c3c64877840e) (w 0x2f946e7413d827a 0x16562ca89ec9153 0x2912476c54512ad 0x11dc43749ed8bc6)))) (q (q (q (w 0x1b5e13186d69407 0x2062532c3070649 0x27b4089487b90f6 0xeac0318dba94d3) (w 0x6a537c8f912aa 0x246634a7593fa 0x1d0c722889c94ef 0x33ac1c48a6a913b)) (q (w 0x1754359862694f7 0x2b742f283f71666 0xf261b183c913b6 0x37d412482991035) (w 0x19cc33a86a10d22 0x1ee412b80870796 0x674450889b0f2e 0x329c4654a8d8142))) (q (q (w 0x29f433883bf0dca 0x2a56043813b0796 0x1f043fe8d790b61 0x28454a8b810f8e) (w 0x61c273865e952b 0x19e4027806f0492 0x15fc3318a7d12ce 0x1ff404386ef0b02)) (q (w 0x1e3c3c284df04ae 0x1e843cd87830f4e 0x2840ce8a8d152a 0xee41968582809f) (w 0x13bc10a88510822 0xae418e8a7f0c66 0x4ec16284b7137a 0x1b94339896d0d42))))) (q (q (q (q (w 0x85604383cb0ce2 0x88c258832f0b09 0x4a418e85ab122e 0x215c46583bf04ae) (w 0x195434886e5042a 0x19cc33a86710d42 0x856043813b0796 0xefc5828d790f7d)) (q (w 0x1f1c3e082c5096e 0x85605082151702 0xdc00e837b0cb9 0x9240c381850652) (w 0x259c33c86670222 0x14f200ec08704ae 0x7dc0fe81c5048a 0x186419784b30df6))) (q (q (w 0x1bbc38d831d0b56 0x1e1412b8087003a 0x1e0c3d3878f0f32 0x13c10a87a10f36) (w 0x76050819d151a 0x27b46a2828b0225 0x111201bc66d12f2 0x2f32027c3f508be)) (q (w 0x141418a8d0d18c6 0x1fac5ae8d368143 0x255400d411187ea 0x190c2628381038b) (w 0x272c00d41fd8b26 0x8541fd8c14842b 0x26ac50d85eb0c82 0x15045cd85950a62)))) (q (q (q (w 0x7f41828aef062a 0x24f203fc97100fe 0x272464241fd975a 0x88e5558626842b) (w 0x1262122cad70571 0xfec2f9428b95d2 0xcb626a8a208653 0x2d5201bc99f006d)) (q (w 0x24d2197c587170e 0x10466488ceb03fe 0x1c244bc8a1908f9 0x81c5ac447d8bc6) (w 0x325c6608aa10b16 0x229417d8a2d05f2 0x152c31185e70c56 0xd1a189c4730626))) (q (q (w 0x34341824347841e 0xe1c24d449996fa 0x34cc1fd83e318ce 0xc2e254830a87c7) (w 0x24ca248c14b0921 0x12c62a985570686 0x2af2273c5e31199 0xd6463c453d8702)) (q (w 0x14f61c3853c8a83 0x5e22a9c02913a9 0x90603e8241071a 0x155e1b38c370ae1) (w 0x15fe06d80d713e1 0xd6c0398c3700d5 0x1c2a039c0951516 0x35ec27d44d589aa)))))) (q (q (q (q (q (w 0x34a45d4458389fa 0x190452f85070b0b 0x178c26787d70602 0x1752180ca1908da) (w 0x31aa267cac30a16 0x1ac2285cc77087e 0x9222cac3af159e 0x7de12b85ab03ee)) (q (w 0xc1419a88e11735 0x26341828b831542 0x29ec5ff8b1b0c2e 0x3242124c53f0d9e) (w 0x97430cca531436 0x21bc4538d45040e 0x141437c82148cbb 0x14fc28b870f09b6))) (q (q (w 0x92432e846708ba 0x1844046860b08aa 0x145c691852c8a2f 0x182c22a82490a7e) (w 0xb2a28bc611011a 0xb6c4b1807f083a 0x71203fc26304ba 0x25f20e2c8db17e2)) (q (w 0x37c45ef8d0b0d06 0x35542b2834b038a 0x245c34686a10e02 0x2b143ab82e3010e) (w 0x23403f8d6104ce 0x93445887c50c22 0x1422688c30a02 0x115428285171252)))) (q (q (q (w 0x166a03fc6050c16 0x245c31f868d0aee 0x1d5c4b180870bd6 0x98c12e8d39000a) (w 0x14043e2824d04ce 0x182c22a85051186 0x342a0e2c6050a2e 0x2fc4171c97d1a2e)) (q (w 0x24543a6452d927e 0x14b417c82fb19d2 0x182c22a8611011a 0x1a343508d551162) (w 0x230c3e28087122e 0xb8a296c5170c0a 0xd2c2968b471be2 0x1a843808d550aca))) (q (q (w 0x1d5c04389170d1a 0x714002892904ce 0x140428288c300fe 0x182c22a8611011a) (w 0x93430285170f8a 0x65c5ef897c80ff 0x22c4308808d0316 0x2f2418241c58c0a)) (q (w 0x22c410989291936 0x31cc68542e39736 0x1d5c4b181c519f2 0xb8c133826304ba) (w 0x182c22a8611011a 0x93430285170f8a 0x3492171c00500fe 0x6b2296c3fb12d2))))) (q (q (q (q (w 0x235c64083f5083a 0x1154171852d0036 0x181428b88b10c16 0x1844046807f1736) (w 0x190c5318d3880ff 0x22c406683050b26 0x2b0c2e941ad9736 0x6ac4be42e3979e)) (q (w 0x62c36d869914f2 0x14b66b08d0b0c0a 0x14b417589231965 0xfac1f683ff05c6) (w 0x1154308808d1792 0x342c0a5807f0c16 0x21ac3e280050126 0x2340d685170c0a))) (q (q (w 0x145c30584550c22 0xbc55141ad8c0a 0xb8e63d8c81187e 0xb8a1f5c8530609) (w 0x22c40d68b290a86 0x184404686050a2e 0x31d4637849c835b 0x184404681ad07f6)) (q (w 0x16e20d6c60b08aa 0xdb429388fb1646 0x268451c844b0282 0x126c24e850501ae) (w 0x2c8c2dd452d87f6 0x126c0a0836d11f6 0x25f464f8a9a8283 0x154c6b183af07a2)))) (q (q (q (w 0x113407b81090282 0x17cc1908af10896 0x220409c852d0dda 0x184404683fb093a) (w 0x141430288b10f8a 0x2f520a0c60b08aa 0x25f464f8a330d32 0xf341e885ad11d6)) (q (w 0x2341d783c313b6 0x181445887c50c22 0x182c22a85051b52 0x6b40a08d0b0296) (w 0x181428b87c500fe 0x16e2296c611011a 0x327a2a1c3a51b92 0xf0c1e88a9b11d6))) (q (q (w 0x71c4be8543075e 0x2a9c07b844d0a5a 0x1844046831b150e 0x182c22a85051162) (w 0x6b40a08d0b0296 0x181428b87c500fe 0x14b60e28b2e838f 0x1dfc0ca80f91535)) (q (w 0x234302844d08be 0x36456145438c22 0x1a642f48e050c82 0x110422283070e4e) (w 0xafc1ef897d0a86 0x2341d7852d0eae 0x1f140a588b10c22 0x230c0e3886b069e)))))))) (q (q (q (q (q (q (q (w 0x181430584550a0a 0x1fc0d681411a16 0x1fc2de452d8a2e 0x52c35281888a87) (w 0x1fc0d681411a16 0x166e30285170f8a 0x19cc38089d913a1 0x149c22580f70b36)) (q (w 0x71c435852d0a86 0x230c2808611011a 0x181430584550a0a 0x1fc0d681411a16) (w 0x14044d341c78a2e 0x182c22a85051186 0x6b40a08d0b0c0a 0x27a2296c51700fe))) (q (q (w 0x1b5c43589d70952 0x144be8dab057e 0x62c0e28bdf0eae 0x230c28088b10f8a) (w 0x50468586050a0a 0xfd41f6851700fe 0x71c2e58611011a 0x7160d6860b08aa)) (q (w 0x1afc36e89e50a59 0x181428288c30f8a 0x1fc0d681411a16 0x11540e383ed0a2e) (w 0x20c337452d8c16 0x276c14483ab0696 0x714296886b0636 0x342c0e383ed07ea)))) (q (q (q (w 0x184404681ad0282 0x22c43e2860b08aa 0x50603f86050a2e 0x29bc4d48d0d05ed) (w 0x6b600d831b074a 0x6b44ed88db1639 0x1fc0c041c58036 0x149c2de41c78282)) (q (w 0x1fc0e388d30cc2 0x22c40a081c507f6 0x184404686050a2e 0x2f520e3c60b08aa) (w 0x25f407b88590276 0x34cc2608a0b17e2 0x128c3e281c7075e 0x22c40a081c507f6))) (q (q (w 0x184404686050a2e 0x21620e3c60b08aa 0x2fc44be852d8322 0x18440468d330982) (w 0x1814458860b08aa 0x1d5c1ee8bf08983 0x25f40c881970f4a 0x71c0c584c102f6)) (q (w 0x22c403f8141038a 0x23430285170f8a 0x1fe30584550c22 0x50630781910f79) (w 0x16f435b823b10ed 0x198428382fd192e 0x119c311828f15e2 0x22945f8854b070a))))) (q (q (q (q (w 0x118c27f417b87f6 0x183c0c58141112e 0x71e45e8611011a 0x229451084bd0625) (w 0xbec5d284e2851f 0x17c0aa431385f2 0x2b2462b89f10afe 0x1984283828f0626)) (q (w 0xa3e0bd83fb1472 0x1374189ca2b0dcd 0x225c45f84ed07bb 0xa3c226846304ca) (w 0x22940bd879d038e 0x128c03f88bd0c1e 0x182c22a8611011a 0x2b241e4850682f7))) (q (q (w 0x5ec46d8d330cc2 0x1154308808d07f6 0x22f430788a50c16 0x24c4313417b80fe) (w 0x282c4ed85e5038f 0xba4590428f91b6 0x179c18287e51ace 0x175a174c1c70bca)) (q (w 0x1f921e4c6270e5e 0x179c1828b5904ba 0x16742a683c90bca 0xb9418782e90a0e) (w 0x6c1478441088a 0x22f430788a502f6 0x234305845500fe 0x1a0c72942e98c22)))) (q (q (q (w 0x70404a80050f7a 0x22fc12e8b5904ea 0x34ac283887d0bae 0x6041478795089a) (w 0x2ffc29e8463112e 0x6c387861d0a9a 0x2294305845502f6 0x184404684670c1e)) (q (w 0x60603f88bd05d2 0x359c71f85570439 0xba45ff838d0302 0x22f430788a5051e) (w 0x2340bd801b00fe 0x60630584550c22 0xa3e29e8bff11f1 0x146bf8d050cf5))) (q (q (w 0xea412680830f7a 0xc146b38c490fca 0xa3c35b8a43186e 0xfb41ff83f513b6) (w 0x5ec695801b0302 0x1154308808d0946 0x22f430788a50c16 0x65c2bd417b80fe)) (q (w 0x34ac2af87bd000a 0x37c472988971ace 0xd6c0398acf186e 0x1154308808d0786) (w 0x228c42688bd0c16 0x12c0bd860f00fe 0x17940e384448097 0x606182807387ea)))))) (q (q (q (q (q (w 0xba65ff8367158e 0xfd42f283c90889 0xb94174850715e6 0x1844046804b17fe) (w 0x183c452860b08aa 0x1ada025c07f117a 0x276c18288f90f0e 0xf264528bff00e6)) (q (w 0x359c1ac82a10439 0x98c00844c18786 0x9d430e85bd123a 0xffc07085db0ba2) (w 0x22941d28abd0d6e 0x141c17c82ff0786 0x12c30783c90982 0x182c22a8611011a))) (q (q (w 0x2f1a070c07f117a 0x19dc22683ed0eee 0x179c14182230ba2 0x16ec254825d16b2) (w 0x1c7c1c18d2b0a9a 0x22fc070834b06ae 0x225c17c82ff09b6 0x141c0bd83c3159e)) (q (w 0x12c30783c90982 0x1154308808d117a 0x18aa025c07f0c16 0x2d62070c54d1726) (w 0x182c22a80e119ee 0xa0e03f860f117a 0x31ac2ed80d914ed 0xf0e3078776874b)))) (q (q (q (w 0x1bbc33c89e30f79 0x22fc22688970d8a 0x182c22a845d09b6 0x1844046846702f6) (w 0xf2603f860f117a 0x18741e48aed1a55 0x16242dd85b50c42 0x11541e183a50a0e)) (q (w 0x2ffc235804b0c16 0x18440468acf114a 0x183c03f88bd02f6 0x2a3c0a587bc8787) (w 0x34ac25483ed089a 0x136c45f83c307f6 0x119c305845508ba 0x23456788970506))) (q (q (w 0x1fc45e817b0c22 0xa0c23587770c1e 0x5ec308808d159e 0xa0e307807f117a) (w 0xab43ce85730e9d 0x1ef43bb8191032e 0x18440468acf112e 0x183c03f88bd02f6)) (q (w 0xfd415843c98506 0x182c22a8c131a22 0x184404688bd08d6 0xac603f82830096) (w 0xf0c1d288b70a0d 0x1154308808d07f6 0x12c0bd807f0c16 0x157c1a582a08787))))) (q (q (q (q (w 0x1ef407c89ad14aa 0x36341e18d2b0952 0x267c45f83c90562 0x23456788970506) (w 0x22f430584550c22 0x1fc025886302f6 0xfd456442838c1e 0x118c51683d90543)) (q (w 0xbec22e82a08563 0x12a401b88b48543 0x52c37988af089a 0xac444b886302f6) (w 0x12c15082bf1ca6 0x2343058455117a 0x183c45282830c22 0x38c4564417b80fe))) (q (q (w 0x183c0bd87bc8787 0xf8c695417b80fe 0xac415082bf02f6 0x22f4452804b0506) (w 0x1844046860f00fe 0x126a025c60b08aa 0x1fe1e188db11f6 0x128c26383dd09d1)) (q (w 0x9941ae88bf1be2 0xec4452844d17fe 0x12c31d860f10c6 0x22f41fd83a50a0e) (w 0x1844046860b08aa 0x337c1a58a9682f7 0x41c0a8877714ea 0x263427182fd0d6e)))) (q (q (q (w 0x344418384a305f2 0x234c57888b71592 0xec4283817b1472 0x12c31d8863074a) (w 0x184404683fb117a 0x183c44b860b08aa 0xe1c54586b682f7 0xc1447a89f10afe)) (q (w 0x2bc433084930a0e 0xa0e1fd88a51472 0x13740a08313194d 0x22fc6f88bf10f3a) (w 0x119c5ff826506ae 0x22f40bd8283089a 0x1154308808d114a 0x5ee30788970c16))) (q (q (w 0x141c397825f11e9 0xa845588a390baa 0xbec22e85e508fe 0xfec45e804b02f6) (w 0x182c22a8611011a 0x28ac3398dfa82f7 0x13fc25f818b09ba 0x141c03f88bf116e)) (q (w 0x198414180f70bc6 0x118c1818a5d038e 0x184404683fb02f6 0x22f4025860b08aa) (w 0x2d0a03fc60f114a 0x2d1c3ce84dd095a 0xcfc311817b8bba 0xfb401b88bf1a56))))))) (q (q (q (q (q (q (w 0x1fc00d8acf0786 0x2343058455117a 0x2b320e3c60f0c22 0xf0c1f681c702f6) (w 0x34ac452804b159e 0x1fc00d8037117e 0x182c22a8611011a 0x2d620bdc60f117a)) (q (w 0xaf415688790ae6 0x1ca466f86af0eee 0x22bc4a0874f0dca 0x12a43de814b1afe) (w 0x34ac025863b112e 0x6c01b88bf10c6 0x5ec308808d00fe 0x11542f385dd0c1e))) (q (q (w 0x1dda0e3c8bd0c16 0xbe43de804d143e 0x11145648d1101ee 0x34ac45281c707da) (w 0x1fc00d8037117e 0x182c22a8611011a 0x5ec44b83b1117a 0x183c431804b0c76)) (q (w 0x1cc40a08226838f 0x71c3ce84dd0c66 0x218c025863b0bba 0x34ac0bd88970952) (w 0x1fc00d8037117e 0x182c22a8611011a 0x1dda0a0c60f117a 0x50431381c7855a)))) (q (q (q (w 0x89e30788bd02f6 0x34441f68d7f0f79 0x337c37289410c46 0x225c2548141044e) (w 0x18ec01b88bf02f6 0x183c4318d2b0096 0x115445e807f0036 0x506308808d0c16)) (q (w 0x11ac6c689a50f79 0x18ec1d8807f1a56 0x118c44b88630096 0x184404688bd0282) (w 0x118c3bb417b8c1e 0x23445e846b0c1e 0x1bdc5cf42278c22 0x141c29a887d0ba6))) (q (q (w 0x178c2bb858d189a 0x5ec45a8ab50cda 0x118c5ff8897044e 0x218c00d8141089a) (w 0x182c22a8611011a 0x229445e804b0c76 0x2b0a0a0c07f0c1e 0x178c43e85d307fe)) (q (w 0x2e440db84ec82f7 0x141c2c68ab50946 0x1fc69582bd02f6 0x113430584550bc6) (w 0x18440468bff08ce 0x6de45e860f114a 0x6dc3368b9103cd 0x1844046846708ba))))) (q (q (q (q (w 0x178c03f860f114a 0x139445e860b08aa 0xfb472087bc836f 0x322422081e781ee) (w 0x263451284a30672 0x184404681b7006e 0x1fc695860f0096 0x22f430584550bc6)) (q (w 0x141c1578776836f 0x89c01b8a250446 0x229402584e5036e 0x11542f1807f0c1e) (w 0x28220dbc8bd0c16 0x62c4fc84a303ce 0x118c4a98acd006e 0x2342f181b7112e))) (q (q (w 0x12c30584550c22 0x34ac30788a5117a 0x42a0dbc14100fe 0x27e43c3811b051e) (w 0x56456680cb09fe 0x191208dc4630606 0x141c28988f906ce 0x29143118787067e)) (q (w 0x18440468a250446 0x22f4025860b08aa 0x29b20f3c1b70282 0xa0e3de825f81f2) (w 0x3634147c6ef0cf2 0x1134235822709da 0x46c44b84a903ce 0x182c22a8611011a)))) (q (q (q (w 0x34ac45288bd0096 0x6dc45f814100fe 0x2aa43de411b8c1e 0xab43ce8de91b1a) (w 0x18bc39986790356 0x32c27f862b0946 0x22fc0a0807f114a 0x17942ee860f036e)) (q (w 0x182c22a88bd0236 0xab41418d8c83cf 0x183c03f8d2b117a 0x19e445e862b038e) (w 0x225c254862f0e66 0x177403f8d2b03ce 0x183c0db88bf0236 0x2d9469e88e2838f))) (q (q (w 0x35dc15e84dd107e 0xea42b880830426 0x35c06883590296 0x111418287bd01ee) (w 0x23e435b83ff0f0e 0x15dc2bc855f0aae 0x18ec308808d038e 0x1fc69588a50096)) (q (w 0x183c0db88bf0282 0x115445e811b0bca 0x73c28641c78c16 0x1e1c182855506b2) (w 0x157c2ab88f90d6e 0x184404685770af2 0x504452804b0c76 0x179430781b7117e)))))) (q (q (q (q (q (w 0x22f40e3860b08aa 0x20c38e41e78236 0x3dc28383050312 0xfb42228661070a) (w 0x23c433c89411afe 0x18bc37587330e52 0x2343de814b03ce 0x2294025863b0c22)) (q (w 0x11542f285dd0282 0x71c30f85350c16 0x34ac254811b117a 0x183c0db88bf00fe) (w 0x1ccc33c825e838f 0x79c0d8862f1b1a 0x13fc251818b0f7a 0x22940e388970196))) (q (q (w 0x22fc0a0807f1a56 0x17942ee860f036e 0x182c22a88bd0236 0x25041f68d7e8197) (w 0x13bc07b86e5088a 0x1ef40a58197102e 0xebc0258611011a 0x225c25489011ca6)) (q (w 0x46c2f280cb02b2 0x22943058455117a 0x22fc03f8d2b0282 0x13b2065c60f036e) (w 0x225c6c684a9051e 0x1134231846b044e 0x34ac0db88bf0196 0x23430788bd00fe)))) (q (q (q (w 0x5ec336407f8c22 0x46e64188d68197 0x50618d8c8307d5 0x1f0a0bdc9310c51) (w 0xb3400841b787f6 0xbd422041c78592 0x19820f3cbff060a 0x112a113c4410a4e)) (q (w 0x17442ea852701b2 0x97c30e822684bf 0x60c042837a844f 0x6a41f04085830e) (w 0x13ec52b8a1884bf 0x3474510846e8507 0x38e07184fc851f 0x2bda092c1a10249))) (q (q (w 0x128424e834b0946 0x1b9434f849a8343 0x6143f786710696 0xf2a0d0c1a10272) (w 0x160a150cdf5128e 0x1e5427f42af8362 0x114c29f86ac8607 0xe161e08ade8627)) (q (w 0x37921d2c4631a0d 0x64c29143c98362 0xf862bc87fc87bb 0x6221f1c98f1985) (w 0xa1f5c2730296 0x245c125827d04aa 0x19d435086910576 0x8640c48d770ce6))))) (q (q (q (q (w 0x51c0a286488007 0x9440f480030d0e 0x86408186a304aa 0x1dfc30287648007) (w 0x11520a2c4630207 0xb143b341478bfe 0x51e0a3877e83d3 0xf0a128cbdb0009)) (q (w 0x27bc27b8cf307ea 0x1e1c521876084ab 0x11be17d8a4284fb 0x1d72260cb470eb5) (w 0x136e0c586790a46 0x137621184170ba9 0xf34271c31b14dd 0x145e46981c48a27))) (q (q (w 0x145c5cb80251441 0x9627b8441082e 0x115460485ff0efd 0x9418a8a21035a) (w 0x5146c6877509ee 0x136c0f48ab6804b 0x144c3b584c1095a 0x941ef87371b1a)) (q (w 0x3dc0a284fb0f02 0x302413d85dd14ba 0x36343ba81470c2e 0x1a143b04147828a) (w 0xfcc2228abb111e 0x5140a3876f1442 0xf4c1ec8775145a 0x2c6c0814147804a)))) (q (q (q (w 0x36340128a2d028e 0x712012c1450eea 0x36413b4103897a 0x38141fa8285088a) (w 0x9f2081c10319e6 0x132c27a801b11f2 0x40c12a8957097a 0x5143ba80250452)) (q (w 0xc5c07e82288207 0x40c4ab8b970672 0x1dd40a28cf3097a 0x52c3b340fd804a) (w 0x1dbc5aa877903a6 0x14243ba82290316 0x1d7404482ff0206 0x1dac27b83df0e6e))) (q (q (w 0x9407e84cb13de 0xfcc31c4147828a 0x62c3ae8089028e 0xebc17d87750452) (w 0xf7c39b89ef0ed6 0x9407e84cb09ee 0x35c3b040fd828a 0x21cc44784451576)) (q (w 0x13dc67983d307e6 0x940a28775097a 0x161c16e828a828f 0x4f404481d30ef2) (w 0x8a40c58b470eba 0x10b43b785130ed6 0x13dc1ef873719e6 0x3f40a38b9912ae))))))))) (q (q (q (q (q (q (q (q (w 0x51401287750206 0xdc476898c804b 0x40e6998a2081fb 0x6a09ec9e10edd) (w 0x234c09e41038206 0x19cc18389870882 0x1d7409d8a3d1322 0x6cc3ad87810e6e)) (q (w 0x13ec5a382e70316 0x1d9c0a287750206 0x1d9400083af0ed6 0x2b0453a8000827b) (w 0x112422080db0216 0x1fbc4c8834b060e 0x1d741da80890276 0x62c0d9875b0e6e))) (q (q (w 0x4f427b84ff0dfe 0x1dec0a287750ed6 0x963b38765004a 0x29a41118bf50a0d) (w 0x4f667b80fd0bc6 0x940a284e31b19 0x2a9c1fa8000828f 0x940a381591b1a)) (q (w 0x963b281450eea 0x940a3c6050efd 0x2eb461340258eca 0x32d422a41c58a0a) (w 0x1294253896e83d3 0x8a627384548447 0x2fda0c0cbff0301 0x9f61e2885300f6)))) (q (q (q (w 0x2142cc9908a9 0x340a9810b18be 0xa2e3b28775000e 0x131c2618bff1229) (w 0x112c011861a85cf 0x335c194832117fe 0xb9c24d85910ec2 0x1dfc00083fb0eea)) (q (w 0x66c687650c0a 0x2011cc7108a9 0x1d7449d8c9f0516 0x8b422a40018316) (w 0x1d040448814845b 0x1d5c0cb889e8517 0x86440843d98f8a 0x10b604686110de2))) (q (q (w 0x232c45f825703c9 0x9404741e5810e 0x1be428144a781f2 0xf2a260c53f1c52) (w 0x21c09d818f14b6 0x136e2ed84548997 0xfc612b819307e1 0x6cc28f86530505)) (q (w 0x13d62f58cd089cf 0x11520b1c2d102c5 0x14143e8451397a2 0x99c1ef80e28a2f) (w 0x147e496845487bf 0x14f60c58bb7193d 0x1cd22a1c01b1569 0x6c209457b88c6))))) (q (q (q (q (w 0x13562328d6909aa 0x114e22988a70c31 0x330c2bc8b5f0d8d 0xf7404483e28aff) (w 0x14141bb85f487bb 0xecc34d852287c7 0x166e14c82ba8b07 0x32822cec75310cd)) (q (w 0x260422a45ad84b6 0x21b40cf83e08b6b 0x1d1442e876b10ca 0x11ac65b8c290b3a) (w 0x98c130844d08c6 0x148410581ff040e 0xa1c2ea419f849a 0x69c03d82c902fa))) (q (q (w 0x216c3c884a307f6 0x7fe3628ca709da 0x81e3b581950f65 0x7fa143c5050ff5) (w 0x287443687191272 0x2174103828709ea 0xe945ff826910ce 0x19dc6af8535089a)) (q (w 0xa942f386f919ee 0x1844046819f17c6 0x218440a8e4f12c2 0x1efa0cfc5ad049a) (w 0x31cc2808d2d1a92 0x1f1c14384e51016 0x26e449c84e912ca 0xec450e87110e32)))) (q (q (q (w 0xa1c22685350126 0x33dc1a181d10aaa 0x24c12687c10df2 0x14fc72941ff833e) (w 0xa1c27a43e184ce 0xd0c1f0855503fe 0x67c04586f919ee 0x67c049897703a2)) (q (w 0x7441d287b883ff 0xf844b286f919ee 0x22c0ff89770df2 0x32c20ffc19f0126) (w 0x24c0ff8ca104c2 0x5a0cfc5ad033e 0x67e0cf84550c16 0x11520ffc3fb08a9))) (q (q (w 0x179c22a427584ea 0xe962f584548687 0x11521f0c5d308a9 0x175422a43fb8ba2) (w 0x16b62ec84548b3b 0x17e2282c50508a9 0x170428145b98b82 0x172e2e584548a07)) (q (w 0x1152203c5c1080d 0x17a422a45d18bc6 0xfd61fa84548ba7 0x11521fbc3f708a9) (w 0x170420443f987f2 0xffe1ff84548813 0x115213cc5c104f1 0x27f422a45d58bca)))))) (q (q (q (q (q (w 0x14262e085088baf 0x11522eccab508a9 0x2cdc22a45db9616 0x179657d84548bc7) (w 0x11522f3c5c1172d 0x33422a431f863e 0x17a64748454819b 0x115204ec09d08a9)) (q (w 0x1fac22a45eb8fce 0x14e02984548bf3 0x115230bc5c11731 0x99422a461f91a6) (w 0xa562e0829484cb 0x1152310c7e308a9 0x2d7422a4623900a 0x18e63c384548c5f))) (q (q (w 0x1152249c49308a9 0x164422a463f96fa 0x191663a84548b23 0x1152324c72108a9) (w 0x338422a4653969a 0x197e4bf84548cbb 0x11522f6c5ed08a9 0x2bc422a45f58bea)) (q (w 0x19ee5e484548cc7 0x1152342c5c10f91 0x31ac22a46879626 0x1a7e5dc84548d1b) (w 0x1152356cc2d08a9 0x34cc22a43918722 0x1afe62f84548d6f 0x1152336c66d08a9)))) (q (q (q (w 0xd4c22a46cf92f2 0x1b5e513845486a7 0x1152375cb6308a9 0x170436046f39496) (w 0x1bde57384548d83 0x115237dce0508a9 0x31bc22a470b93ee 0x12162e084848e23)) (q (w 0x115200dc01b08a9 0x37c422a46618cc2 0x1c7e45384548e33 0x1152390c91508a9) (w 0x170413d45cd8b9a 0x1c9e43e845484f7 0x1152397c98d08a9 0x1c2422a473799ee))) (q (q (w 0x1a2e34584548e13 0x11523a2ccb708a9 0x100422a46f98df2 0x17de2e085f68803) (w 0x11520ebc1d708a9 0x1704401475392f6 0xbd617a84548eb7 0x10123b0ca9308a9)) (q (w 0x267c22a44058b82 0x44e08984548eeb 0x11523bbca7508a9 0xb2c22a477f8f6a) (w 0x1e163fd84548597 0x11523c3c9ed08a9 0x170420a42fd85fa 0x8d611a8454882b))))) (q (q (q (q (w 0x1152065c0cb08a9 0x28422a41b7836e 0x11f623e84548143 0x11520d6c1ad08a9) (w 0x133c22a44998932 0x79e0f38454899f 0x1152174c2e908a9 0xac422a450b8a16)) (q (w 0x5ee0bd84548563 0x115201bc03708a9 0x44422a407380e6 0x1e3e51c84548223) (w 0x1152027c04f08a9 0xc0422a42498492 0x89e11384548603 0x122a194c32908a9))) (q (q (w 0x95422a448b8b82 0x137626e845484ab 0x115207ec0fd08a9 0x4f422a41038206) (w 0x7160e28454827b 0x11520c0c18108a9 0x13d422a42e785ce 0x145e28b845489eb)) (q (w 0x11522a1c54308a9 0x114c22a44d589aa 0xa9e153845488a7 0x11521f1c3e308a9) (w 0xcb42094287850e 0x11563818562865b 0xae22b1ca83113d 0x50c25682c51ada)))) (q (q (q (w 0x143e287872c8b83 0x1f043dc88f30b51 0x34c0ad81788b53 0x1c0e0d884a682b7) (w 0x1cb63cf81910f7d 0x19fe168867f1881 0x12123ccc1910f59 0xbe46d9479b88c6)) (q (w 0x342415e89ea8f3b 0x190a3d2c9b916da 0xaec15e81391b72 0x19643d285c7056a) (w 0x205421086ef0dca 0x25a4002811b157e 0x2f2c408844d103e 0xad628188230c0e))) (q (q (w 0x20ac1628723194d 0x66c408844d056a 0x2ffc3c5879b1036 0x1214233845d103e) (w 0xb9471442b59046 0x376408d88148b8f 0x171c41282b51032 0x66c40888230a06)) (q (w 0x11743c5879b1036 0xad63038bcb090a 0x250415d8ad1091d 0x13b437786e50cb2) (w 0x50c3c984ab0b92 0x50c20a88188287 0x66c408844d0b1a 0x2ffc3c5879b1036))))))) (q (q (q (q (q (q (w 0x50e15a881f090a 0x19642e18df50f59 0x329c25b86ef177a 0x66c0a1882b058a) (w 0x206c408878b089a 0x11ac24241438f36 0x1d020a1c1430eca 0x378c3d6419b8cca)) (q (w 0x50e0a18734856b 0x1212247c01705d5 0x2fdc225457b8af6 0x20c14580f707da) (w 0x25544888a6d1afe 0x131c1c0838f1032 0x19e44a0846b17fe 0x182437786e5011a))) (q (q (w 0x206c0a1844d09da 0x128c40887ad0af6 0x123a1c7c81f11b6 0x171e0ca8765055a) (w 0x1fd21c7c38f1795 0xb246068715007e 0x171c3b2874102e2 0x50c1c78195032e)) (q (w 0x236c3d6857b1036 0x208a0b8c485103e 0x126c40c438f80a6 0x189460183970b96) (w 0x1bd402985471046 0x24041bf88150e6a 0x1fd441288db0712 0x11c403d86d9011a)))) (q (q (q (w 0xaf440f8c0508d6 0x303401f82d11056 0x157a238c2ad05d6 0x20644df857f0ae2) (w 0xa440a8c330f9e 0xe24480837f13e6 0x1fd405e8305075e 0x3440b2816b01de)) (q (w 0x14842a786a90bba 0x18ac5228135026e 0x3034415803f08e2 0x1e2c2b982d10592) (w 0xbac15e87ad0322 0x3460c5881f055a 0x5141ea81930e81 0x207c27d8a1508ca))) (q (q (w 0x45c48d41458316 0xbac1c4867f060a 0xb2c04e87150c86 0x16e2165c2d1103e) (w 0x1904151867f084e 0xb4416585c7091e 0x65c3c587650e82 0x51440d8191032a)) (q (w 0x1eb20a2c18b0f5a 0x134c165c78b031a 0xf563b28b3d1036 0x6440c7819b1035) (w 0xf540cdc7ad103e 0x11c65c5881a884f 0x15fe213878b09a6 0x30fc52c86011041))))) (q (q (q (q (w 0x1c5403c85bf0fea 0x123c41482a31882 0x1eb416885c710f2 0x206c2bf87410082) (w 0x109c3c58b9109a6 0xf560c5881f07aa 0x1e43fa814510fd 0x19fc62087150246)) (q (w 0xb442e3848f0546 0x206c1ea818b0f5a 0x1e2a0a2c81f0cca 0x1d920a2c1450336) (w 0x206a0cdc1450596 0x66c3d6819502c6 0x62c40f81450eca 0x29cc0938cc4828b))) (q (q (w 0x1d9440d84fb091e 0x1eb40c9819705a2 0x1d041ea818b103e 0x63c3d64163828a) (w 0x5143a081630f16 0x58e3cc881a828b 0x1d9440d84130e81 0x1eb40c68191031e)) (q (w 0x1e2a0cdc78b103e 0x88443f416382c6 0x62c036844e8597 0x1b4156844e80db) (w 0x119426a84ff19b2 0xb2a036c18b103e 0x1b440f8cd90846 0x6343b2818f0e82)))) (q (q (q (w 0x62c0b1819b09fe 0x1d944b987ad0f16 0x58c3c587ad031a 0xbfc212834480db) (w 0x63e076871482c7 0x66e0c580170189 0x1b40c5816b05d5 0x4dc4758d348597)) (q (w 0xe2c0c5881f0596 0xb2438a40b7816e 0x4dc46d80bb0717 0x63c036818b103e) (w 0x62c0cd80b7017a 0xc2c41140bb80da 0x112c311881907da 0x298424285510e32))) (q (q (w 0x84409a833f067a 0x207c015802d0052 0xebc04181451056 0x1b460688151036) (w 0x2b2a015c18b05d6 0x2064254814b1296 0x1f3c0308063093e 0x59440888290056)) (q (w 0xbac06882bd02de 0xafc40a88250f5a 0x20ac07780e71202 0x206c05d80b3028a) (w 0x207c0c5806d101a 0x35c01487ce8057 0x12bc096802d80be 0x62c40f80b70056)))))) (q (q (q (q (q (w 0x29ca015c0bb00da 0xe2c70340b38d7a 0x2de036818b018e 0x2dc05680d110fd) (w 0x271c06b80b31036 0xac036881f0f9e 0x62c0968029026e 0x5c43bb40ad8176)) (q (w 0x18c02f810d02ea 0x2b40068071012a 0x62c09b812d0052 0x31a056c0bb00da) (w 0x2b4015818b0596 0x1b405680ed0e2a 0x303425a817c8057 0x207c15182a90e2a))) (q (q (w 0x49c090806d0316 0x2ce06e859c815b 0x1b462080790159 0x1e462040ad8056) (w 0x5ca05bc02b00da 0x1c5460680bd005a 0x1b40c582a30552 0xb605b802b022e)) (q (w 0xac1568e3710fd 0x2dc1468715017a 0x2ee056818b005a 0xc1448d86030119) (w 0x1f3c030805f0482 0x303406380bd0176 0xaa462087151052 0xa3407780e7055a)))) (q (q (q (w 0x2b405b802d025e 0x1b40c5881f0056 0x1f3c03082408057 0x5cc07780e7060a) (w 0x3034036818b103e 0xb24703402d80da 0x1b4016848301da 0x4ac222887e805b)) (q (w 0x35c06f8c0d05d6 0x62c016805f0f9e 0xfc01c804100da 0x34401580ab0162) (w 0x203401580b11036 0x1b2016c06d103e 0x1b2055c81f101a 0x2b6015803f181a))) (q (q (w 0x2b40c5811d091d 0x171c24240b78056 0x2b4055881b0f5a 0x1acc2ce40bb8316) (w 0x30c1c383050846 0x62c40f8c4104b6 0x4cc0b1847a81a3 0x5cc40f869501a2)) (q (w 0xea2068c18b00da 0x13c18289010702 0xe405d80d10036 0x1eb42e3802d007e) (w 0x2ac056818b1036 0x10440f806d17e2 0xd12016c0b70056 0xb403d80791882))))) (q (q (q (q (w 0x2dc036818b103e 0x48c38a82ea805b 0x2ae036818b01da 0x1e405a8c4105d5) (w 0x2b4055802d02fa 0xae036818b0056 0x1eb40cb89051035 0xb601587410316)) (q (w 0x2ae2bc834f0b5d 0x208441184850bd1 0x22c12b86010156 0x20642f088290fe6) (w 0x12fc19f83350682 0x20ac41283e707ca 0xac3a0806d028a 0x20540168387075e))) (q (q (w 0x2b40d28470815b 0x207c015874100da 0x324c2388740815b 0xac036881f015a) (w 0x13441e440ad805a 0x207c01680ad08e2 0xb6015874100da 0x11dc51a86231a7d)) (q (w 0x207c2bd846508ea 0x100c304859c815b 0x45c4898697011a 0x12fc2478335055a) (w 0x13ec27f816f127e 0x9dc5ed8823015a 0x62c00387f31022 0x3b407781451056)))) (q (q (q (w 0x694412802d01ce 0x1d043d681971036 0x205440f806d0056 0x208c2ff85e8815b) (w 0x95c01a80ab03da 0xaa441487f30136 0xd0440c82ad022e 0x12fc247833f066a)) (q (w 0x13ec27f816f127e 0xa2c0a2882b0316 0x206c0d28825076a 0x205440f87ad032e) (w 0x2b43e7802b0e82 0xd6036802d01ce 0x1fcc4108bdb071d 0x20441c488fb0c1a))) (q (q (w 0x1194268808d09fa 0x209401a857b14e6 0x1eb40cb881b034a 0x20ac0c5881f102a) (w 0x3bc0158741028a 0x13f201ac06d005a 0x3bc40f81590316 0x2ae01a806d005a)) (q (w 0x56405587a3127d 0xb4077818b103e 0x1d04238803500da 0x9ac2ce402b8056) (w 0xd60fd887e805b 0x1b440f825f0316 0x1d040c987ac80db 0x1b6015876500da)))))))) (q (q (q (q (q (q (w 0x1d940368b3d1035 0x6a401a402b8056 0x2d1a01ac81f04be 0x14ea036c1ab0a72) (w 0x1b449f84d1078e 0x207c43f806d8356 0x20641ee87ac8157 0x23ec31187191046)) (q (w 0x6ac27e8bdf075e 0xd43a0844b01ee 0x15ec05588150eca 0x118440f8a13117a) (w 0x2042056c87f08b6 0x188c411834f0cde 0x15ec40a802b07a6 0x118440f8a15117a))) (q (q (w 0xd41458ad910fe 0xfb440f8a130156 0x15ec05681ff1032 0x2042056c7ad10fe) (w 0x1b3433c87ad1222 0x2b4183802b073a 0x2de0558815069e 0x1f3a044c0890f59)) (q (w 0x2dc40c85911102 0x207c509857b1046 0x2b419080890872 0x2ac40a887f117a) (w 0x1a1a044c0350e82 0x14142f28c9b0b1a 0x116c05684390112 0x21fc45e8a1508c2)))) (q (q (q (w 0x6a044c57b103e 0x179a056c87f090a 0x325427d40b7860e 0x2342458b468177) (w 0x2f2c2bd881f0c12 0x4ce61c854081a3 0x6ac37f87890175 0x19b20b8c81f02c7)) (q (w 0xc411418f85a2 0x20742a385f50fe6 0x208401588130f9a 0x120c03e8b7e8007) (w 0xc606848f054a 0x19d436488370612 0x234047860d0a46 0x11cc2318a1908da))) (q (q (w 0xac40f84fb08ee 0xa2c0d5874101a2 0xe40a87ad006a 0x23436d84331321) (w 0x12fc40c801b0296 0xa2c1da80030946 0xac4128171102a 0x1d0440880d10f5a)) (q (w 0x1be439f4003806a 0x9bc18f853f1982 0xd600180d1103e 0x9520b8c4bf0035) (w 0x118c0b88cf3063e 0xc068881f006a 0x2ac001c81f02c6 0x2d1c2328088806b))))) (q (q (q (q (w 0xd400180d102e2 0x21fa001c00310fe 0x9ba01ac8bd09c6 0x35f2044c8bd08c6) (w 0x27c06240ab8096 0xa8c154800e8337 0x1f7c0cb8012834b 0x51630581448027)) (q (w 0x6a60038c7f18ed 0x1afa0f6cd8f0f71 0x1914011871101b2 0x2a6a120c81f0047) (w 0x14141b689bb075e 0x209212ac49d0272 0x2a641d783b11422 0xd742b3881b17fe))) (q (q (w 0xc8440a85070dee 0x112c50b8307062e 0x9040ff881f0056 0x198c22687190696) (w 0x207c0f48992851b 0xc43318a070e32 0x10a2165c1ff051a 0x2c8c3ce88150f96)) (q (w 0xb2c28382551376 0x206c3728a9b075e 0x1f0c0c180030ce2 0xa3407b81090f5a) (w 0x241948663089a 0x127409c82410056 0x1d1c3f9425583fe 0xc141ab8815133a)))) (q (q (q (w 0x16741838337083e 0x3743d6844b0f1e 0x19c12a87cf01ae 0x1c6424e834b0272) (w 0x9560ff881f0056 0x2ef415b85dd0059 0x20ac0158811058a 0x1e2c3bb8139005b)) (q (w 0x7fc5f8896905ee 0x108437786590946 0x207c12a80811036 0xa36015844d102a) (w 0x299c45e85051045 0xade41285011056 0xadc26482b50f15 0x26e437786790482))) (q (q (w 0x20440d84210dca 0x119c015844d102a 0x2cfc07b84690eca 0x7fc12a828d05f2) (w 0xad64128811103e 0x4e415bcbd50f59 0x3dc15a834b0eee 0xec414682f9167e)) (q (w 0x128c0ff802b104a 0x207c12a80811036 0xb43c5428d902a 0x3dc59f84c7098a) (w 0x7fc09c87ad0306 0x13b437786590cf2 0xac40f80811036 0xb612a84a3089a)))))) (q (q (q (q (w 0x1eb4251814d16ad 0xb41c885d70696 0x207c040881b11b6 0xb6146881504aa) (w 0x19e424b877d0d7d 0x20440d84ed0dde 0x128c226802b103e 0x1eb20a6c08304aa)) (q (w 0x5342eb8139030a 0x19e446d87950106 0x20440d84ed0dde 0x128c226802b103e) (w 0xada016c02d04aa 0x27c409c8c2b075e 0x2a9c51085071036 0x7fc40f802b0926))) (q (q (w 0x198c12a84a30482 0x536016878f01ee 0x12f449289af1035 0x25b43728a7f1056) (w 0x2a042bb86730ce2 0x20443d6878b0ae2 0x35c3e782fd0d3e 0x954251802b092e)) (q (w 0x20543c780f70cc6 0x90428283c31a22 0xa360ff802d029a 0xd2c3d6880f0fe5) (w 0xc1c015828d0bae 0xb43c780f70c3e 0x1eb20a6c14d102a 0x18cc39986791502)))) (q (q (w 0x1e3c07b84a30056 0x20ac5f8878b058a 0x904283831512d2 0x95440f802d0c3e) (w 0x9ac00c87ac851b 0x204414685dd0b3a 0x7fc40987cd103a 0x288440d8bf10f16)) (q (w 0x141c18a89691056 0x207c016861f0482 0x1d02016c14d04aa 0xc196878b193a) (w 0xa6c81f0056 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8265127751547974066200),(1,15100780598),(2,46),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,67705232996282978609143839),(11,1450038),(12,2535548817783202240660741470543901),(13,995415378846400626),(14,76171182081769100989030417),(15,264946674421302480245042307086),(16,1121523315909451977),(17,1026944974553014386),(18,123709487775768),(21,442401),(22,120410952581174),(26,136353939062991),(27,1139547609688113266),(34,126458535796947),(36,977373488317800582),(37,16173719607),(38,309514329630138465305336471574),(39,968391028141899890),(41,1062978720179503218),(54,1026944424528699549),(57,1121515068901204082),(63,15435522103),(64,8412728729038447386839),(66,7890565457472423925014783756255249),(68,15436882137),(70,1753174),(71,14362542103),(72,936862535235281035),(75,1040445877024596103),(77,13825605775),(78,9335020892325443477618),(80,8671010164368401842290),(81,111225787599529900205940815),(82,123709823770769),(85,16644972599),(86,136354274689230),(87,37781108803955435071840278),(89,1098993768202395762),(91,8043753311868604538951),(93,8412728726288862544029),(96,515043206896254627164032450700),(101,9335174021863828021362),(102,1139534964968824946),(104,123705595158582),(105,8117414157133615882380),(106,127001244287006),(112,1121528812863619241),(113,1085491219214500000),(114,2973983),(117,111611974123661),(120,1026919683100868776),(121,1053962164874338334),(122,534854176828936409132123234440),(125,75264524628598618926473392),(126,76473745609630876006285426),(127,117570471175457090184601610),(129,68917073748280761432785010),(136,8338896712343852466290),(137,76473745596093685287944306),(141,8523413693781327339622),(146,4462667441651053929332178511077516),(148,279807093454505574191325200401),(153,1058470171206344909),(158,9335174022963675201650),(159,10552654588641559904347),(160,69823399137573463825432678),(161,119307481538614),(162,16979484705),(163,136349642842136),(164,12765628834200420605963),(166,4564084424804414762191619076046879),(167,139103053611165),(171,66498963705985443386523794),(172,1026944424327389391),(173,66498963705985443386458250),(175,827016490425324027076103684110),(176,100953275899579284265820174),(177,1121521666642010269),(184,8302030246898272804978),(189,75264635327072511286501490),(192,9187505487633589010546),(199,1139547609687629938),(204,85772108693537),(205,515045322516402917370529644678),(206,123155772473377),(207,113261576314895),(208,542281209391555010140188172302),(210,1026922431410020491),(212,69823878815974173909287051),(214,69823878793457825241235570),(219,8117553798958567014514),(220,123709555286161),(221,83569393745953),(222,91819019944070),(223,94018043199622),(224,98416089710726),(225,124804368777350),(226,4888642616122395485350566311870578),(227,1026924630164873363),(228,92918531571846),(229,95117554827398),(230,99515601338502),(233,4564076983260720467581598351704078),(235,9187564043226246914162),(237,896344759624742151614636867626),(240,2089335797133173826439968242941962),(242,41875550215019623198408184581956222993),(243,616563963442885808728456102002),(244,1058472919313989746),(245,11275657350),(246,1008892088638775326),(247,15436406918),(248,9298240005718076661856),(249,708169410360348741612343779360),(250,34458075608697675058839570),(251,61151790221315500427210358911792193550),(253,9187505493128194007185),(254,72846451628441024945823924),(255,120410953375858),(259,927825092632231969),(262,131957033476281),(266,76171219020334487643259057),(269,8892398125847945208020),(270,11544125578),(271,15704883371),(272,136905574064281),(273,117269494288334069109948482),(275,75264229494198740293148786),(276,1139547608681250930),(277,69823878784447326914224270),(278,1032479775902164654429017956383),(281,8855491120847081283680),(282,9187537018878160076914),(283,139102986313901),(287,9298240006266356580493),(289,8670996659618042208395),(290,37783211921946417352228890),(292,9187564043225575850098),(296,4612194984014454939665),(303,1026944424528289937),(306,76473745596115128784969842),(310,11585118260682304167978),(311,1884374),(312,11585073225236054728730),(313,47688366808428672603897123629693132814),(314,99517816004722),(315,12081062034),(316,12013682803),(317,76171514199764863649734771),(318,62569475050789542951002254),(319,896306371543924372040243961903),(320,517249969341432039186687935647780430217282),(321,9187505493132220563601),(322,1139547610694828146),(323,1121525515335147634),(324,8892357580805170086086),(325,927820691699654671),(327,8892357587952800628889),(328,121508719665298),(330,981902930294153331),(335,2434136767347830231678982132613144),(336,37781108803955435071840270),(339,1121515066619011186),(343,1026944424864243865),(344,5050916747929848845422283735023730),(345,2957581),(351,1085492868750647441),(355,11585037196439035723823),(361,1139544860908757149),(367,1884218),(369,8523422707028097360040),(370,16980582641),(371,616563963442912835274760495218),(372,5050916749441006074900175547097202),(378,75264155639667351533183090),(379,1026942225639629000),(382,8670956121169920614514),(384,626472923923402157154128019570),(385,68917073748276913007493262),(390,12027736550504451858438),(393,75264524642109967228846253),(396,14161445043),(398,12987016787981905428497),(402,12322785372643577421855),(403,8486479672687237652682),(407,76473450479738995382894798),(408,8523368657784717566090),(417,136905640812658),(419,128102769434758),(425,76473745596098084139671666),(426,12175328519691929477130),(441,8855419053355559501905),(443,72846451650959024357851345),(444,8855486620552029077654),(445,117570471193471488694116358),(446,129206643695786),(450,1058469621383405766),(459,571966081251154743316013768764),(466,139104664068210),(481,8486475169637500330190),(484,1026944424058912921),(485,10551803340134145040398),(492,1117015862554853409),(493,435807185773817442327222927495),(495,132506251952273),(496,134155586650226),(497,40047760311273757084720126559883165810),(499,1080987069898670224),(500,932325396946477086),(501,18943669410329915171187442776237326350),(503,972895731106570441),(504,34153888587224431340994577),(506,118211795902578),(507,120410819158130),(508,117112149532786),(509,134155586912370),(511,118211661160562),(512,69823620530027545866322034),(514,8080637785666051260531),(515,981901281160478835),(516,981902380672106611),(517,279803768576604364068803043350),(520,1121528814205984994),(522,626472924181670085534699593843),(528,12987016787981637378080),(534,128657222131755),(535,12322825909438941618190),(538,29319845736439718850330655),(545,68916704763853643288092819),(547,279803768724232379098615513114),(553,616566985868173859837609050226),(554,1562808451506716714),(555,282280555275775397087943393298),(556,118210990121095),(567,8892357582454437519499),(574,626472923923384140555722621042),(575,9335174029561080512725),(576,34155991763778151293124625),(577,98967590600758),(578,2031731),(583,103366442352694),(584,12765556771658043711519),(585,8080646800015688802418),(586,91282754871981364071415822),(588,8671010171516301705330),(595,1013393482733314071),(599,37887237359087562859652910133361606792),(600,74961998034796980729086112),(601,122408351372412926619615298),(602,37887480728195765903539943364824760456),(608,9298280541963685781685),(613,18136064221712409658892305),(614,12322780866295170981919),(615,9150580471538992169074),(618,68917073721228923340202098),(621,124258908258418),(622,121510330515570),(623,12987016787981636993041),(625,1040450275608494287),(627,1139547610225057937),(629,129758144315435),(633,9298280541963685331113),(634,1139542662825025650),(641,15705333875),(642,129208120270962),(643,15705358563),(644,15436898419),(645,69823804979423094368157810),(646,1062978718233100426),(647,37782326473739374294351901),(648,10552519480644684996630),(649,71335294367430789385797746),(650,1080917242319331386),(651,1062978720179257458),(652,114363102445707),(653,65288598914230625764524168),(655,1139547609016713330),(656,136904701575337),(658,8523382168583667310797),(662,1116978476004679711),(663,1950076232918024206),(667,1117024664621220021),(669,8412728725739174199456),(670,8892339553210977157153),(673,76473745632143375913828466),(676,69823436013043914066174088),(681,114363102060679),(682,1080992019110232232),(683,1062978718636040331),(684,1117024664621220008),(687,15705358442),(689,9150593986731289845789),(694,8412701699742826209419),(695,9298240006267967250602),(697,101166680875153),(701,15101272179),(705,29319845682366284872990737),(706,76473745668179320563540140),(712,990912325082046578),(714,75264487699076176057335889),(715,1085481873164337325),(716,86441553765684210439553055),(717,11584821020907001929754),(718,134154512908402),(719,1135039063399170220),(721,29319698112943135964528654),(724,111230030850586753274085406),(726,1099002567986659442),(728,1080992561818869790),(729,1135030261869674529),(730,1062978720179241074),(735,53199119357155448965939336),(736,940939013525403961419945697309),(738,940939013525403965817992208413),(741,134705409843314),(742,1121525513992953970),(743,1121524407836917814),(744,139104933027954),(745,139104664330354),(746,136905641074802),(747,986406529451376754),(748,1139547610761887858),(749,1139540463198052466),(751,98967590600762),(753,9187491979034468393074),(754,623996741871657937073956601970),(755,8043753311868605218931),(756,1058473471284658290),(757,124259646742642),(758,9298276030114096889970),(759,34155733468823776454246414),(761,118211594018951),(762,71032952232058840738758770),(763,1135043461982658675),(764,124259109585010),(765,11142342353119804121105),(766,1135043461982617780),(777,14352107383980324208694),(779,8523377665534265466995),(780,75264524642111064458494120),(781,7564079388915934544008),(783,986407080079966322),(784,9003029041347177382002),(785,614090803705735665615608791154),(791,124259378307186),(796,7969961827575354515570),(797,16108011632),(799,1058472920589443186),(802,1017933926738575474),(803,8486466158039661658246),(804,1121530463406276722),(805,14315123789751604543522),(806,1139547609688113333),(807,37782916774041237999403034),(808,15089887040847405711394),(809,76171182131349938308202610),(810,3481969),(811,3514655),(812,3547451),(813,309519165923766794971811274812),(814,1017937225139748978),(815,1139547610090455154),(816,1017932277471658098),(817,986407080079450226),(819,3547409),(820,1292583126337929242),(821,4746638487916962420415619037257760),(822,1139547609687883890),(823,27506087995559712257204238),(824,3383583),(827,1121530462063755417),(828,3547423),(829,124259244089458),(830,8707921672962785812686),(832,14499591248083033849922),(833,309514329630174494103362068497),(834,1135044010798555251),(836,9335137998015013953709),(837,70730573176184295411294322),(838,124258907996274),(839,76171514199739022441808041),(840,3481903),(844,9298276025712023183453),(845,1292586425543950368),(846,91282459710525253729247246),(848,3416379),(849,14206428078128464511811598),(850,5301854223),(851,309519165923766777377276010522),(853,80273610948638),(854,76473745632148873740353650),(855,14020088509750865256508),(856,1080987069696835665),(858,1085497266461343889),(859,986406529921523826),(860,15052993570294320398402),(863,8412701704137785655410),(864,1026919682631073907),(866,12987070831177367224352),(868,3481935),(869,3514703),(871,1139547609419415666),(872,8296332496021207130562548075782162),(873,98967925956720),(874,32342344757422828875407377),(875,1032495794575179479632694444058),(877,27808651527870649867649038),(879,13392845157603515949088),(881,810742502202245148),(885,1139547610694869106),(886,1116972981198831736),(888,15705227370),(889,1058472919582457970),(891,4766935778193287563827619626025074),(892,136904768397426),(893,1139528917520367730),(894,9297884160865784684559),(896,3416427),(897,1013398430535639063),(900,76473745596106880232661106),(901,68917073721255864999002226),(902,995409880751382726),(903,8892375604000712237256),(905,3121521),(906,98967925956662),(907,1013428677374484683),(908,990912328974811250),(910,1058459725644046478),(911,9187564043225642999922),(912,571997215002210520882378014834),(914,132506990543009),(915,1139547610090717298),(917,13356005721448725102634),(918,1053928081825996833),(919,1139547610493419634),(922,1753203),(923,136903694655602),(926,139104597278881),(930,1058473471284396146),(931,113253321924623),(933,4543636128515415833226467571130390),(934,1135030266232520905),(937,15369388146),(938,1753143),(941,1103501769634365555),(944,1121520566325100658),(945,9150666051479267508390),(950,10551893420373096783894),(954,1139547609687761010),(959,75264303281175584350568562),(962,1121525514999603314),(963,1139547609419292786),(967,986407080079573106),(970,8412710712440176369806),(974,1117015867454496920),(980,88517128732688),(989,123709890822174),(997,1121528814205984976),(999,80273610948662),(1000,129758144512172),(1002,927821796849270862),(1004,15369650290),(1006,981883686357368922),(1008,7822338331537795268742),(1012,65289410557456870878118033),(1014,14508844000472858901004305),(1015,24181431311140196295327758),(1016,1135006073687965820),(1018,7674638252319962136712),(1020,6774948801943641015287354764525582),(1022,34156139337730741036646417),(1023,1135026959375114270),(1024,1058460275534078091),(1027,39881018359445901270786044512252428318),(1028,116009685147786),(1029,1135030266030170142),(1043,37782879903088132489469969),(1048,37782510941182860168790047),(1065,113813212414094),(1068,16644276252),(1076,4868332945538872244789372994633742),(1079,1121528813870317752),(1080,66497856833787026402918545),(1082,14631002247),(1084,103365435662481),(1085,119850391560219),(1087,2031830),(1088,1053963273782313099),(1091,564565645203929936007949082760),(1095,990912328639283339),(1098,1008905284121591904),(1102,43525941674080270886871056),(1108,119857236664347),(1109,1117012562408628251),(1110,1026922431410020487),(1114,16913318012),(1116,1080977166776803358),(1117,100953939941839588544659470),(1118,2031846),(1123,15827815375332908326944),(1127,8412683688093565460615),(1130,1008885488952279089),(1131,8523422707028097401039),(1132,12322934001327489499206),(1133,125359158403281),(1134,113813011112078),(1135,8744783628215493673102),(1137,94017909022854),(1138,9187564043225576104141),(1139,1008859099196284955),(1141,1026940026482163865),(1143,279803768724178316658479456278),(1145,1080943081916342302),(1147,1062960574143217718),(1148,972895730972352647),(1150,8412692695292820635790),(1151,1139544862318485724),(1152,1026937277300465809),(1153,8412670174545636294795),(1155,14020088509751536082989),(1156,309519165923712734181814820878),(1157,55617266144289887205113992),(1158,309519165923789306921090285597),(1159,98968060395691),(1160,10551947470165694996494),(1164,109962371203209),(1165,118211527385238),(1167,15436873824),(1168,10551974489564368805902),(1169,12416606354),(1171,8523422700980246069390),(1172,136355146301483),(1173,1121523864993988761),(1175,8412701700842337722507),(1177,1085491219751624864),(1179,103914385932318),(1180,3514721),(1181,1008892088638775327),(1183,1026944424931295389),(1184,3383643),(1185,2892123),(1186,981868287690530839),(1188,707150362641645626),(1190,1134987379708313724),(1191,539769061058762446553242501160),(1192,8412728729038447321295),(1193,9335079445721628926112),(1194,1040449725382910154),(1195,1139536065151606984),(1196,626467483757186866425871523994),(1197,119857170497679),(1198,623992510003987340191705858062),(1199,626470506330030860124707995828),(1200,16644685902),(1202,1753118),(1203,3547439),(1204,1139536064883155144),(1205,8671005660219421343883),(1206,3416445),(1210,16643448862),(1211,2031646),(1214,16644833376),(1217,3383631),(1218,2892111),(1219,3416411),(1220,777458686794466667999950790679),(1221,968388282987126926),(1223,2744607),(1224,24181431293125797785845777),(1226,1139543210634641553),(1227,9335151511563212128460),(1228,936862535235272838),(1229,1135043461982658740),(1232,1040449725315375251),(1233,66196252509633430609363084),(1236,70730683838633239379574991),(1240,1135030266030686301),(1241,129206173802669),(1242,1135039063399211180),(1243,1080987070167130256),(1247,6494024117452704669832),(1248,34156139382775536758947882),(1249,8080646800016091431062),(1250,1035947767102824487),(1251,64986551913254707258335368),(1252,1135039612953878697),(1253,70730683825120790760251596),(1254,1008919572671488015),(1255,11142315338119445266446),(1257,455612715245090992391564951686),(1261,1085492868750647503),(1262,1058466322848465038),(1263,129207784038539),(1264,12766097227253968789533),(1267,32644945066126123295170586),(1271,1085491220020134095),(1274,14020088508102268911676),(1276,1013428127551529110),(1277,68917073721254765286482070),(1279,13577366650333239574576),(1280,1040449725315760270),(1281,9187564043226247004313),(1282,85222352937094),(1285,8412710711340798976150),(1286,968388282987135177),(1287,279803768724178321057532600345),(1290,1026944424662982860),(1293,124806650757288),(1294,7464550728467797728579036809797680),(1295,1121523865866567833),(1296,1026944424931451080),(1297,874060931337305936670510252112),(1298,9187577558973267247304),(1300,6383294111765882896523),(1303,123709555318944),(1304,7969961829221534875678),(1307,3023201),(1309,8634058125577939419334),(1310,10551893412126692425745),(1311,1058466322915647686),(1312,15771033630),(1315,118211594494102),(1316,79168461332495),(1318,8855491110951476633678),(1319,9298212975316300472413),(1320,120410617782426),(1321,1026919682631073959),(1322,27808651491856696322809878),(1323,123709823754385),(1324,127007620407462),(1325,1292566082363932698),(1326,1121520016703504534),(1330,12323321301549594304543),(1331,13356005721448725102666),(1333,1121528813870252208),(1334,10551947470165694996502),(1335,8523368657784785199302),(1336,12986944727638752886807),(1341,1121528813870227632),(1342,29319698112917294823981070),(1343,14020088505352482938909),(1346,515043509127709532471063355532),(1347,1040449725517127830),(1348,12765709902292852490266),(1349,114363102093451),(1352,1139539913509396685),(1357,29319698112917294823981078),(1358,13577312604388730871887),(1359,309519165923820841466545766479),(1362,55616491349509745386070151),(1363,1040450275608510671),(1366,8412728726288929980573),(1369,1013428677374058641),(1372,5111761502066994175337067939487770),(1375,128646484713515),(1377,12685041810),(1380,8486475169637500305608),(1383,1121520017039089872),(1385,1884190),(1386,94904624852840169098043423),(1389,1139544861244621016),(1390,8412701700842472407194),(1391,1058460275534569670),(1393,1121523315976634537),(1406,1121530461929537689),(1408,72543851153076505290539169),(1409,11879637135),(1412,8707921672962785788108),(1415,5838848023),(1418,123709823779005),(1420,4612172457219889520669),(1423,104576695564619044209549341),(1424,1026919682966642856),(1425,130306826453197),(1432,34155069322960886986653713),(1442,4612208486017445355549),(1443,123709823844509),(1451,1085495067504197648),(1453,9150666051479267909830),(1456,13577366650333239771216),(1459,136903225057464),(1460,15435980854),(1461,120960977551387),(1462,1022604971449958754996294475818),(1466,118207567044691),(1469,1139543212648267957),(1471,544757697290793403921059741836),(1472,1080943078694838302),(1476,139104060407965),(1480,1139536064882999453),(1482,70427898814747242860322966),(1488,1058459725174284427),(1491,132506990485680),(1493,1058466873409249419),(1495,1121523315305160857),(1496,1026924630164873355),(1503,120960977551507),(1504,1589821252104241226),(1509,1884275),(1510,127008761258150),(1511,1135043461982617789),(1513,1040450275608019079),(1514,29319845686869884500394006),(1518,810742502202212376),(1519,8892357587952868188320),(1520,702614872076328991),(1521,927840490828922958),(1528,1026942225773822109),(1529,127558852821160),(1531,62871485144761566481203340),(1533,1085496717980852429),(1535,1121521666105204940),(1538,1121521666105114777),(1542,103915124400182),(1543,70427603630808318149271692),(1544,76473229087281614337671356),(1545,136904768684185),(1549,3579078221848289452046),(1550,932325396946477110),(1552,1139539913106366621),(1559,113808983597131),(1560,8265123242997524987979),(1561,8412701696994047139994),(1562,1035908187906162743),(1563,114363102224523),(1565,1288112508703596558),(1572,1026942225236975816),(1578,1080977166776803382),(1581,968388282986668167),(1584,1360178899908419598),(1586,990912328437547147),(1588,98416425255046),(1595,127008761233542),(1597,1040455773166624934),(1598,8412701699742960402574),(1600,1040455773166624902),(1603,1044962121573064870),(1605,127008760782983),(1606,1040450275608436886),(1607,1035951066040360999),(1608,1121528813870399654),(1613,129207784546474),(1615,123155504037921),(1616,113259361722383),(1618,62871706577752443885592712),(1619,12987070831177165439005),(1620,14631485530),(1621,1121530461661241528),(1622,225322920576877649162462814222),(1624,98967590600734),(1628,995415378779332754),(1629,65289410570967669760229511),(1631,1116991675178483767),(1632,8892375604000980631728),(1633,12322906976431257542670),(1644,1026944424327389329),(1645,1080981022584717456),(1650,7969898747490334834833),(1651,12416549017),(1653,1121528814205984944),(1658,942110),(1662,12765628834750780792858),(1663,12322861933837510909966),(1668,13355929156955920621615),(1669,16644784218),(1673,4564077006535383658608659358941318),(1674,9150666051479267770541),(1676,65894353330339971014918343),(1677,103915124400158),(1681,1044962122311016615),(1683,136901614207006),(1685,15436824666),(1687,72544182901655031775617067),(1688,896308694488260742),(1694,41875225666782005104206695762565955729),(1696,9150666051479267508358),(1701,10551749296938616569873),(1704,264946673646399610962649014289),(1705,222109000056931),(1707,106390084321065885076029457),(1708,1058466873409659027),(1709,1058466322915647623),(1710,1080992560945946667),(1712,16913465468),(1714,623994319296972082435108093966),(1715,1085496716705767594),(1716,1013428677307007121),(1722,10551974491763392094230),(1724,1925150),(1726,2031674),(1727,12765561280206010277919),(1729,8670956114573656211590),(1731,309514329630138465305269288977),(1733,16644964464),(1734,15436283928),(1735,85772108308513),(1742,1135026961186545691),(1743,981888633891168346),(1746,76171182131337843545833642),(1747,75264487757631218289139880),(1752,86446239531406310368337942),(1757,8523368657784717525126),(1759,1040450275608486038),(1760,86446239810629487265308694),(1761,69823878775441777262977166),(1763,8117414155484147122321),(1765,119310837670039),(1766,68915560912578892004532363),(1768,515045322516402917370663878790),(1771,8670987639219748421766),(1774,1134992876326101017),(1776,8264992619920727711840),(1782,9150233644879191466009),(1790,18943669410329915909079727572120764447),(1795,56825306493165181198278796),(1796,1139531116342124698),(1797,62871558931738411075223692),(1803,8080642289268698595479),(1807,68917073739274662092333259),(1808,13355924648406880313391),(1811,94909310618605151255388186),(1812,9298280541963685781730),(1817,16644915306),(1819,118761685377159),(1824,27808651527885493341773846),(1833,15436218384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2261233 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x906016860d0119 0xdc4329828510fd 0xd2c02a86c306aa 0x1f3446c839b0da2) (w 0x156c01684871026 0x15628283b10b42 0x260c37284310841 0xac120882100aa)) (q (w 0x120a02ac02d011a 0x3244189886f0402 0x14140e2887f0e3e 0x9bc1ca802d103e) (w 0x2340808055104a 0x6c41474055805a 0x406016808f103e 0x206c080814d1049))) (q (q (w 0xb4047881100aa 0xb421b808c80ab 0x38a4242405580aa 0x40628188250c5a) (w 0x18242428bff0119 0x1054281414d903e 0x53417f881f0236 0x2f2c303882b0e6a)) (q (w 0x2eac610850c838b 0x90626b835d0b1a 0x1eb43a3813914f9 0x95640f802b1866) (w 0x9ae26b83831711 0xec441285930821 0x904281826b04aa 0x11345e581c5102a)))) (q (q (q (w 0xbe42bd881b0286 0x121441587f3029a 0x13c44c288ba838b 0x46c40a83b30116) (w 0xac2818bcb0a3a 0x16345c442418fe6 0x20ac17f824109ae 0x164c3e58bca8483)) (q (w 0x15ec40d83b1104a 0x2f2a12ac3af029a 0x140c135c6070236 0xa160a682ff06b2) (w 0x2054142895516d1 0x1cd424283af04aa 0x2b7c28142559056 0xbfc480826b0636))) (q (q (w 0x166467a42859796 0x1bbc33c8285102a 0x9043a0825509e2 0x113440881c51032) (w 0x15ec40d881f0056 0x1cd40a681430fe6 0x260c34e839a838b 0x1bbc372808b12ce)) (q (w 0xebc1eb84f10e82 0x162440a824d0f96 0x173c08088e514f6 0x206c015844d104a) (w 0x7143f9814d0af6 0x2345e58607090a 0xe543a341018c12 0x30340d3848e8483))))) (q (q (q (q (w 0x8362d0820d0a8e 0x774125821306f9 0x259c3f982410a62 0x90601584210dde) (w 0x90418387470735 0x5340a183e7041a 0x16842428bcb0fe6 0x1b944c183b1072a)) (q (w 0x4042bd881b0842 0x14c2120c44d0056 0x2fe5fb80bf1232 0x14c45818919018d) (w 0x2fc04185ef060e 0xbe403d820d034e 0x7da05fc44d0056 0x1604028806f0566))) (q (q (w 0x29c0548cff0666 0x120412b87fd0116 0x195412080bf0e82 0x1ba44b386671306) (w 0xec421086ef0dca 0x50c0ae802b089a 0x5341b8857b1036 0x11ac30a81c50fe6)) (q (w 0x4042428609011a 0x318464340519796 0x95c377853512ce 0x20c3a084df0902) (w 0xac2268dc3050a 0xbfc2bd881b103e 0x2345e587f3029a 0x2fca037c1010c12)))) (q (q (q (w 0x195405185350d0a 0x14437488230a06 0x40403788150842 0x206c015844d1796) (w 0x12140e2862d0af6 0xee01d812c80a3 0x1f62037c699113d 0x182c0ec87530632)) (q (w 0x2f04277408b903e 0x11bc48182888147 0x24041d340a78116 0x52c33440a9812a) (w 0x1d243a18db1017f 0x2fe05f8a6c8203 0x140c52c83f70609 0x14cc4ee855310a6))) (q (q (w 0x20d20a1c08b0052 0x2a20a6c883017e 0x7943ac40a98116 0xbc0a1826e82bb) (w 0x50e06d810d0062 0x20aa0e2c2570fd9 0x7a4137415d82ba 0x7961b783ac83b3)) (q (w 0x7de0148031000e 0xeb41d7834b0145 0x28e01480310aa6 0xc401781d903ed) (w 0x100c17f8409021a 0x1f3a018c0db0286 0x138c0488143986a 0x10ec06d8901119e)))))) (q (q (q (q (q (w 0x22c01883f5087e 0x27140cb81c48123 0x7163db8749111a 0x22f40ecc50518ed) (w 0x7de018843f0212 0xe2418282ad1955 0xd9c4ef85710b96 0xfd404c899911c6)) (q (w 0x24421f81f70116 0x50a0fbc0310212 0x7640fb83ad06ce 0xc421f80db0212) (w 0x226c647874a83ef 0x90625480a2841b 0x2b4c10681c502ba 0x5760028c9f01ee))) (q (q (w 0xfb40ae872f1179 0x276c01781e90122 0xa44298305067e 0x42c47c83f5087e) (w 0xc421d80db03ee 0x1ffc05140918116 0x210a051c7b90f6e 0x716337815d8482)) (q (w 0x7140fbc60b1031 0x3dc0a68101010e 0x10fc01483ad0696 0x36c0858c9f0146) (w 0x23fc00283ed0062 0x1d6c08588f9136e 0x2442f3841701b6 0x21e018843b087e)))) (q (q (q (w 0x1232080c1a302e9 0x20d20bac9b11152 0x9c20e2c4ef1c82 0x206c0a688350912) (w 0x36741388842841b 0x71410684a91056 0x5d40d18157057a 0xebc35089870dca)) (q (w 0x36c44cc86730ce2 0x105c20d800507da 0x5d66bc81f70bce 0xeb402f80570201) (w 0x4c355420d86ce 0x8360ce820d0483 0x5d447f89b71331 0x3dc0438109041a))) (q (q (w 0x105c20d80db0eb6 0x10ec21f80910bce 0x73436040878062 0x36c08481c90396) (w 0x5d604580310122 0x53407b80bf02b9 0xfb405181f701ee 0xa41d6834b0122)) (q (w 0x10fc06d81750216 0x159c31e40a38062 0x28c242847f18f6 0x316c01483d1075a) (w 0x36c3ad81750216 0x10fc04885e7082e 0x202404380310876 0x1edc0ca876e8147))))) (q (q (q (q (w 0x576305802a829b 0x21c5d080910146 0x16a2043c031087e 0x19e432a81871702) (w 0x21a427786ef0dd2 0x73c4da84c9033a 0x128c2bb81dd03d6 0x1424f857114b2)) (q (w 0x17c030892f0a12 0x277404183630486 0x2460458a3f075e 0x2440df81c30ae9) (w 0x28fc01482891202 0x7fc1f989dd06c6 0x10fc06d80f7010e 0x2f2a043c08b0062))) (q (q (w 0xfcc135409198f6 0x21c01881ff0a06 0xcc452c81408147 0x10ec537851d1012) (w 0x304c4ba4175887e 0xfd428e8141067e 0x804314897483ef 0x3592100c1eb0a52)) (q (w 0xe241c389750bb2 0x172c1008a59060a 0x20c0028c811702 0x5d4003810b03ee) (w 0x36c1fa89db1202 0xebc04387bf0f5a 0x2b4c21f843b14de 0x32020fbc08b0062)))) (q (q (q (w 0x7dc2818c7b005e 0x7de043803115a6 0x140c0178c8103dd 0xc40488031010e) (w 0x34aa048c0870a06 0x12100c2df1c82 0xfb4100420d9b62 0x390468542558946)) (q (w 0x136419f872f1afa 0x9545378387060a 0x22c1fa83ed0946 0x1bbc33c820c84ab) (w 0xb0432541c5838a 0x27d404281f904b2 0x19544b68b6113fe 0x1ba43738d9d0cf2))) (q (q (w 0x13bc5ea80370dde 0x1d24419888d1a16 0x1f6c442888b1106 0xebc48081c51092) (w 0x29c1f6820114de 0x142a042c08b07ea 0x342c15686270b96 0x36c003810b1a56)) (q (w 0xc421d80a30122 0x226c46a866a838b 0xaec14c874083f3 0x8362d58d2f04ae) (w 0x2094460829915a9 0x7746438535041a 0x52c5008083092a 0x22d401b88bc83bb))))))) (q (q (q (q (q (q (w 0x140fc84a903ba 0xd2c35086550d22 0x29b405f86730cea 0x12a401b884283bb) (w 0x2a20fcc8351afa 0x7e405f81dd0696 0xfd405383ed038a 0x7dc0488255010a)) (q (w 0x10ec21f80870146 0x22d2053c0f70062 0x1fc01b881b0952 0x138c01a82df1a56) (w 0x95404280a7075e 0x21c05181f70122 0x3dc018843b087e 0x1747058304806b))) (q (q (w 0x240404a80a906b6 0x1fc16f40858116 0x189c2e58c81010f 0x21430283d9055a) (w 0x42c01a818b0056 0x10fc21d80db000e 0xd6018809107ea 0x4e0098109193d)) (q (w 0x12a425180371169 0x247c45e8d2b0402 0x28c21d83ed01ee 0x4c04883f502ea) (w 0x36c01881f7006a 0xc404883f5119e 0x5d406d81430116 0xc404883f5006a)))) (q (q (q (w 0xfcc0ac83aa8027 0xf040f240358116 0x2aca01ac0350756 0xa40858099079e) (w 0x10fc21d80db006a 0x26201ac0130062 0x10fc56f853b035e 0xd4014810b0062)) (q (w 0xd604580db0026 0xa401a83cf0131 0x189c24240298026 0xfd420c84fb05c2) (w 0xeb41e381591892 0x10fc21d80290756 0xa604580130062 0xabc27f841702b1))) (q (q (w 0x1c085808b0362 0x10ec00980db0052 0x28dc6ab40138062 0x36ec0a1402993fe) (w 0xd6022826e8063 0x23f2022ca2309dd 0x216045843d08be 0x2461b281530941)) (q (w 0x5ca04cc01307dd 0x3bc051c101099e 0x141c6b3830505d2 0x17c02b8bcb0cc2) (w 0x22c55381a300c2 0x1860d180a280af 0x20e43a78d87117d 0x28e3de88971112))))) (q (q (q (q (w 0x276c5e580731179 0x22c55380570752 0x4c5538bca80af 0x1672053c007021a) (w 0x45407685fd0a36 0x2a60bc8173084a 0xb242fe80ef00c1 0x186561859d05a2)) (q (w 0x22d401583bf0099 0xb7c31d8d2b1ca6 0x2546bc891f010e 0x13441540db80d6) (w 0xac40d88191022 0x28c30781438f5a 0x36c61b89bf075e 0x68c0308c13041e))) (q (q (w 0xb4416489b3001e 0x16c11f40a38116 0x2a2c0328da480b7 0xb6c168805b0146) (w 0x9dc26e40a39366 0x26d407781d502fa 0x2a2c032857111be 0x36e045805b00be)) (q (w 0x6041c683870aad 0x16c06d80a902f2 0x4c55386610a0e 0x274608405b8116) (w 0x141c051805b1722 0x3dc02b80a70cc2 0x264553806d0346 0x43408580130122)))) (q (q (q (w 0x198202bc08b000e 0x15c1b38507014e 0x1c0868013154e 0x25545e584ce80af) (w 0x68c0b98101095e 0x16e045807706b6 0x23ac02d805f0109 0x464090846b023e)) (q (w 0x42c086801300ae 0x167202bc08b000e 0x55c1688ac3179e 0x68c0a984850036) (w 0x2b202dc45f08d6 0x68c4d1810108d6 0x16c04588eb00ee 0x42c086843b0232))) (q (q (w 0x50a02dc057000e 0x4dc01f86b10c16 0x6c49f81a5001e 0x40416482d1059a) (w 0xbe403b89a302e6 0x50a042c08b0346 0xf6402640918006 0x35846be897d1a16)) (q (w 0x6c27c89770c0a 0xf940d180910c16 0x15c07b810d010a 0x1c085805b1826) (w 0x2760458aac8123 0x2441f98bf1111d 0xbac168809d0d62 0x83c104830507ca)))))) (q (q (q (q (q (w 0x2140d18043007e 0x3dc086805700b6 0x22c003810b023a 0x2460458bb0810b) (w 0x9a204ec4070035 0x2440b9807500e2 0x68c08e80851b9a 0x21604580070216)) (q (w 0x21409b8a290349 0x16c003810b0346 0x185c5e540858116 0x6a45e540a38036) (w 0x141a053c08b0a06 0xda405386450e42 0x1ac1c083050146 0x8bc2b9809b02f2))) (q (q (w 0x22c0d182eb00ea 0x17460980a88147 0x68c0ff85d71c12 0xd7c6c180a680bb) (w 0x5b424f40a7800e 0xf9c70b83488153 0x2a40bc84bf17e2 0x3bc08a805d014e)) (q (w 0x3b4007820b10f2 0x22c0d1811705d6 0x29e609848480bb 0xc141a483151179) (w 0x13ec609807707ce 0x174053801b02f2 0x28c00788790416 0x15c0d1810d05d6)))) (q (q (q (w 0x3b408a811700b6 0x1c085808501de 0x24ac45e405d8116 0x153c45e40778416) (w 0x1c0f780770422 0xc542a440778122 0x13ec1f3809100ee 0x87c03540778346)) (q (w 0x1b52051cbab06be 0x258468587570d32 0x25dc3028e3312fa 0x15a430585ec8153) (w 0x2a41b0806b0726 0x50c1f3809b0a42 0x28c0a180870d62 0x13ec3588077060a))) (q (q (w 0xb440d180f70136 0x4340458091059a 0x45408b805b00ae 0x1c08580ef01da) (w 0x1740b5816f1586 0x1a6432d406b810a 0x25846858d8b1ac2 0xfb43028e3312fa)) (q (w 0xb440a182bd00c2 0x21a030c3af090a 0x50c2b88061175e 0x18c1d789b5093e) (w 0x26fc05e87f509f6 0x5bc0b5806b04c2 0x17416882cd0122 0x68c07b8085022a))))) (q (q (q (q (w 0x16c02b80070216 0x1ac4054814280bb 0x182c3a2808680c3 0x304c358814300c2) (w 0xfc107820309f6 0x2440b281a5026e 0x68c16882cd02d2 0x38ca030c08b02a6)) (q (w 0x342c6be86f3003e 0x29c60988bd12c2 0x9340028ca10d62 0x59c27d806b85d6) (w 0xbac104820b026e 0x1de0d182a910f2 0x602042c08b04bd 0x1ac05483930a8a))) (q (q (w 0x8ec2b9823707ce 0x55c27d80ed001e 0x182c043801b0de6 0x22c0d182eb091e) (w 0xab4056815680d7 0x1840a981a3022e 0x42c02b805b00ba 0x1dc03580f7000e)) (q (w 0x54c032805900c2 0x3dc02d805d00ce 0x15c003810b021a 0x3c29f86f880b7) (w 0x97430580870156 0x2440d182eb091e 0xb400d405d8116 0x121403a80ab02fa)))) (q (q (q (w 0x17408b82ad034a 0x17604581a30122 0x12142f685051391 0x24aa030c1d1117a) (w 0xbac16880610a9a 0x744154826304ee 0x15c02d81a300ba 0x15e003810d0216)) (q (w 0x1f3c15686050dd9 0x72a02dc0570212 0x22c0fe405d8212 0x9742cb406197f6) (w 0x1ae0d58a2e80cf 0x254a03ac08b0609 0x22c4ab40778116 0x28e04588ea8137))) (q (q (w 0x27ea053c08b1415 0x22c4b440a98116 0x436045844281b7 0x285208ac08b02b1) (w 0x22c47e41198116 0x47e04585e4823b 0x3a008c08b0021 0x22c005400f8116)) (q (w 0x4860458bfe8017 0x9920acc08b17bd 0x22c46d41678116 0x5be0458bf082d3) (w 0x188a0bac08b1809 0x22c49341a98116 0x7160458adc835f 0x3c20eec08b18f9)))))))) (q (q (q (q (q (q (q (w 0x22c4ac40f18116 0x7be0458cd883cb 0x276a0fbc08b12a1 0x22c17b41f98116) (w 0x8060458cc083fb 0x1afa105c08b0d59 0x22c1a9420d8116 0x84604586c0841f)) (q (w 0x1bda10fc08b1b85 0x22c619422f8116 0x8ee045870a846f 0x1c8211fc08b1c3d) (w 0x22c51042558116 0x966045893e84af 0x12d212ec08b057d 0x22c07d425f8116))) (q (q (w 0x996045870881f7 0x14ea135c08b0f29 0x22c34542858116 0xa360458b208513) (w 0x90a147c08b1201 0x22c46742438116 0xad60458a528567 0x237a15bc08b11ad)) (q (w 0x22c45642bf8116 0xb6e0458a1e8597 0x1c3a089c08b0225 0x22c0fd42e98116) (w 0xbde045856c83f7 0x257a115c08b0455 0x22c23e43058116 0x6b604581ac8613)))) (q (q (q (w 0x1262181c08b0605 0x22c171430b8116 0x79e04581e685c7 0x71a189c08b0c31) (w 0x22c15841c78116 0xabe04582ae8563 0xa0a180c08b0601 0x22c09e42838116)) (q (w 0x3f604580fc827b 0x135218bc08b09cd 0x22c0c0431f8116 0xb9e04582e68303) (w 0x114a081c08b0205 0x22c1e443298116 0x1b6045806c865b 0x58a05dc08b0175))) (q (q (w 0x22c44341638116 0x69604581a48663 0x202011c08b0045 0xa43e340818116) (w 0x1f045c087b70f7e 0x36fa014c73b0f72 0x213442a876908d6 0x181407b80f9108a)) (q (w 0x1b2c0c384cd0c1e 0xbbc38387050cf2 0x22e1768611108e 0x38a467584c10429) (w 0x2a9c0098dbe842b 0x239419bc1210667 0x5bc0a88176867b 0xbc41778490867f))))) (q (q (q (q (w 0x29c07b8bd485e3 0xd06710884e814f 0xbc442480230a0a 0x133436389870e02) (w 0x20b417982ef05da 0x1fdc043860b0f62 0xbb4308884685db 0xbc6231833285db)) (q (w 0x20c282808b0681 0x1da4429811b032a 0x11ac090845d1096 0x211c199831b08c6) (w 0x182c302861110aa 0xbcc17780870c1e 0xbb4422882d0fee 0x18bc15b408b8f62))) (q (q (w 0x46208dc5050666 0x281452842ed870a 0x128c1d780a685df 0xbce00d8ace814f) (w 0xd06199816912a9 0xc6c199845b0239 0x22e0458812823b 0xd1628280090d19)) (q (w 0x19742e683770351 0x17a428282fb0bf2 0x56410d87248693 0x28403a81a907a6) (w 0xd24201811d0036 0x141464585e9068a 0x1c5a004c0070012 0x175430e807506fe)))) (q (q (q (w 0x243248545046a 0x7a42f482050a0a 0x100c346400983b2 0xc4418a836b001a) (w 0x141464d86f300ea 0x17343b041d98012 0x81628281d90bf2 0xcc0de83670be9)) (q (w 0x167c0e787630ab2 0x1c19140338a0a 0xfd401989ef06d6 0xc2c37985b507f2) (w 0x17ac17d80091936 0xce102850503b2 0xce01985050d19 0x341b5839f0cb9))) (q (q (w 0x2464d86f30066 0x2b6a019c50503b2 0x7642f580330ba6 0xce2828c9b0616) (w 0x13dc27d83351601 0x18dc00d862083b3 0x1cf20ecc1d90bd6 0x1dc03a809b0ba6)) (q (w 0x161c28281d90622 0x1de004858d0616 0x34620ecc1150cf9 0xd6403a42058872) (w 0x2c54321421b8622 0x14c0ec821b0a26 0x2428280770bb6 0x2b3c30e85f480ef)))))) (q (q (q (q (q (w 0x141410283fb023e 0x81627b80770012 0x86c584851305f2 0x14c004850503b2) (w 0x2c241cf84f683b3 0x76417f862f0bd6 0x766004850500a6 0xf8a10dc5050cb9)) (q (w 0x194c4f7821b0cf6 0xbec17f862f0bd6 0x7642b580770a0a 0x7445f9421b8066) (w 0x81211ac2770a0a 0x76403a838d0712 0x348c10042058436 0xbe45e683390ca6))) (q (q (w 0x15ac03b80090a0a 0x2610d803303b2 0x141403a83890265 0x86c0ec8009040a) (w 0xce1f980748013 0x1de24f8bbf02a9 0x60a099c44d09d9 0x295c08c415594b6)) (q (w 0x2284042875883b3 0x1f1c6ee81950326 0x1e3c548830a8327 0xc2c64642018a0a) (w 0x19c28b420580ea 0x6a42c4867d0b12 0x187432440678a0a 0x112c0ff80670353)))) (q (q (q (w 0x18fc185821f0bd2 0x2f4c1908c8b0142 0x3452033c505000e 0x150c3e882f90d12) (w 0x8142c6805306b2 0x28628280cd0402 0x341ff8111023d 0x14dc11a40cd8a0a)) (q (w 0x7446a0411184ee 0x81417c81110bda 0x334282868d07ea 0xfd4222411180ce) (w 0x44208fc30b040a 0x1a4029811f0b12 0x326c03380cd037e 0x1dfa034c505023e))) (q (q (w 0x31dc34684390f0a 0x47c033800d06c2 0x44605080690a0a 0x9d40f581cf121d) (w 0xffc11384db0e8a 0x19c0348111037e 0x284282811f1936 0x1162bc804480d3)) (q (w 0x293a050c32f16f5 0xf82088c4a3006e 0x10bc278411f8bba 0x114427841bf8d9a) (w 0x286050830483d7 0x14142f4843f09b5 0xc840f4420180d2 0x2d6a017c067005e))))) (q (q (q (q (w 0x4541f240678636 0x28bc5b385d503de 0x11dc156822109fe 0x22c35c41b18362) (w 0x7be045868083d3 0x782102c08b0501 0x22c25941e18116 0x6604580188437)) (q (w 0xdea07fc08b01fd 0x22c14f42218116 0x22e0458222844f 0x7b202bc00d00ad) (w 0x65c2c141ed9276 0x27604e8cb88447 0xac2094c1970251 0xc4428c4235879a))) (q (q (w 0x22040b482f48503 0xc743a0429f87ee 0x772158c8251036 0x12ec19641dd86ca) (w 0xa02157c2af03ee 0x3194137825703ee 0x319412b81f7141a 0xd045e541f786ca)) (q (w 0xa061b285d7093e 0x763a0801d1021 0xe3443f87cb0c22 0xe8418882f700ea) (w 0x77404a80050802 0x34202808d03ee 0x128424f84170502 0xd425041dd86ca)))) (q (q (q (w 0x7940ee403586ca 0x3420280350802 0x128424f84170502 0x21c016403586ca) (w 0x17c121896b0a12 0x2f2c01141dd806a 0x17c1b280070c8e 0x1e0ee8507006a)) (q (w 0x7765e5802304dd 0x82c00e41e58a0e 0x8ac15f81f9022a 0x1443f8611053e) (w 0xea41d688dd02a6 0x1bcc02f8a01011a 0x1c01a806506ca 0x1c500808d0c12))) (q (q (w 0x1e1b2803500be 0x70c0038d591bad 0x127200ecbbf000e 0x5442d9403583fe) (w 0x17cc222894d08ca 0x8340c9878100be 0xe430d406583fe 0x5443ac8719129a)) (q (w 0x22842d9819702de 0x1e3c52380a308ca 0x62c0ff8065041a 0x1960c987810f8e) (w 0x96c3f882cb1215 0xe403d80bd04c2 0x22842d981970eb2 0x28ba0fbc7c70316))))))) (q (q (q (q (q (q (w 0x116403a81f708ca 0x1e04027818b129a 0x2f3c05941f78326 0x2ce073817d0202) (w 0x2cc00d838704d5 0x16cc0cb875900f6 0x1d4232846b1142 0x7dc1ff8a47088a)) (q (w 0x1e0402787c70316 0x3582027c0650326 0xffc222806588d6 0x38da059c1930f02) (w 0x13c059894d00ca 0x20aa027c1930f02 0xde2027c04f0c16 0x72032c72f0f0e))) (q (q (w 0x5f200ecd5b06c6 0x682059c07905aa 0x1a6c48841938762 0x3fc04541f78952) (w 0x57c1b9839a81ff 0x82e610882282bf 0xaa106cbe10f5d 0xfa2121c19512ea)) (q (w 0x30c54280490c72 0x1ca061cc5b018e 0x30c147807388ba 0x349c03c825b0c16) (w 0x62c64f802b0556 0x17542a780748187 0x1cdc313862b1962 0xd0c2ce42818242)))) (q (q (q (w 0x321c03f427584ea 0x9840638c0f0406 0xfa41ff82751962 0xa041e2807b04fa) (w 0x6ec06185730c16 0xac0c58c9f1b1e 0x30e121819509ca 0x155406a819f1211)) (q (w 0x83c37c82f90f8e 0x32c468d8d270502 0x22e430587c1049a 0xac68d82eb0a7a) (w 0x363c3d581bb0186 0x654693818b09ca 0x2db439440d58486 0x8c17386310a02))) (q (q (w 0x864312814d0bba 0x16c42a387c1072e 0x35e4043804b0f7e 0xbac15e893702ba) (w 0xac69380d504c2 0x1eac0dd80c30f66 0x90c2728c9f1b1e 0x374206ac1950316)) (q (w 0x48435b82fd0cc6 0xb9c263816f0a0e 0x1cc5bf801b0046 0x1e412d860b029b) (w 0x363c06a81d5059a 0x62c12180c3193e 0xbaa061c4e50056 0xb8a06ac2610556))))) (q (q (q (q (w 0x2a7c4e082070a02 0xa1c3bc85790432 0x1e043bd85550952 0x14d42268467049a) (w 0x1d9c175820f0a7a 0xa9416486f90e6e 0x5743b7818b03a2 0x139406180011b1e)) (q (w 0x46c3bc4195800a 0x9141d882190ed6 0x189422685dd09d2 0x1404385470a42) (w 0x67e37387670556 0x8b40cf868f0ef5 0x1d9c3c0814b0952 0xaac06a82bd05a2))) (q (q (w 0x62c0ca8bdd04c2 0x1d7464f876f0056 0x30c0008d8f02ba 0x6b46c6419589ca) (w 0x1cc0a68b7f051e 0x754166807904b6 0x40c5815d032a 0x30c6c784e5193e)) (q (w 0x40a3802a8003 0x943b840018186 0x98c4aa84b0804b 0x118423182e903fa) (w 0xf34499815901c6 0xbac2b98de08187 0x1cbc249874c81c7 0x31c6078a850092)))) (q (q (q (w 0x1cc159828f16fe 0x225403c860b029a 0x25f407182a505b2 0x12601580010316) (w 0x92a0a3c2ab12f9 0xb1c15c829902fe 0x18c439989670cb2 0x247c2a386250bba)) (q (w 0x1ee401584f303e2 0x8640c582eb057a 0xb444be88a11132 0x62c0a382eb106a) (w 0x56602480050002 0x31a20bfc5470401 0xbc034817f00ae 0x44be891f0d0a))) (q (q (w 0x1240c582eb05a2 0x4024814702b2 0xa1c6d34049810a 0x27320a3c7370df2) (w 0x259c280824705c6 0x169c10c871b1382 0x14d42aa889903e2 0x1be40a3820f08ce)) (q (w 0x1444d82a50e6e 0x182c4be88350592 0x98412d8085112a 0xac024824d04ce) (w 0x63442c40498002 0x4643dd8a56810b 0x6e43dd415988c2 0x7b4042815909f6)))))) (q (q (q (q (q (w 0x12400080250316 0x5660ec84fa810b 0x13fc6b4860b0205 0xac042815908c6) (w 0x12602481ed0316 0x134425f82950509 0x1b40c5817104b2 0x2160248c9f0332)) (q (w 0x118c3028ded0f89 0x12464f808509f6 0xac0c58001004a 0x96414a81708003) (w 0x9dc0e88d12804b 0x42421284dd1246 0x40c11d8115020e 0x12623284ff09f6))) (q (q (w 0x2160c5800102ba 0x4042860b063d 0x722042c02b0316 0x1b9a081c10900ae) (w 0x224442084e9045a 0x227c3e2869911a2 0xdfc0e2860b0c0a 0x11ac23480a3075e)) (q (w 0xa440b58125089a 0x40c0968165026a 0xaa415e82d1138e 0x2141308879007e) (w 0x4560c5802b0002 0xb2c03d891b0fc1 0x16fc05e80c5034a 0x55c0778123022e)))) (q (q (q (w 0x2cc00840bd85d6 0xc3c04f40b381ce 0x5e403d807100ea 0x45c71b895b0892) (w 0x55c05e80ef024e 0xb4417582a30166 0xa8c03c87f0813f 0x1fc2059c2eb02f2)) (q (w 0x13a062c2c9059a 0x13e4ad805f020e 0x13c03c80d30179 0xbac05982a30fe2) (w 0x408a809f018a 0x17c05e404f8316 0x1e40bc815b01a6 0xbac15187dd00bf))) (q (q (w 0xb3402f40b39b3e 0x12a407182a3112a 0x4042804f0166 0x13e25181150316) (w 0x72c0be81271c6d 0x182c011405f80f2 0xa8c02f80b39436 0x38e0a9815105d6)) (q (w 0xa8c092c0b30055 0xf6c0e541658002 0x5440a980e302ca 0x13c25181150056) (w 0x38e000818b05d6 0x112419a830f0335 0x48c08b82cb00ea 0x1e403880ef024e))))) (q (q (q (q (w 0x38c0bc8dc700f6 0x128c0c5800105d6 0xb2416680b281c7 0xac02780e30167) (w 0x2cc015404f822a 0x339c17540b3822a 0x38e000818b0166 0x11642df816f00bd)) (q (w 0x31a01cc1cb0072 0x5cc0b781231236 0xe402b815302f2 0xbac00080e300f2) (w 0x339201cc18b0166 0x41c073833f08d2 0x62c00080b30072 0x37c09584448073))) (q (q (w 0x1e40ad8e0704be 0x3408380e70022 0x34f44ad80c0801b 0x1d40a7828f00f6) (w 0x11243f48417013a 0x329202fc157088a 0x17c051812b02d2 0xa3c063405f82ae)) (q (w 0x286a04ec16d013a 0x2f42f6895b10e2 0x1114203809d013e 0x17c07781270246) (w 0xa8c0068923055a 0xa8c006805b05d6 0x62c000808505d6 0x1f52006c039022a)))) (q (q (q (w 0x624049868d0026 0x182c36b8673000a 0x52c0058a1b01ee 0x47c357405b8bbe) (w 0x250432c872904e2 0x52c50d8d7f0dc2 0x5742d6405f8bbe 0xfb4222846b1336)) (q (w 0x286c44a805b00be 0x71c6cf8ac3018a 0xb241668d1b0122 0xe400682bd05a2) (w 0x214000802b009e 0x424552400d822a 0x17dc135801a8073 0x5cc26b80dd052e))) (q (q (w 0x11ac051833f01a6 0x10405880b50172 0x3b408389c70262 0x5a4545801a8083) (w 0x9e42fb8296809f 0x11a40a9814f009e 0x4c40b9817d08d6 0x1040e6805700e2)) (q (w 0xe615180ed0072 0xc42b786551439 0xfb429a8d7f0dba 0x17b426d846b1826) (w 0xa343f884a9049a 0x4400780f11436 0x44c65f40318016 0x4943ee815d0062))))))))) (q (q (q (q (q (q (q (q (w 0x177c3698cb1112a 0xac00080850072 0x96c13381150316 0xfb426d4031801a) (w 0x1f74254815d00be 0x31450d8895024a 0xb2468d81c71586 0x96c01882bd05a2)) (q (w 0x2140158115001a 0x32c40c88894801b 0x6444be40318dc6 0xc412d82eb055a) (w 0x62c042800d10f2 0xab442c40398002 0xc40c5825b05d6 0x34042800110f2))) (q (q (w 0xbac15689750072 0x62c43c803104b6 0x3404280010056 0x201a020c2d90073) (w 0x189c19985350bba 0x11ac60987c10b62 0x25d46bc80870096 0xb3c2d9820d096e)) (q (w 0x1ee401c80010056 0x1040068783010a 0x13e23587868083 0x4dc37d80e91585) (w 0x13c4ba405b81ea 0x3465882d70056 0x182c00080410072 0x1cb444c40418056)))) (q (q (q (w 0xb5c027897c80bf 0x4006815d0062 0x1c62038c039010a 0x279c25189b10696) (w 0x1e5c02f81f10d4e 0x247a048c5b31136 0x8c411e80910b6a 0x4ec0028071059e)) (q (w 0x2140068797106a 0x5740208039057a 0xac2da808680e3 0x18c43898a9c813b) (w 0x304c2ee87910a6a 0x11ac15686770666 0x17c2bc8859010e 0x8c411e85b3013a))) (q (q (w 0x214000802b059e 0x17e0c887a1057a 0xc416b804f10b1 0x4038819100be) (w 0x10401c8085001a 0x149c564404182ba 0x117c1fa867b0882 0x16dc5d385bb04ba)) (q (w 0x57401c823d0d6a 0x13e000804104ce 0xaa44ca80a300b5 0x13c01882d7007e) (w 0xe40ae804104ce 0x21400680010316 0xa4c33b80aa8063 0xac0c5826705d6))))) (q (q (q (q (w 0xe600080310546 0xa8c0c8867710b1 0xfe00680010062 0xfc296860b0685) (w 0xfe018800d0056 0x5141d2867712f9 0x25f2020c0010546 0xb143058091028e)) (q (w 0x20d409d80410b66 0x744015803f0f2e 0x21400680390062 0x182c153400d800a) (w 0x4015897508d6 0x20d2006c031001a 0x744134802b0096 0xa8c16482eb03aa))) (q (q (w 0x214006819d0316 0x12c3a140318002 0x12c3d74039832e 0xc40158039007f) (w 0xbac0ea81d104d2 0x214006819d0592 0xc60c580010546 0x424165803b0015)) (q (w 0x41c02b82408073 0x214006819d0002 0x4b410482ea8077 0x34c408640418552) (w 0x104008807d0662 0x21d401d824101be 0x62c0bb817d00b2 0x214006819d0002)))) (q (q (q (w 0x18141ec40118062 0x13e098846b0083 0xac0e380598552 0x4416680390076) (w 0xc4042800d033a 0x13a02dc18b0002 0xac02d8241034a 0x4416680390076)) (q (w 0xc4042800d033a 0x902008c18b0002 0x13e0ce815302a2 0x13c08080eb046d) (w 0xb644e9812d0086 0x62c16680390076 0x214006819d0002 0x1d2021c0110062))) (q (q (w 0x4bc01e80271386 0x42401c807d0146 0x10c0bb817d009e 0x674000818b0022) (w 0x460188085001a 0xf623481091975 0x4bc021c33b0891 0x5bc234803d0076)) (q (w 0x340ce80010316 0x10a008c011010a 0x164023403d88d2 0x4015818b007a) (w 0xf601d8085001a 0xac021c2ad0081 0x62c01d803d025a 0xee0008085001a)))))) (q (q (q (q (q (w 0x4411c887502e5 0x62c0188039059a 0xec042800d033a 0x10c17540118002) (w 0xec01c82cd0022 0x674000802b0316 0x460188085001a 0x2e005800f0481)) (q (w 0x2e52007c31500e9 0x11ac60982ad0206 0x112401383468073 0x15c02e4027826a) (w 0x304c01c800b004e 0xc40c5846b055a 0x674000801101ce 0x8da000c085001a))) (q (q (w 0x4020400b86be 0x6042800d0056 0x46405d802509f5 0x464c78324801b) (w 0x7a2012c09913f1 0x3414240318ca2 0xe62c685d8801b 0x68201dc0010de1)) (q (w 0x24c0fb888b03fe 0xec441d803b000a 0x21bc46288651182 0x11ac15686cf0666) (w 0x182c2af86f11c66 0x68201ec7bf1046 0x41c0e140418126 0x293c1c185d88087)))) (q (q (q (w 0x128c1d7852512aa 0x19c437284ed09e2 0x140c3df80f9030e 0x117442982b70106) (w 0xccc18d8337089a 0xf43bc88230076 0x952023c6f10abe 0x13e09081e705f6)) (q (w 0x23041d880410f7d 0x20ec305804b03fe 0x2194411803b0de2 0x442020c005008e) (w 0xec507840b089a 0x1040238865000a 0xf43bc882301f2 0x208c025883a8077))) (q (q (w 0x230401d87be807b 0xee411860b007a 0x151406d403d9c66 0x282020c0370e5e) (w 0xec44c40478a0a 0x15e47388828077 0x20443c584ab0869 0x2343088ca91036)) (q (w 0x41402a881480b3 0x19e437281be80ab 0x10dc2d1405b8ce2 0x1a4046405d8862) (w 0x31ea02fc0f7020a 0x1c3451d4071837a 0x216139891080fb 0xfb454385f30085))))) (q (q (q (q (w 0xd2c04182b70cde 0x14641d582ff0f3a 0xc6c19989cb12aa 0xccc18d82ec8087) (w 0x2662bb85b48123 0xca033c0670665 0x2e0a9849d0016 0x17742b0850107c1)) (q (w 0xce10b89070afa 0x27643f86050059 0x2a6c0e183af0aa5 0xccc22681391342) (w 0x20412a409f81ee 0x1c62040c4b90976 0x2861998081047e 0x52c11088850c95))) (q (q (w 0xa3c4c580748147 0x23240c9889e80eb 0x12345ba86c48163 0x19cc33889870dca) (w 0x30bc52a40b38952 0x2a205ac4a9009a 0x2a611d83a906b2 0x2e60ff8a47045d)) (q (w 0x2c24571858b0569 0x14143a280610616 0xca2030c53f050e 0x21ec4c840bb81c2) (w 0x204205ec741102a 0x20ac145881903ee 0x22e04584ec8183 0x1e2c1a7814f0415)))) (q (q (q (w 0x20ba062cc1b0fde 0x152c0c040c78a2a 0x34e2dd85bd0b12 0x1bbc33c8161030d) (w 0xda06dc6e51306 0x30ea01bc0390242 0x113436684450cf2 0xe61d885ef0736)) (q (w 0x95206ec1670081 0x37e17c82fb08ce 0x61a070ca5b0309 0xb4a02dc05d00b6) (w 0x128c0db405d8be2 0x4e44a480d717aa 0x5ec2ea825514a2 0x198c30f80f70a4e))) (q (q (w 0x8c0ff84870f1e 0x3e409c8a9a81af 0x11ac090876714a2 0x7fc06380d7089a) (w 0x105c27040d7805a 0x111427d8a2f001a 0x32071c0f70e06 0x38c28881ab00d6)) (q (w 0x1ae6e08004801b 0x2cc43ab81b302b1 0x362c685834f1156 0x2ac719860512c2) (w 0x21fc24280090036 0x3a66fe800481cf 0x205440880eb9046 0x2407380ed9032))))))) (q (q (q (q (q (q (w 0x95a073c51d090a 0x3be0d984fb0372 0xd2c1448b310ead 0x127424d85050272) (w 0x362c0ff80230102 0x2ac04e896110fe 0x20a2040c0e7090a 0x121404080f1813a)) (q (w 0x170c287408181ce 0x2f2073cb45095a 0xc5c172809b0b2a 0xfb418380e71056) (w 0x20642bd84450892 0x182404680d10f16 0x336c05b40e79022 0x26c2ca8acf017a))) (q (q (w 0x1714415831705ca 0x19cc350898712da 0x185c07380f70a22 0x20443c58609011a) (w 0x182c068857b1032 0x4f4006409b8102 0x227437e400d88c6 0x264439c87490ea2)) (q (w 0x8643cf40b78736 0x257414c80af0576 0xfb40028093092a 0x139405b83070882) (w 0xebc09e80e30012 0x6cc5a388a9159e 0x1a84231801b09f6 0x19d436486910ce6)))) (q (q (q (w 0x26c308808d001a 0x1e42057c04b0102 0x216c43688650b82 0x2d1c09e8009015e) (w 0x261c35084630036 0x234006867312da 0x2be040809b0c22 0x20ec4218b1f0f19)) (q (w 0x261c0578833105e 0x3409e8b470ce6 0x184404684630036 0x3b404d80090102) (w 0x3628e809b0012 0x13e0ff85e3009d 0x177410980990c61 0x141402a864902aa))) (q (q (w 0x1a8409d8e27058a 0x1d1c1e5867312da 0x1d9204cc8110f16 0x209455f808f07e2) (w 0xb9437584770e82 0x26441580fd062e 0x13c04686110006 0x13e0068081000a)) (q (w 0x157447b40998c16 0x2b3c1d787ef0696 0x18c410984a30aee 0xb142e181550c66) (w 0x3443c5813b0542 0xd2c2c784ea8137 0x2cc410885fb157e 0x12f4412864d000a))))) (q (q (q (q (w 0x19d4348852105ca 0x15ec0778741147a 0x2044068878b0276 0xc1c2ca839a815f) (w 0x111422484a304f6 0x26c2e180f70c66 0x2bc41582a1058a 0x25b43648609011a)) (q (w 0xa2c51e86730cea 0x1e2c077813b0e82 0x3442bd88151022 0x204006804f0132) (w 0x103c195894e801b 0xd3401984f109de 0xffc13b8c311986 0xe6c1cc83070882))) (q (q (w 0x2b541b980568067 0xa640ef80330576 0xec10c89cf04da 0x1a4436486e50ff2) (w 0x19c4350870112da 0x1db404986730cea 0x1cdc025800d000a 0x198421f8c768067)) (q (w 0xcc034802f0a0a 0x9b416180a28067 0x77c3fc82bb058e 0x1b240da829903c6) (w 0x19cc33a86a30d42 0x12c3b680930432 0x13e006803b000a 0x14140d48dcb0a55)))) (q (q (q (w 0xce019804f00d2 0x8142bb80531499 0xd2c4b686e509da 0xedc1dd86730ce2) (w 0x29b402684a914aa 0x217c42e886d10ce 0x1854006803310b6 0x1dd42c240338096)) (q (w 0x1362e880cb0cda 0x195c365815f03e5 0x1404989cf0d26 0xec07b8449060e) (w 0x33f44a18420809f 0x1e043bd814b0952 0x113423589450ee2 0x9a027c03b009e))) (q (q (w 0x304c5f181a30ae6 0xa9c5d782ad0f22 0x21b43b5801908d6 0x13c42f885d0fa6) (w 0x17c07c829d0536 0x34025803301ee 0x20f200cc01b009a 0x96c12480c7008a)) (q (w 0x9e39b85210bbe 0x1b14377867900d5 0x1d0c01d8027089a 0x20cc254882f0446) (w 0x20d400d804d1086 0x23bc0024033801a 0x20bc0198061107a 0x13442188330952)))))) (q (q (q (q (q (w 0xce00688350036 0x209c23580270e85 0x17c07c803b0ece 0x20bc42184a90066) (w 0x13400688351066 0x663aa80190036 0x169471985350bd1 0xc942bb8cc3060e)) (q (w 0xb4400286430126 0x158c32a86c910b2 0x60c5ea867500de 0x9e4be83b11a16) (w 0x230c1a786a50fdd 0x22ac1d8802700be 0x25840568d0b1b16 0x344be80ab0c0a))) (q (q (w 0x113405d40198032 0x50c36283af18aa 0x9e40c881b1056 0x147401386eb01d5) (w 0x29b433886e5102a 0x3a2013c8111032 0x33428540338a3a 0x116282802f00d2)) (q (w 0x31540028a6518ed 0xbc2828045008e 0x9c43f8033007a 0x206c53686750d92) (w 0x9e40888151032 0x1474017c06901d5 0xce40888151032 0x20ac022c2d1041d)))) (q (q (q (w 0x1640478831055a 0x206440d8033011a 0x6401380f71022 0xbc43f4033801a) (w 0x147401380f70066 0x204440a8819001a 0x9e30580198032 0x9ec25484471049)) (q (w 0xbe1f680511056 0x315400280110b31 0x1124183802f05ca 0x14440a8819088a) (w 0xecc29f8b568023 0xbe40a83af18aa 0x24c062805d0905 0x128c255878b000a))) (q (q (w 0x3dc017814317aa 0x182404686170022 0x204402884850a42 0x206c40c881510f6) (w 0x460068019004e 0x111422483f3001d 0x21fc0ff80b0801f 0x24c04e8d7d0096)) (q (w 0x44305800d000a 0xe43bd401992c2 0x11ac18382150ee2 0x79c3c7844b1646) (w 0x2340ff80dd01be 0x3dc02f810501f2 0x440028093001a 0x3422013c60b0032))))) (q (q (q (q (w 0xce41a88a10466 0x35c6ae859b139d 0x4e410a80330326 0x14145288b230076) (w 0x37406f81e70a02 0x1c0434881ff0046 0x19cc33a808d0d42 0x24c01381870c22)) (q (w 0x640088005001a 0x11ac3c740278c16 0x41407c808d0ed6 0x3940ed403381ee) (w 0x4e410a82190306 0x14145288b230076 0x37406f81e70a02 0x20bc00281ff0046))) (q (q (w 0x182c01380330eaa 0x66008800d0032 0x19e42518b6b0309 0xc9406d86cd09de) (w 0x1f3c1af80050e8e 0x1124222830707fa 0xbc40a8bd3001e 0x4407b8735001f)) (q (w 0x3440d848500a2 0x5408540278032 0xff435d810f061a 0xdd422081ef044e) (w 0xc941cc83070656 0x13bc27886c9081e 0x1d1c3b680db0cea 0x1474215800f000a)))) (q (q (q (w 0x14440e88150022 0x206c242802f0c2a 0x1cd40138019001a 0x4400c80f1001f) (w 0x143a3805a802b 0xb40468015005e 0x6440d8815001e 0x1c2006c00d0022)) (q (w 0x24443b3400f8386 0x6bc2358083128a 0x41407c808d0666 0x11740a0401181ee) (w 0x123a00ac51d0666 0x661568c0d0346 0x182c02883330e69 0x2140024027801a))) (q (q (w 0x6bc40c88230106 0x3dc43f802d00d2 0x2044013800d0a3a 0xebc08d8042805f) (w 0xccc22684e509e2 0x208c1f580048067 0x25f408e80910106 0x29b433886e50066)) (q (w 0xbc43f802d1032 0x2044013800d0a3a 0xe62ea8afc805f 0x10e041822b1491) (w 0x8dc216813901c1 0x11e415e83570de6 0x1484247821d05b6 0x640d181cf0a8e)))))))) (q (q (q (q (q (w 0xe402180071022 0x34013802f055a 0x1dc1ab8264808f 0x29c465384a31056) (w 0x13e3c58431000e 0x1b9402782af1035 0x11c3c583cb0ce2 0x20440068b0f0086)) (q (w 0x23c1568039011a 0x6c201cc027005e 0x162027c2ad1406 0x206c418882b008a) (w 0xab401c8819009e 0x2044013808d011e 0xefc3a04039805e 0x206c4128a7d183a))) (q (q (w 0x21ec472808307fe 0x6bc543844d08c6 0xe4199802d066e 0xbc013800d01ee) (w 0x12dc16286328073 0x104313882b0bba 0xd5c25180768083 0x104226817509da)) (q (w 0x19cc338896d0dca 0xab4023878b1aea 0xbc01c8005000e 0x10600680271022) (w 0x1f3c1df80970e81 0x128c5358591104a 0x1c0f584ed075e 0x130c24e404588a2)))) (q (q (q (w 0x60c021813907ee 0x1143778679030e 0x17441ab89968087 0x128c415801d00ee) (w 0x1b9453584ed194e 0x35d454d8671075e 0x1144021878b0276 0xe440880410eca)) (q (w 0x9c00b8007011a 0xfc200ec00d005e 0x1dc3a08363085a 0x95c4128765014a) (w 0x58c01080fb009e 0x5c002801d1036 0xbc013800d000e 0x128c0c7401d8072))) (q (q (w 0x20c421a80591056 0x2064046881109ca 0x20ac18080fc8043 0x243c588230b82) (w 0x25b4010881b02c6 0x29b433986a1130e 0x9c006801d1032 0x2601c802f1022)) (q (w 0x19c41dd86e50115 0x29b44128a9b0c26 0x206443d88e51036 0xb419b844d08c6) (w 0xe4004842b0666 0x2074408802f0c2a 0x26013800d0a3a 0x87c37780830a5d))))) (q (q (q (w 0xd4251841d09da 0xccc2268007013e 0x25f40ff8a8701ee 0x3443f80230142) (w 0x26245364007804e 0x1bbc33c8659000a 0x14147198d0b0066 0x24a42b2401d80ce)) (q (w 0x19cc4aa87010696 0x119408c813f0782 0x38cc00e897d00da 0x2ac03385010a0a) (w 0xccc00486051a16 0x34013800710fe 0x184400440079afa 0x2a1c2f982ee803b))) (q (q (w 0xcdc0ff846b002a 0x74046833301be 0x560038027001a 0x3fa00ec7550011) (w 0x29f436d81490776 0x19cc0a583ed130e 0xec3b9875f0ef6 0x3e40088945150e)) (q (w 0x2401380f700be 0x11ac231844d002a 0x214c04188e50666 0x7418d8007066e) (w 0x11801a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761313),(1,15100780598),(2,46),(3,136354944253983),(4,126997217148959),(5,8117553798961519894667),(6,127007417696287),(7,8523364149782950002822),(8,8522832643655408541719),(9,14161666199),(10,127008290111519),(11,1450038),(12,1121488676729331766),(13,995415378846400626),(14,127007954567199),(15,264946674421302480245042307086),(17,124259512541298),(18,1013428677844263113),(19,127001310789663),(20,41875550224953372672257036093038526494),(21,442401),(22,120410952581174),(24,247613398103517349159771635746),(26,990912328974418034),(27,9335174026811630346354),(29,136904902967402),(30,15704342625),(31,16173686814),(36,8302003195060381941874),(37,16173719607),(38,9335174024612607090802),(42,71032472504067950037426199),(50,626472924366146531821647741042),(57,136903627808882),(58,7933054828629254611086),(62,8634071641874446803142),(63,15435522103),(67,1884215),(68,15436882137),(70,1753174),(71,14362542103),(83,547234484875516184432147161114),(84,71032693905580362717839474),(89,710642567847198789508945674266),(90,4198810400709563766922617561538582),(92,581901340000777810079151997042),(95,27506087995559712257204246),(96,5111707024242342181974342134661151),(97,1085491219684516000),(105,75264524660118318021476466),(106,1121499672650973329),(110,9335174024612539981938),(111,9187519000632232583282),(112,18136064199188913963876366),(119,123709756735633),(121,1053962164874338334),(141,1058472920455176306),(148,34156139337708199907377169),(153,1585386372356341792),(158,1139547610023657586),(161,9298167939318281584662),(166,2776735454284049018378458450885041162158178418),(173,66498963705985443386458250),(179,9335174018015335997554),(214,8523391177432659263602),(216,1121528263711334514),(224,98416089710726),(233,4564076983260720467581598351704078),(235,9187564043226246914162),(238,15436890331),(240,255045873156951779398740230154),(242,15705358555),(250,34458075608697675058839570),(251,309514329630138465305336471566),(252,132505379938511),(253,1121520013012082833),(255,120410953375858),(269,14942425704640249831496),(276,1139547608681250930),(282,75264524637605817912795250),(296,4612194984014454939665),(299,123709890977992),(302,132505379938449),(311,1884374),(315,12081062034),(319,896306371543924372040243961903),(321,1121520017038639249),(325,927820691699654671),(327,116562259992721),(344,106394327572128235501568032),(367,1884218),(370,16980582641),(371,75264155662188648540119154),(376,1121523315909517519),(377,75263934287746765650772082),(385,8302030243050049241230),(388,76473745564587181741637746),(393,9187564043223227007144),(395,139104932864145),(396,14161445043),(403,8486479672687237652682),(409,127008090284239),(411,1121523315238363340),(414,1121528813870309583),(481,8486475169637500330190),(495,132506251952273),(511,118211661160562),(554,1562808451506716714),(555,282280555275775397087943393298),(577,98967590600758),(583,103366442352694),(595,1013393482733314071),(613,18136064221712409658892305),(625,1040450275608494287),(634,1139542662825025650),(641,15705333875),(643,15705358563),(648,10552519480644684996630),(655,1139547609016713330),(658,8523382168583667310797),(687,15705358442),(716,86441553765684210439553055),(728,1080992561818869790),(736,940939013525403961419945697309),(742,1121525513992953970),(761,118211594018951),(797,16108011632),(807,37782916774041237999403034),(812,3547451),(815,1139547610090455154),(822,1139547609687883890),(824,3383583),(829,124259244089458),(833,309514329630174494103362068497),(840,3481903),(848,3416379),(851,309519165923766777377276010522),(858,1085497266461343889),(866,12987070831177367224352),(875,1032495794575179479632694444058),(877,27808651527870649867649038),(879,13392845157603515949088),(892,136904768397426),(896,3416427),(897,1013398430535639063),(906,98967925956662),(908,990912328974811250),(910,1058459725644046478),(915,1139547610090717298),(917,13356005721448725102634),(931,113253321924623),(934,1135030266232520905),(938,1753143),(980,88517128732688),(1022,34156139337730741036646417),(1023,1135026959375114270),(1024,1058460275534078091),(1029,1135030266030170142),(1048,37782510941182860168790047),(1065,113813212414094),(1085,119850391560219),(1108,119857236664347),(1114,16913318012),(1116,1080977166776803358),(1118,2031846),(1123,15827815375332908326944),(1138,9187564043225576104141),(1145,1080943081916342302),(1158,309519165923789306921090285597),(1160,10551947470165694996494),(1167,15436873824),(1168,10551974489564368805902),(1177,1085491219751624864),(1180,3514721),(1184,3383643),(1194,1040449725382910154),(1202,1753118),(1206,3416445),(1210,16643448862),(1219,3416411),(1236,70730683838633239379574991),(1252,1135039612953878697),(1255,11142315338119445266446),(1264,12766097227253968789533),(1298,9187577558973267247304),(1304,7969961829221534875678),(1312,15771033630),(1316,79168461332495),(1326,1121520016703504534),(1331,13356005721448725102666),(1334,10551947470165694996502),(1343,14020088505352482938909),(1346,515043509127709532471063355532),(1348,12765709902292852490266),(1372,5111761502066994175337067939487770),(1375,128646484713515),(1386,94904624852840169098043423),(1391,1058460275534569670),(1420,4612172457219889520669),(1471,544757697290793403921059741836),(1472,1080943078694838302),(1509,1884275),(1550,932325396946477110),(1578,1080977166776803382),(1581,968388282986668167),(1616,113259361722383),(1619,12987070831177165439005),(1622,225322920576877649162462814222),(1685,15436824666),(1701,10551749296938616569873),(1704,264946673646399610962649014289),(1705,222109000056931),(1716,1013428677307007121),(1724,1925150),(1812,9298280541963685781730),(1824,27808651527885493341773846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2261233 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xeec533821b1aa5 0x86442888d1126 0x17cc22b80c9001d 0x22cc46583ed0776) (w 0x8436284a5017e 0x1341a580630076 0xebc251895515be 0x1c0437284f109da)) (q (w 0x440c386730ce2 0x10ac00a80270a3a 0xdc41998463089a 0xcdc429808311ca) (w 0x3400e831b000e 0x2b5414c89ce801f 0x1a84348803b000a 0x220c48886730cea))) (q (q (w 0x20c1998463001e 0x5418d833710a6 0x1c00e811b0012 0x210a007c00d004e) (w 0x13b436284a3009a 0x1d9c49086710dca 0x20c0078833106a 0x1134231846b10a6)) (q (w 0x74199831b066e 0x9c0048007002a 0x140c7144007801a 0xa0c23982568013) (w 0x43aa400d81de 0x1e003802b001f 0x2f2a008c03d1131 0x1c0f24015800e)))) (q (q (q (w 0xa3c3a68a84803b 0x1e433d8b7f029a 0x6415287150906 0x22f40d380d5091e) (w 0x4a43278741057a 0x12a42bc808d1572 0x1c283882b1062 0x1400a80110432)) (q (w 0x7443d88191036 0xffc13b4019904a 0x22f413787270cbe 0x1c283801909ea) (w 0x660038087002a 0x6400ec00104dd 0x1c7403a4019800e 0x9e00380868043))) (q (q (w 0x21ec015c02d04dd 0xce003802a805f 0x6c0fb80371169 0x22f440c8c550e8e) (w 0x19425181328073 0x2cc37288b5006e 0x8201dc8bd0ce2 0x352c0c287410106)) (q (w 0x22f403980390076 0xbc019881901ee 0x1c40d8015000a 0x1c13780270032) (w 0x7d40648c1c8043 0xedc1dd82b11c82 0x50c25480b50d8a 0x209440d881d1056))))) (q (q (q (q (w 0x316c0e040339032 0x29c06c82b11002 0xcc01b851f0946 0x206401c803b0026) (w 0x9bc338802d0dca 0xbc0108183117a 0x64013881b002a 0x1c00e8007000a)) (q (w 0x141c0ee887a8027 0xc200cc027000e 0x103416083b9077a 0x3840fb824f04a6) (w 0x29246a886830db6 0x207400282190e82 0x2a22010c4a90f9a 0xea42bb834b08aa))) (q (q (w 0x20c3a383d10d6a 0x33c1a881e0805f 0x1a4415d8a89139e 0x89416086a1130e) (w 0x1b6c07086730cea 0x99c0178911195a 0x206441584a90042 0x6445e81dd05ca)) (q (w 0x8640138821103a 0x1c2838011000a 0x97406040198026 0x1cc06983af03f2) (w 0xb445e801705ca 0x1c00980271796 0x247c003826f0032 0x4e003801d000e)))) (q (q (q (w 0x4c00cc00705bd 0x54013802a8027 0x35a40244021800e 0x129c381808d08ca) (w 0x22f2015c013020a 0x278445a402d8362 0x19cc09e8a5d130e 0x2444017c8bd0112)) (q (w 0xb404780a90106 0xac00188190f16 0x5400c801301ee 0x18ca015c021000e) (w 0x22d42ee82c5095a 0x25b4012813d144a 0x19cc45e826f0112 0xc40c878b0a22))) (q (q (w 0x54010802b004e 0x9600c8013000e 0x3dc02a80b90119 0x1401785988057) (w 0x20541378013000e 0x9c00188190f16 0x4c07b80150056 0xae00380250032)) (q (w 0xb1425685cd0dad 0x22d43c583c30ce6 0x21ec00d84f714da 0x224695813d0006) (w 0x5445e807f04de 0x1c012802b0042 0x22f200cc0190026 0xf34013801701a6)))))) (q (q (q (q (q (w 0x4c00c8015000e 0xbca00bc00704de 0x1c45e826f046a 0x5c01080190026) (w 0x1c1374015802a 0xa000c0150002 0xe0038013010e 0x22d425686a70009)) (q (w 0x224695813d0f16 0x21c31d82df0abe 0x1c0098bcb117a 0x8400188a90002) (w 0x541ef8012802b 0xc0c1d18326802f 0x30c49984fd00fa 0x2240e94019879a))) (q (q (w 0x208c40c88150516 0xc4548017004e 0x4c01080150032 0x1c00e80070002) (w 0xb9416288b4802f 0x1d0455f88bd0996 0x1401388110f16 0xc00a8001000e)) (q (w 0x600980170366 0x1340b383870359 0xd5c1c387188007 0x26a40ad40078a4a) (w 0x214c1e2807b012a 0xa43d540138636 0x1e0c15e801311e6 0x25044b685c10c6a)))) (q (q (q (w 0x1bbc37286e70cb2 0x1f1c40586c50b62 0x43d787b90f6e 0x1c199844d0022) (w 0xcdc19e83330006 0x1844305808d0236 0x1eb4000808712ea 0x46bc40038002)) (q (w 0x21c06e8964800f 0x1c12009c00112ea 0x28c4395844d118e 0xb9c01a800b0a02) (w 0x259406f802303fe 0x24343c1808712ea 0x1ebc10c80130f8e 0x132005c0010f82))) (q (q (w 0x21c4ba89650036 0x1b7c13f40138002 0x1edc00987c70ffe 0x1ee43e088b90016) (w 0x43d780110f66 0x1ebc003804b0017 0xc000860b0f56 0x29fa001c0010f5a)) (q (w 0x2e040024013896e 0x4e2bc8012802b 0x1c9a00bc00112e9 0xc2200cc65f0632) (w 0xb843368229066e 0x141c002800b05ba 0x1c00184f50032 0x329a005c60b002e))))) (q (q (q (q (w 0x22e449c84e3089a 0x4c4868731075e 0x9443d940138f82 0x1cec3e387c10666) (w 0x113400a87fc8033 0x1e0c0d3873b0032 0x1f1c2d889650026 0x21c00087af0f82)) (q (w 0x1c00880030016 0xfa001c0010f72 0x1eb400780030002 0xbc44b240038002) (w 0x21c0008003002e 0x2e0008a40800f 0x1edc4b2860b01b9 0x5c6508b81003e))) (q (q (w 0xed400587bf0f5e 0x43d987c10e76 0xc5c0438005000e 0x1cea002c0170006) (w 0x36006800f84a2 0x2c643c181fb001d 0x1efc00687b701e6 0x363e385b10f82)) (q (w 0x1f1c00682510f51 0x1ebc3df87b30f82 0x2c00384e50002 0x1600b8003000a) (w 0x14fc0eb86f90625 0x21c17289c90012 0x5c001800b000a 0x10f5a)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h95 h96 h97
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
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
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have good : Claims4 f s2261233 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4026 u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z998 82),Z2109,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨(R Z298 u66 66),Z4123,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1306 18),Z2273,Z3493⟩,⟨Z525,(R u98 Z1740 98),Z2488,Z3803⟩,⟨Z735,(R u98 Z1936 98),Z2768,Z3939⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4044 u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1076,(R u98 Z2158 98),Z3117⟩,⟨⟨Z353,Z4140,Z353,Z353⟩,Z1394,(R (R Z2328 u111 111) u125 125),Z3591⟩,⟨Z601,Z1792,(R u59 Z2603 59),Z3850⟩,⟨Z814,Z1991,Z2859,Z3957⟩⟩,⟨⟨⟨Z185,(R Z4063 u93 93),Z185,Z185⟩,Z1126,(R (R Z2217 u111 111) u123 123),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z402,Z4158,Z402,Z402⟩,Z1507,Z2361,Z3668⟩,⟨Z626,(R u98 Z1838 98),Z2679,(R Z3901 u91 91)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2039,Z2912,(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4107,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u96 Z1225 96),Z2254,Z3373⟩,⟨(R u65 Z452 65),(R u96 (R u95 Z1638 95) 96),Z2380,Z3741⟩,⟨Z694,Z1888,(R (R Z2722 u55 55) u61 61),Z3921⟩,⟨Z924,Z2058,Z2989,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4030 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1008 82),(R Z2116 u97 97),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z309,Z4127,Z309,Z309⟩,(R u82 Z1323 82),Z2285,Z3527⟩,⟨Z547,Z1764,(R Z2538 u97 97),Z3810⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1943 98),Z2782,(R Z3943 u87 87)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4048 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1094 18),Z2166,(R Z3121 u123 123)⟩,⟨⟨Z378,Z4145,Z378,Z378⟩,(R u96 Z1437 96),Z2332,Z3602⟩,⟨Z608,Z1799,Z2624,Z3873⟩,⟨Z818,(R (R Z2008 u111 111) u119 119),(R (R Z2883 u55 55) u64 64),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4083,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3319⟩,⟨⟨Z406,Z4163,Z406,Z406⟩,(R u96 Z1538 96),Z2365,Z3684⟩,⟨Z633,Z1850,Z2683,Z3908⟩,⟨(R u82 Z901 82),Z2043,(R u59 Z2928 59),(R Z3981 u87 87)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4111,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1231 u87 87),Z2258,Z3451⟩,⟨Z489,(R u96 Z1649 96),(R (R Z2456 u47 47) u64 64),Z3761⟩,⟨Z707,Z1898,Z2733,Z3926⟩,⟨Z941,Z2062,Z2997,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4034 u91 91) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1021,(R u34 Z2131 34),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z318,Z4131,Z318,Z318⟩,(R u82 Z1331 82),(R (R Z2302 u47 47) u61 61),Z3540⟩,⟨Z574,Z1778,(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨Z781,(R u98 Z1950 98),Z2789,Z3949⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4054 u93 93),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1107 82),(R u59 Z2180 59),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z385,Z4150,Z385,Z385⟩,Z1453,Z2342,Z3633⟩,⟨Z614,(R u34 Z1814 34),(R (R Z2645 u119 119) u123 123),Z3878⟩,⟨(R u96 Z822 96),Z2019,Z2901,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4095,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1186,Z2230,Z3328⟩,⟨⟨(R u65 Z434 65),Z4167,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 Z1542 96),Z2370,Z3703⟩,⟨Z651,Z1872,Z2694,Z3913⟩,⟨(R u82 Z907 82),Z2047,(R (R Z2959 u123 123) u125 125),(R Z3986 u93 93)⟩⟩,⟨⟨⟨Z275,Z4115,Z275,Z275⟩,Z1248,Z2265,Z3460⟩,⟨Z504,(R u34 (R u1 Z1668 1) 34),(R (R Z2460 u47 47) u64 64),Z3765⟩,⟨Z717,Z1905,(R (R Z2750 u119 119) u125 125),Z3931⟩,⟨Z970,Z2088,Z3004,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4040 u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1038,(R u98 Z2151 98),(R u59 Z3079 59)⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4136,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,(R u59 Z1356 59),Z2320,Z3574⟩,⟨Z595,Z1782,(R u98 (R u82 Z2586 82) 98),Z3831⟩,⟨Z788,(R (R Z1982 u47 47) u55 55),Z2799,Z3953⟩⟩,⟨⟨⟨Z172,(R Z4059 u93 93),Z172,Z172⟩,(R u82 Z1114 82),Z2198,Z3221⟩,⟨⟨Z398,Z4154,Z398,Z398⟩,(R (R Z1471 u31 31) u61 61),Z2356,Z3641⟩,⟨Z618,(R u98 Z1828 98),Z2664,Z3896⟩,⟨(R u18 (R u1 Z838 1) 18),Z2026,(R Z2908 u119 119),(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4103,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1198,Z2247,Z3339⟩,⟨(R u65 Z446 65),(R u96 (R u95 Z1633 95) 96),Z2376,Z3733⟩,⟨(R (R Z668 u79 79) u93 93),Z1881,Z2699,Z3917⟩,⟨(R u82 Z914 82),Z2054,(R Z2963 u125 125),Z3996⟩⟩,⟨⟨⟨Z287,Z4119,Z287,Z287⟩,(R (R Z1287 u91 91) u93 93),Z2269,Z3467⟩,⟨Z518,(R u98 Z1735 98),(R Z2483 u111 111),Z3794⟩,⟨Z721,(R u34 Z1922 34),Z2755,Z3935⟩,⟨(R u18 Z983 18),Z2100,Z3015,(R Z4022 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4027 u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z999 82),(R Z2112 u97 97),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z300,Z4124,Z300,Z300⟩,(R u82 Z1316 82),Z2274,Z3495⟩,⟨Z529,(R u98 Z1742 98),Z2512,Z3806⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1937 98),Z2776,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4045 u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1083 18),(R u98 Z2160 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z361,Z4141,Z361,Z361⟩,(R u96 Z1432 96),Z2329,Z3594⟩,⟨Z605,(R Z1794 u97 97),(R u59 Z2608 59),Z3854⟩,⟨(R u96 Z815 96),Z1997,Z2875,Z3958⟩⟩,⟨⟨⟨Z187,(R Z4064 u93 93),Z187,Z187⟩,Z1135,(R Z2218 u111 111),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z403,Z4160,Z403,Z403⟩,Z1509,Z2362,Z3670⟩,⟨Z628,(R u98 Z1839 98),Z2680,(R Z3902 u93 93)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2040,(R u59 Z2916 59),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4108,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1226 96),Z2255,Z3395⟩,⟨Z459,(R u96 (R u95 Z1640 95) 96),Z2381,Z3756⟩,⟨Z695,Z1892,(R (R Z2724 u55 55) u61 61),(R Z3922 u87 87)⟩,⟨Z934,Z2059,Z2992,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4031 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1009 82),Z2117,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z310,Z4128,Z310,Z310⟩,(R u82 Z1325 82),(R (R Z2297 u47 47) u61 61),Z3536⟩,⟨(R (R Z559 u79 79) u91 91),Z1765,(R Z2539 u97 97),Z3813⟩,⟨Z777,(R u98 Z1944 98),Z2783,(R Z3944 u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4049 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1095 18),Z2170,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z380,Z4146,Z380,Z380⟩,(R u96 Z1438 96),Z2333,Z3613⟩,⟨Z611,(R u34 Z1801 34),(R (R Z2641 u119 119) u123 123),Z3874⟩,⟨(R u96 Z819 96),(R (R Z2009 u111 111) u119 119),(R (R Z2884 u55 55) u64 64),(R (R Z3963 u79 79) u87 87)⟩⟩,⟨⟨⟨Z194,Z4085,Z194,Z194⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3323⟩,⟨⟨(R u1 Z408 1),Z4164,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 Z1539 96),Z2367,Z3686⟩,⟨Z634,Z1852,Z2690,Z3909⟩,⟨(R u82 Z902 82),Z2044,Z2946,(R Z3982 u87 87)⟩⟩,⟨⟨⟨Z244,Z4112,Z244,Z244⟩,Z1235,Z2259,Z3452⟩,⟨Z491,(R (R u96 Z1658 96) u128 128),(R Z2457 u47 47),Z3762⟩,⟨Z714,(R Z1900 u97 97),Z2736,Z3928⟩,⟨(R (R Z964 u87 87) u91 91),Z2063,Z2998,Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4036 u91 91),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1023,(R u34 Z2137 34),(R u59 Z3042 59)⟩,⟨⟨Z320,Z4132,Z320,Z320⟩,(R u82 Z1332 82),Z2307,Z3542⟩,⟨Z592,Z1779,(R u34 (R u18 Z2561 18) 34),Z3827⟩,⟨Z782,Z1955,Z2793,Z3950⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4055 u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1108 82),(R u59 Z2184 59),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z389,Z4151,Z389,Z389⟩,Z1455,Z2343,Z3635⟩,⟨Z615,(R u34 Z1815 34),(R (R Z2646 u119 119) u123 123),Z3879⟩,⟨(R u96 Z823 96),Z2020,Z2904,(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4097,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1188,Z2236,Z3333⟩,⟨(R u65 Z437 65),Z1545,Z2371,Z3704⟩,⟨Z653,Z1874,Z2695,Z3914⟩,⟨(R u82 Z909 82),Z2051,(R (R Z2960 u123 123) u125 125),Z3993⟩⟩,⟨⟨⟨Z277,Z4116,Z277,Z277⟩,Z1259,Z2266,Z3462⟩,⟨(R Z509 u66 66),(R u34 (R u1 Z1669 1) 34),(R Z2461 u64 64),Z3767⟩,⟨Z718,(R u34 Z1906 34),(R Z2751 u125 125),Z3932⟩,⟨(R u18 Z971 18),Z2091,Z3007,(R (R Z4017 u87 87) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4041 u91 91),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1059,(R u98 Z2152 98),Z3085⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z4137,(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,(R u59 Z1357 59),(R (R Z2323 u111 111) u125 125),Z3575⟩,⟨Z597,Z1789,(R u98 (R u82 Z2587 82) 98),Z3832⟩,⟨Z790,(R (R Z1983 u47 47) u55 55),Z2802,Z3954⟩⟩,⟨⟨⟨Z175,(R Z4060 u93 93),Z175,Z175⟩,(R u82 Z1115 82),Z2200,Z3222⟩,⟨⟨Z399,Z4155,Z399,Z399⟩,(R (R Z1473 u31 31) u61 61),Z2357,Z3644⟩,⟨Z621,(R u98 Z1829 98),Z2665,(R Z3897 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2028,(R (R Z2909 u119 119) u128 128),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4104,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u96 Z1222 96),Z2250,Z3341⟩,⟨(R u65 Z447 65),(R u96 (R u95 Z1634 95) 96),Z2377,Z3735⟩,⟨(R (R Z670 u79 79) u93 93),Z1882,Z2700,Z3918⟩,⟨(R u82 (R Z916 u66 66) 82),Z2055,(R (R Z2964 u123 123) u125 125),Z3997⟩⟩,⟨⟨⟨Z288,Z4120,Z288,Z288⟩,Z1288,Z2270,Z3488⟩,⟨Z519,(R u98 Z1736 98),(R (R Z2484 u111 111) u128 128),Z3799⟩,⟨Z722,(R u34 Z1923 34),Z2761,Z3936⟩,⟨(R u18 Z985 18),Z2102,Z3016,(R Z4023 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4028 u87 87),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1000 82),(R Z2114 u97 97),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z305,Z4125,Z305,Z305⟩,(R u82 Z1319 82),Z2275,Z3496⟩,⟨Z531,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2525,Z3808⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1938 98),Z2778,Z3941⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4046 u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1087 18),(R u98 Z2161 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z362,Z4142,Z362,Z362⟩,(R u96 Z1433 96),Z2330,Z3595⟩,⟨Z606,(R Z1795 u97 97),Z2610,Z3866⟩,⟨Z816,(R (R Z2005 u111 111) u119 119),(R (R Z2880 u55 55) u64 64),Z3959⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4079,(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z3317⟩,⟨⟨Z404,Z4161,Z404,Z404⟩,Z1510,Z2363,Z3680⟩,⟨Z630,(R u98 Z1840 98),Z2681,Z3906⟩,⟨(R u18 Z891 18),Z2041,Z2922,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4109,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1227,Z2256,Z3397⟩,⟨Z471,(R u96 Z1643 96),Z2435,Z3758⟩,⟨Z703,Z1893,(R (R Z2726 u55 55) u61 61),(R Z3923 u91 91)⟩,⟨Z935,Z2060,Z2994,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4032 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1011 82),(R u34 Z2119 34),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z314,Z4129,Z314,Z314⟩,(R u82 Z1328 82),(R (R Z2299 u47 47) u61 61),Z3538⟩,⟨(R (R Z564 u79 79) u91 91),Z1770,(R u34 (R u18 Z2551 18) 34),Z3816⟩,⟨Z778,(R u98 Z1948 98),Z2787,(R Z3945 u93 93)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4051 u93 93),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1100,(R u59 Z2173 59),Z3177⟩,⟨⟨Z382,Z4147,Z382,Z382⟩,(R u96 Z1439 96),Z2339,Z3620⟩,⟨Z612,(R u34 Z1810 34),(R (R Z2642 u119 119) u123 123),Z3875⟩,⟨(R u96 Z820 96),(R (R Z2010 u111 111) u119 119),Z2897,(R (R Z3964 u79 79) u91 91)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4091,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1182,Z2223,Z3325⟩,⟨⟨(R u1 Z424 1),Z4165,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u96 Z1540 96),Z2368,Z3688⟩,⟨Z637,Z1855,Z2691,Z3911⟩,⟨(R u82 Z903 82),Z2045,Z2948,(R Z3983 u91 91)⟩⟩,⟨⟨⟨Z247,Z4113,Z247,Z247⟩,Z1236,Z2261,Z3456⟩,⟨Z497,(R u34 (R u1 Z1663 1) 34),(R (R Z2458 u47 47) u64 64),Z3763⟩,⟨Z715,(R Z1901 u97 97),(R (R Z2747 u119 119) u125 125),Z3929⟩,⟨(R (R Z965 u87 87) u91 91),Z2064,Z3001,Z4013⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4038 u91 91),Z88,Z88⟩,Z1025,(R u98 Z2145 98),Z3071⟩,⟨⟨Z330,Z4134,Z330,Z330⟩,(R u82 Z1334 82),Z2309,Z3543⟩,⟨Z593,Z1780,(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨Z784,Z1958,Z2794,Z3951⟩⟩,⟨⟨⟨Z139,(R Z4056 u93 93),Z139,Z139⟩,(R u82 Z1109 82),(R u59 Z2186 59),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z391,Z4152,Z391,Z391⟩,(R (R Z1469 u31 31) u61 61),Z2344,Z3637⟩,⟨Z616,(R u98 Z1826 98),Z2647,Z3881⟩,⟨(R u18 (R u1 Z833 1) 18),Z2021,(R (R Z2906 u119 119) u128 128),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4099,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1189,Z2241,Z3335⟩,⟨(R u65 Z440 65),Z1546,Z2374,Z3706⟩,⟨(R (R Z665 u79 79) u93 93),Z1877,Z2696,Z3915⟩,⟨(R u82 Z910 82),Z2052,(R (R Z2961 u123 123) u125 125),Z3994⟩⟩,⟨⟨⟨Z281,Z4117,Z281,Z281⟩,Z1271,Z2267,Z3464⟩,⟨(R Z510 u66 66),(R u34 Z1720 34),Z2476,Z3773⟩,⟨Z719,(R u34 Z1910 34),(R (R Z2752 u119 119) u125 125),Z3933⟩,⟨(R u18 Z973 18),Z2093,Z3010,(R (R Z4018 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4042 u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1070 u87 87) u93 93),(R u98 Z2154 98),Z3111⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z4138,(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,(R u59 Z1361 59),(R (R Z2325 u111 111) u125 125),Z3579⟩,⟨Z599,Z1790,Z2594,Z3848⟩,⟨Z792,(R (R Z1984 u47 47) u55 55),Z2804,Z3955⟩⟩,⟨⟨⟨Z176,(R Z4061 u93 93),Z176,Z176⟩,(R u82 Z1120 82),Z2205,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z400,Z4156,Z400,Z400⟩,Z1500,Z2358,Z3661⟩,⟨Z622,(R u98 Z1836 98),Z2671,Z3899⟩,⟨(R u82 (R u65 Z859 65) 82),Z2029,(R (R Z2910 u119 119) u128 128),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4105,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1223 96),Z2252,Z3351⟩,⟨(R u65 Z449 65),(R u96 (R u95 Z1635 95) 96),Z2378,Z3738⟩,⟨Z671,Z1886,Z2710,(R Z3919 u79 79)⟩,⟨Z917,Z2056,Z2965,Z3998⟩⟩,⟨⟨⟨Z293,Z4121,Z293,Z293⟩,(R u18 Z1293 18),Z2271,Z3489⟩,⟨Z522,(R u98 Z1737 98),(R (R Z2485 u111 111) u128 128),Z3800⟩,⟨Z723,(R u34 Z1924 34),Z2762,Z3937⟩,⟨(R u18 Z986 18),Z2103,Z3017,(R Z4024 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4029 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1007 82),(R Z2115 u97 97),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z308,Z4126,Z308,Z308⟩,(R u82 Z1322 82),Z2276,Z3500⟩,⟨Z542,Z1746,(R Z2537 u97 97),Z3809⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1942 98),Z2781,Z3942⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4047 u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1089 18),(R u98 Z2163 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z377,Z4144,Z377,Z377⟩,Z1436,Z2331,Z3596⟩,⟨Z607,(R Z1796 u97 97),Z2623,Z3868⟩,⟨(R u96 Z817 96),(R Z2006 u111 111),(R (R Z2881 u55 55) u64 64),Z3960⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4081,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1153 u31 31) u55 55),(R Z2220 u123 123),Z3318⟩,⟨⟨Z405,Z4162,Z405,Z405⟩,(R Z1526 u32 32),Z2364,Z3682⟩,⟨Z632,(R u98 Z1841 98),Z2682,Z3907⟩,⟨(R u18 (R Z900 u2 2) 18),Z2042,(R u59 Z2927 59),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4110,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1228 96),Z2257,Z3399⟩,⟨Z486,(R u96 Z1644 96),Z2450,Z3759⟩,⟨Z704,Z1894,Z2732,(R Z3924 u93 93)⟩,⟨Z936,Z2061,Z2995,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4033 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1012 82),(R u34 Z2128 34),(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z317,Z4130,Z317,Z317⟩,(R u82 Z1329 82),(R (R Z2300 u47 47) u61 61),Z3539⟩,⟨Z565,Z1777,(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨Z779,(R u98 Z1949 98),Z2788,Z3947⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4053 u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1103 82),(R u59 Z2178 59),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z384,Z4148,Z384,Z384⟩,Z1440,Z2341,Z3632⟩,⟨Z613,(R u34 Z1813 34),(R Z2644 u123 123),Z3877⟩,⟨Z821,Z2011,Z2898,(R (R Z3965 u79 79) u93 93)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4093,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1185,Z2229,Z3327⟩,⟨⟨(R u1 Z426 1),Z4166,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u96 Z1541 96),Z2369,Z3697⟩,⟨Z638,Z1866,Z2693,Z3912⟩,⟨(R u82 Z906 82),Z2046,Z2958,(R Z3984 u91 91)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4114,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1247,Z2262,Z3458⟩,⟨Z498,(R u34 (R u1 Z1666 1) 34),(R (R Z2459 u47 47) u64 64),Z3764⟩,⟨Z716,(R Z1903 u97 97),(R (R Z2748 u119 119) u125 125),Z3930⟩,⟨(R (R Z969 u87 87) u91 91),Z2076,Z3003,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4039 u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1032,(R u98 Z2148 98),(R u59 Z3073 59)⟩,⟨⟨Z333,Z4135,Z333,Z333⟩,Z1337,Z2311,Z3553⟩,⟨Z594,Z1781,(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨Z786,(R (R Z1979 u47 47) u55 55),Z2795,Z3952⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4058 u93 93),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1113 82),(R u59 Z2190 59),Z3220⟩,⟨⟨Z395,Z4153,Z395,Z395⟩,(R (R Z1470 u31 31) u61 61),Z2345,Z3639⟩,⟨Z617,(R u98 Z1827 98),Z2652,Z3895⟩,⟨(R u18 (R u1 Z836 1) 18),Z2025,(R (R Z2907 u119 119) u128 128),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4101,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1192,Z2242,Z3337⟩,⟨(R u65 Z443 65),(R Z1551 u93 93),Z2375,Z3726⟩,⟨(R (R Z667 u79 79) u93 93),Z1880,Z2697,Z3916⟩,⟨(R u82 Z912 82),Z2053,(R Z2962 u123 123),Z3995⟩⟩,⟨⟨⟨Z282,Z4118,Z282,Z282⟩,(R (R Z1282 u91 91) u93 93),Z2268,Z3465⟩,⟨Z512,(R u34 (R Z1729 u2 2) 34),(R (R Z2482 u111 111) u128 128),Z3774⟩,⟨Z720,(R u34 Z1918 34),Z2753,Z3934⟩,⟨(R u18 Z974 18),Z2096,Z3012,(R Z4020 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4043 u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1071 u87 87) u93 93),(R u98 Z2157 98),Z3112⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4139,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,(R Z1362 u31 31),(R (R Z2326 u111 111) u125 125),Z3589⟩,⟨Z600,Z1791,(R u59 Z2602 59),Z3849⟩,⟨Z795,Z1985,Z2805,Z3956⟩⟩,⟨⟨⟨Z184,(R Z4062 u93 93),Z184,Z184⟩,(R u82 Z1121 82),Z2211,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z401,Z4157,Z401,Z401⟩,Z1506,Z2359,Z3665⟩,⟨Z624,(R u98 Z1837 98),Z2678,(R Z3900 u87 87)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2031,(R Z2911 u128 128),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4106,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1224,Z2253,Z3372⟩,⟨(R u65 Z450 65),(R u96 (R u95 Z1637 95) 96),Z2379,Z3739⟩,⟨Z679,Z1887,(R (R Z2721 u55 55) u61 61),Z3920⟩,⟨Z922,Z2057,Z2966,Z4000⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4122,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1299 18),Z2272,Z3491⟩,⟨Z524,(R u98 Z1739 98),(R (R Z2486 u111 111) u128 128),Z3801⟩,⟨Z726,(R u98 Z1932 98),Z2767,Z3938⟩,⟨(R u82 Z997 82),Z2106,(R u63 (R u59 Z3019 59) 63),(R Z4025 u87 87)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
