import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2577747 : Store4 := (node (node (node (node (node (lf 90119) (lf 16443154581) (lf 68725987057693) (lf 3490145)) (node (lf 30238650343447) (lf 1581243) (lf 136904835915977) (lf 113260167282716)) (node (lf 1302559) (lf 58829979607051) (lf 133605831098546) (lf 12482723894)) (node (lf 58827026554891) (lf 14832836821) (lf 3424537) (lf 15369617486))) (node (node (lf 13355835527) (lf 136902151184565) (lf 139103053652125) (lf 3408241)) (node (lf 1253401) (lf 12953526433) (lf 130307900334283) (lf 10603749406)) (node (lf 123705863938201) (lf 8634058123378647646346) (lf 991347) (lf 105565599039546)) (node (lf 12685025453) (lf 118211594469526) (lf 3211559) (lf 138552827412566))) (node (node (lf 13624500363) (lf 103916399648923) (lf 133606435250403) (lf 3506557)) (node (lf 50029859659795) (lf 1646787) (lf 139104127639757) (lf 1335350)) (node (lf 1482915) (lf 113813011087502) (lf 136905641238745) (lf 113262583201856)) (node (lf 11879702671) (lf 119311441666201) (lf 3375425) (lf 138553498501216))) (node (node (lf 10403094675) (lf 68723839311901) (lf 56631493189671) (lf 123155503644696)) (node (lf 6862900449933387776138) (lf 127008023060679) (lf 16175169712) (lf 11677384750)) (node (lf 127004935774343) (lf 133605361361107) (lf 139104127525053) (lf 15033172035)) (node (lf 133603213598867) (lf 121510733439179) (lf 3359055) (lf 138554169589866)))) (node (node (node (lf 1335431) (lf 3825655831) (lf 123709890977949) (lf 3309923)) (node (lf 30238650327047) (lf 1532063) (lf 132506789159081) (lf 15369207836)) (node (lf 19193389078) (lf 120410416455883) (lf 112434528969722038816768052) (lf 13825065014)) (node (lf 129204227498123) (lf 9003002018649834406036) (lf 3359007) (lf 133054732320846))) (node (node (lf 891803995751956615) (lf 136901614182553) (lf 9298167940976811278492) (lf 3539313)) (node (lf 101715631349911) (lf 106115288670369) (lf 129758144512170) (lf 119857371365406)) (node (lf 1008911880453079192) (lf 14832738507) (lf 942183) (lf 117660227125306)) (node (lf 15906218125) (lf 53332287348761) (lf 3359023) (lf 126458467762266))) (node (node (lf 113810124955787) (lf 846779546229620890) (lf 827491) (lf 86871619387416)) (node (lf 50031738707987) (lf 1745097) (lf 139104396091565) (lf 13825761358)) (node (lf 1482925) (lf 794703) (lf 136905573990584) (lf 15369502784)) (node (lf 11745419407) (lf 136904298930377) (lf 3522881) (lf 16108003440))) (node (node (lf 14161207443) (lf 139100906021045) (lf 128108608413863) (lf 128653061865496)) (node (lf 51131384569877) (lf 118211393151111) (lf 7852679267) (lf 13087653934)) (node (lf 1384489) (lf 133605092909203) (lf 139104060407996) (lf 15436636262)) (node (lf 1089973376418857106) (lf 120960977617098) (lf 3162451) (lf 136355683172466)))) (node (node (node (lf 1597579) (lf 1515577) (lf 121510733389981) (lf 3359083)) (node (lf 87421443301511) (lf 175926223011896) (lf 9150666052578913616040) (lf 133051376877596)) (node (lf 10671579287) (lf 120410282221707) (lf 139104664576213) (lf 827446)) (node (lf 6862972516324592599178) (lf 5839151127) (lf 3490079) (lf 123159664394326))) (node (node (lf 5033517067) (lf 1414163272303001642) (lf 193520556802136) (lf 3424633)) (node (lf 17044376608787) (lf 614467) (lf 129207784521898) (lf 126454441230366)) (node (lf 1368227) (lf 14832738445) (lf 843831) (lf 126456320278586)) (node (lf 20267261994) (lf 12691900403601495457816) (lf 3522863) (lf 136354072559706))) (node (node (lf 113811198828687) (lf 35738222026781) (lf 1876195) (lf 10200989720)) (node (lf 120409073885339) (lf 1876181) (lf 9298226494919463764140) (lf 15033720928)) (node (lf 1368103) (lf 925793) (lf 68727329366109) (lf 133053792796736)) (node (lf 132504104607917) (lf 8265118743802991411352) (lf 3227973) (lf 16913309820))) (node (node (lf 1220629) (lf 139101174472885) (lf 127558852591782) (lf 138548666662936)) (node (lf 121508719763613) (lf 8486430125394151096454) (lf 134706483716307) (lf 123156980039726)) (node (lf 12416524455) (lf 8929206034056095482002) (lf 3227907) (lf 16107724912)) (node (lf 7852236853) (lf 1810525) (lf 3359067) (lf 7852236853)))) (node (node (node (lf 1105927) (lf 66524279136281) (lf 139103322218701) (lf 3539307)) (node (lf 118208171532423) (lf 21475369016) (lf 1630362445917470794) (lf 95668115193886)) (node (lf 123705863954589) (lf 129206509461643) (lf 139104933028021) (lf 16107044918)) (node (lf 7315234859) (lf 118211661586583) (lf 3227941) (lf 128657222615126))) (node (node (lf 11476787339) (lf 12685107379) (lf 15101296800) (lf 3219847)) (node (lf 32437539397651) (lf 1663171) (lf 110016382146554406048989228) (lf 136350046027806)) (node (lf 434221) (lf 13893189830) (lf 8121131097) (lf 136351925076026)) (node (lf 11879702699) (lf 123709622509769) (lf 3506491) (lf 128657893703776))) (node (node (lf 1204243) (lf 68723570860077) (lf 1892455) (lf 13087473688)) (node (lf 120407194820747) (lf 12027736550504384708614) (lf 132507057856689) (lf 16107462768)) (node (lf 56628540203047) (lf 102158438002440724053245970) (lf 1711436585126035516) (lf 13826023502)) (node (lf 1466419) (lf 1558296054712647754) (lf 3342663) (lf 136354877866086))) (node (node (lf 954862087250813074) (lf 139100905971869) (lf 13282196222757368004648) (lf 10469425180)) (node (lf 8117414157133615939732) (lf 15638143177) (lf 134156727894226) (lf 131953073193006)) (node (lf 15637881001) (lf 14564368595) (lf 3482023) (lf 117661569302606)) (node (lf 12685090997) (lf 53332555816989) (lf 3539291) (lf 12685090997))))) (node (node (node (node (lf 9518817198302440800262) (lf 9002857885867424759956) (lf 123709890978005) (lf 3514795)) (node (lf 47830836387863) (lf 1581231) (lf 136904835915945) (lf 117658213859356)) (node (lf 157232243359766) (lf 99739700883462732043010058) (lf 2007157) (lf 12885426230)) (node (lf 90068884532266470469812234) (lf 16443449557) (lf 3391773) (lf 126457662455886))) (node (node (lf 11208417415) (lf 136901614280857) (lf 9298167940976811344076) (lf 3457393)) (node (lf 48932092846103) (lf 12953460897) (lf 130307900334251) (lf 13087522846)) (node (lf 123708011454621) (lf 1679437) (lf 991335) (lf 12482797626)) (node (lf 11879686285) (lf 1777753) (lf 3309863) (lf 123159932829786))) (node (node (lf 95118293049483) (lf 12550824107) (lf 8634112179769926238370) (lf 3539325)) (node (lf 32437673615371) (lf 1679555) (lf 139104127639725) (lf 12886237248)) (node (lf 1417385) (lf 6510207053) (lf 136905641238713) (lf 117660629778496)) (node (lf 11745452199) (lf 136903762043033) (lf 3408193) (lf 15436914790))) (node (node (lf 12013707411) (lf 95509714830349899516968988) (lf 6912794663) (lf 10201374744)) (node (lf 8043492070650799079562) (lf 118210990497927) (lf 16175136944) (lf 102266258800686)) (node (lf 127005338427527) (lf 133604958691475) (lf 139104597410012) (lf 15033983072)) (node (lf 837768498751226002) (lf 121510733439131) (lf 3457359) (lf 133057014022256)))) (node (node (node (lf 1597575) (lf 3691405351) (lf 139103053766869) (lf 3342691)) (node (lf 47830836371463) (lf 1433759) (lf 136904835670185) (lf 126454307012636)) (node (lf 157232243359766) (lf 129206509478091) (lf 139104933028083) (lf 14362001462)) (node (lf 129205167055019) (lf 1761367) (lf 3408159) (lf 136353267253326))) (node (node (lf 1138699) (lf 864792845361676440) (lf 9298154428528259072156) (lf 3309941)) (node (lf 972865490711134356) (lf 869298094524989600) (lf 1062978719843958954) (lf 123155906297886)) (node (lf 319523) (lf 15906480331) (lf 942167) (lf 119859250413626)) (node (lf 8707709976289488486540) (lf 66526426882073) (lf 3408175) (lf 128657491050586))) (node (node (lf 113811198697611) (lf 1548349) (lf 860261) (lf 10200834072)) (node (lf 120407060603027) (lf 1876169) (lf 132507057627309) (lf 14362001443)) (node (lf 1876141) (lf 925775) (lf 1121530463204868280) (lf 126456722931776)) (node (lf 132503030849709) (lf 123709622395033) (lf 3547567) (lf 16242221170))) (node (node (lf 12013756563) (lf 139100906021037) (lf 127558852821190) (lf 131951596797976)) (node (lf 10478164998020038606868) (lf 127007486173319) (lf 7852679251) (lf 113261375242286)) (node (lf 3825541159) (lf 133605361344659) (lf 1139544861982818492) (lf 15704342595)) (node (lf 7852171315) (lf 120960977617050) (lf 3539287) (lf 138554706460786)))) (node (node (node (lf 1335443) (lf 35737953558569) (lf 139103053766813) (lf 3391851)) (node (lf 118208171548823) (lf 175926223011896) (lf 1925227) (lf 136349911810076)) (node (lf 10671579279) (lf 129206375243915) (lf 139104664576181) (lf 1876022)) (node (lf 8633913991695749628042) (lf 12617969311018801217558) (lf 3522847) (lf 14362124374))) (node (node (lf 10403029131) (lf 1414163272303001626) (lf 123709890961569) (lf 3449251)) (node (lf 17044376608779) (lf 680003) (lf 1941613) (lf 128653464518686)) (node (lf 1400995) (lf 15906480269) (lf 712759) (lf 128655343566906)) (node (lf 20267261990) (lf 123709622509781) (lf 3359035) (lf 138553095848026))) (node (node (lf 783713206178758790) (lf 68723839311931) (lf 1908965) (lf 102264782405656)) (node (lf 102815008776339) (lf 1026937276964864194) (lf 9298240007367613317292) (lf 1876131)) (node (lf 30239724216359) (lf 1728595) (lf 1711436585663037532) (lf 136352327729216)) (node (lf 132504104607913) (lf 9150593986187708924056) (lf 3293509) (lf 128658296356966))) (node (node (lf 99516339658901) (lf 106115557073053) (lf 127008761233574) (lf 86871887822876)) (node (lf 121508719730837) (lf 8486466154191170060422) (lf 134706483716275) (lf 15369355310)) (node (lf 15637749927) (lf 5973385299) (lf 3293443) (lf 16241942642)) (node (lf 12416622771) (lf 53332555817045) (lf 3391835) (lf 12416622771)))) (node (node (node (lf 2617434119) (lf 35737953542169) (lf 123709890863261) (lf 3309933)) (node (lf 711652314142883974) (lf 12953559217) (lf 1630362445917470762) (lf 10603642910)) (node (lf 123705863954585) (lf 129207314768011) (lf 136905641074869) (lf 16241279030)) (node (lf 11879686315) (lf 118761685926086) (lf 3260709) (lf 131955757547606))) (node (node (lf 13624270987) (lf 12685107371) (lf 15101264032) (lf 3375485)) (node (lf 32437539397643) (lf 1728707) (lf 139104396091627) (lf 138549069316126)) (node (lf 10773348927599370633250) (lf 113813011087502) (lf 8121131065) (lf 138550948364346)) (node (lf 97318524510351) (lf 136904298930391) (lf 3522875) (lf 131956428636256))) (node (node (lf 1812127763) (lf 68723570860061) (lf 7047274595) (lf 113259898847256)) (node (lf 120409073901723) (lf 118211393167559) (lf 16175169768) (lf 16241680498)) (node (lf 56628003266567) (lf 120410953392339) (lf 139104664527069) (lf 14362001475)) (node (lf 63225878470707) (lf 1558296054712647706) (lf 3162443) (lf 138553901154406))) (node (node (lf 1237015) (lf 139100905906333) (lf 136905372803303) (lf 102265050841116)) (node (lf 8117414157133615939724) (lf 127557845983430) (lf 134156727894194) (lf 133052584837166)) (node (lf 1400875) (lf 14832804051) (lf 3514795) (lf 119860592590926)) (node (lf 12416622741) (lf 68725718605853) (lf 3318163) (lf 12416622741))))) (node (node (node (node (lf 1138823) (lf 3825655859) (lf 123709890977997) (lf 3539297)) (node (lf 47832447000599) (lf 1581215) (lf 136905372803273) (lf 119857237147676)) (node (lf 157232243359766) (lf 99740291179273090748661770) (lf 68727597867123) (lf 548918)) (node (lf 129204361732267) (lf 14564368533) (lf 3490077) (lf 128656685744206))) (node (node (lf 13355901063) (lf 136902151184553) (lf 8265136760400524181660) (lf 3482023)) (node (lf 10330573028832560988180) (lf 106115557171377) (lf 130307900137643) (lf 113260301500446)) (node (lf 123708011454617) (lf 630859) (lf 991319) (lf 13087752250)) (node (lf 15906250925) (lf 53332287348821) (lf 3244331) (lf 14630559834))) (node (node (lf 112710479093899) (lf 12550824091) (lf 8929260084949279064226) (lf 3383707)) (node (lf 50029859659787) (lf 1745091) (lf 130307900154029) (lf 1597603)) (node (lf 1482921) (lf 7583948877) (lf 136905574121688) (lf 119859653066816)) (node (lf 96218744414351) (lf 136904298930389) (lf 3473729) (lf 15705350250))) (node (node (lf 10403111059) (lf 106115557187757) (lf 13208337187768711561254) (lf 15369175064)) (node (lf 8043618172539877081226) (lf 127007083520135) (lf 132506990739632) (lf 105564793733166)) (node (lf 783718705347707014) (lf 133605361377491) (lf 139104597409980) (lf 1876163)) (node (lf 1089973376486105250) (lf 121510733373595) (lf 3490127) (lf 136355548954736)))) (node (node (node (lf 1204363) (lf 3691405335) (lf 121510733455517) (lf 3539303)) (node (lf 47832447049751) (lf 105565599940766) (lf 8855486620552901755048) (lf 128653330300956)) (node (lf 10805829783) (lf 113813212455051) (lf 136905641320661) (lf 14630469686)) (node (lf 129204361715851) (lf 5973401683) (lf 3440927) (lf 138552290541646))) (node (node (lf 2885902347) (lf 1531963) (lf 9298167940976408625308) (lf 3162487)) (node (lf 7969822190145161576596) (lf 1597507) (lf 129758144315562) (lf 10604027934)) (node (lf 352291) (lf 13758980237) (lf 942135) (lf 123157785346106)) (node (lf 1433647) (lf 53332287332377) (lf 3457327) (lf 131956025983066))) (node (node (lf 113810124955783) (lf 35738222026805) (lf 893029) (lf 10939990040)) (node (lf 102814874558603) (lf 1745101) (lf 139104127393965) (lf 14362632278)) (node (lf 1876149) (lf 7584096333) (lf 136904768684216) (lf 128655746220096)) (node (lf 132503030849705) (lf 136904298930329) (lf 3178821) (lf 16644874360))) (node (node (lf 14161240211) (lf 139100906021021) (lf 127558852821158) (lf 133051108442136)) (node (lf 1279072875734867994) (lf 127008023044231) (lf 7852679219) (lf 117659421818926)) (node (lf 7046897705) (lf 8043744303020015894674) (lf 3162371) (lf 15705071722)) (node (lf 4094107701) (lf 120960977551514) (lf 3211609) (lf 138555109113976)))) (node (node (node (lf 1597587) (lf 35737953558553) (lf 139103322218709) (lf 3457387)) (node (lf 118207768879239) (lf 175926223011896) (lf 59930565173323) (lf 138548935098396)) (node (lf 10671546511) (lf 129207314800843) (lf 134706483601589) (lf 15435874358)) (node (lf 1417261) (lf 119311441748167) (lf 3178789) (lf 15369683030))) (node (node (lf 13624254603) (lf 1414163272302936090) (lf 15101296856) (lf 3539321)) (node (lf 32437673631771) (lf 811075) (lf 68727060930667) (lf 131951999451166)) (node (lf 1466531) (lf 1695823) (lf 13798705061769037660214) (lf 131953878499386)) (node (lf 166029410254886) (lf 136903762043093) (lf 3391803) (lf 15369764960))) (node (node (lf 927837190347636870) (lf 33539064504349) (lf 1941733) (lf 105563317338136)) (node (lf 120407194820755) (lf 1630279) (lf 1974385) (lf 15436374118)) (node (lf 56628003282983) (lf 63228026200147) (lf 1711436585663037500) (lf 138551351017536)) (node (lf 864788446912544936) (lf 1794139) (lf 3342661) (lf 131956831289446))) (node (node (lf 117108525703317) (lf 139101174472877) (lf 1908841) (lf 10940022812)) (node (lf 6936696433977169445004) (lf 14564270279) (lf 134706483585203) (lf 126455514972206)) (node (lf 12416589993) (lf 7852466261) (lf 3326211) (lf 16643981379)) (node (lf 12685058227) (lf 53332555817037) (lf 3473755) (lf 12685058227)))) (node (node (node (lf 10134610055) (lf 35737953443865) (lf 139103322218653) (lf 3285391)) (node (lf 963853893275631750) (lf 12953559201) (lf 1630362445917274154) (lf 102265185058846)) (node (lf 123708011454623) (lf 8043708269824413548682) (lf 9298262528114529304756) (lf 16643981366)) (node (lf 12684992683) (lf 118761685926038) (lf 3309861) (lf 133055269191766))) (node (node (lf 11476885643) (lf 12685107355) (lf 1859683) (lf 3391869)) (node (lf 50031738724379) (lf 1859779) (lf 132507057873101) (lf 11678277678)) (node (lf 1384611) (lf 13893189774) (lf 8120901689) (lf 12885450816)) (node (lf 11879702695) (lf 123709622509721) (lf 3277117) (lf 133055940280416))) (node (node (lf 3422740499) (lf 68723839311925) (lf 7047274535) (lf 117657945423896)) (node (lf 120409073868947) (lf 127007486189767) (lf 132506990739632) (lf 16644333688)) (node (lf 88859811120682653817520134) (lf 133605092925651) (lf 139104664527037) (lf 14362894422)) (node (lf 133603213615283) (lf 1558296054712582170) (lf 3244363) (lf 131957099724906))) (node (node (lf 17044108140563) (lf 7084401006900703232156) (lf 132506789404873) (lf 105563585773596)) (node (lf 8117414155484147122316) (lf 1663051) (lf 134156727763122) (lf 136351119769646)) (node (lf 58827026571307) (lf 16443416787) (lf 3547567) (lf 123159127523406)) (node (lf 16443187381) (lf 68725987057749) (lf 3375457) (lf 16443187381))))) (node (node (node (node (lf 1204359) (lf 3825655847) (lf 139103322218715) (lf 3162467)) (node (lf 30238650327059) (lf 1532079) (lf 136905372803241) (lf 123155772080156)) (node (lf 19193389082) (lf 99740291233316286277107722) (lf 68727597867061) (lf 1597494)) (node (lf 129205167038635) (lf 16443482325) (lf 3522845) (lf 131955220676686))) (node (node (lf 13356032135) (lf 136902151184537) (lf 9298167940976811344028) (lf 3506545)) (node (lf 101715094462613) (lf 106115557171361) (lf 129758144512202) (lf 117658348077086)) (node (lf 864779649745649816) (lf 893005) (lf 991287) (lf 113262180548666)) (node (lf 15906349229) (lf 66526963769431) (lf 3309867) (lf 15369715802))) (node (node (lf 112161729912970) (lf 12550758555) (lf 8929278099347788546210) (lf 85772107743256)) (node (lf 50031738740763) (lf 1679561) (lf 139104396091597) (lf 13825064995)) (node (lf 1876137) (lf 7584096335) (lf 136905574121656) (lf 123158187999296)) (node (lf 11745452175) (lf 136903762026649) (lf 3506497) (lf 16107044965))) (node (node (lf 12013723795) (lf 139101174472891) (lf 128108608643271) (lf 126454038577176)) (node (lf 1286173) (lf 127008023109831) (lf 1990771) (lf 11677491246)) (node (lf 1035923583082487970) (lf 120410953375891) (lf 139104597278908) (lf 15435874371)) (node (lf 8929061900174174208146) (lf 120410684874907) (lf 3539279) (lf 138554572243056)))) (node (node (node (lf 1335435) (lf 3691307031) (lf 139103053766861) (lf 3342697)) (node (lf 118207768879251) (lf 1581121) (lf 9150634525732254580904) (lf 131951865233436)) (node (lf 10805829775) (lf 129207314784459) (lf 136905641320629) (lf 15033172022)) (node (lf 129205167022219) (lf 5973401623) (lf 3473695) (lf 119861129461846))) (node (node (lf 5033385995) (lf 33539064487963) (lf 1843297) (lf 3252619)) (node (lf 1269787) (lf 581699) (lf 1062978719843958954) (lf 15369224222)) (node (lf 811043) (lf 15906611405) (lf 843863) (lf 15369453626)) (node (lf 166029410254886) (lf 66526963769369) (lf 3506479) (lf 133055537627226))) (node (node (lf 113811198697607) (lf 35738222026797) (lf 958565) (lf 95667712540696)) (node (lf 120407060603019) (lf 1876173) (lf 8855504637150434525356) (lf 14631067738)) (node (lf 1026919682631073954) (lf 925773) (lf 2072701) (lf 131954281152576)) (node (lf 132504104607919) (lf 136903761928345) (lf 3195205) (lf 16912449637))) (node (node (lf 14161436819) (lf 106115557138589) (lf 1044962122311188646) (lf 136349643374616)) (node (lf 121506840682651) (lf 7896134315035445444742) (lf 64329148424243) (lf 119858445107246)) (node (lf 11879653543) (lf 8929206032956583854226) (lf 3187075) (lf 16107044931)) (node (lf 7852204085) (lf 120410617757850) (lf 3293529) (lf 7852204085)))) (node (node (node (lf 873787397950750854) (lf 66524816023607) (lf 123709890928797) (lf 3506539)) (node (lf 118208171532435) (lf 21475369020) (lf 59930564976683) (lf 10940039198)) (node (lf 720663361889681550) (lf 120410416439435) (lf 139104933028053) (lf 15704342582)) (node (lf 4094009387) (lf 119311441748119) (lf 3195173) (lf 126458199326806))) (node (node (lf 10403045515) (lf 1414162721943142426) (lf 123709823844512) (lf 3187075)) (node (lf 50029859676187) (lf 1630403) (lf 68726792478797) (lf 133051511095326)) (node (lf 1859747) (lf 183623744045126) (lf 2039929) (lf 133053390143546)) (node (lf 97318524510375) (lf 119311441764505) (lf 3473723) (lf 126458870415456))) (node (node (lf 927837191354310794) (lf 68723570860085) (lf 2007269) (lf 10201096216)) (node (lf 102815008776331) (lf 56630687948871) (lf 202317723697256) (lf 15704809578)) (node (lf 30239724199943) (lf 63228026216531) (lf 1711436585662906428) (lf 13825065027)) (node (lf 1080961229026328744) (lf 51133398278219) (lf 3211591) (lf 133056342933606))) (node (node (lf 117110136348821) (lf 139101174472861) (lf 66528037642281) (lf 95667980976156)) (node (lf 8117288054694580748428) (lf 15638012103) (lf 133605898215603) (lf 128654538260526)) (node (lf 15637815465) (lf 7852499029) (lf 3350935) (lf 16644595832)) (node (lf 16443154611) (lf 68725987057755) (lf 3490139) (lf 16443154611)))) (node (node (node (lf 11208351879) (lf 66524816023577) (lf 139103053717661) (lf 3375473)) (node (lf 963857191810515078) (lf 12953526449) (lf 1630361895557480490) (lf 105563719991326)) (node (lf 106113677893785) (lf 8634004080183119200394) (lf 9298276040562678857908) (lf 16912449590)) (node (lf 15906218155) (lf 118761685827734) (lf 3326245) (lf 136353804124246))) (node (node (lf 13624369291) (lf 103916399648939) (lf 106994141352965631956762658) (lf 3416479)) (node (lf 32437673615379) (lf 1459221260487196738) (lf 132507057873069) (lf 442403)) (node (lf 1417379) (lf 13893157006) (lf 13872496542763149099064) (lf 13087801408)) (node (lf 97318524477583) (lf 136903762043081) (lf 3350935) (lf 136354475212896))) (node (node (lf 5570256915) (lf 68723839311917) (lf 6913024039) (lf 119856968712216)) (node (lf 120409073868939) (lf 113812943986823) (lf 132506990739632) (lf 16912769148)) (node (lf 127005338443943) (lf 118211795902611) (lf 139104664395965) (lf 14631329882)) (node (lf 133602810945683) (lf 1558295504352788506) (lf 3342667) (lf 136355146301546))) (node (node (lf 17044108140551) (lf 9298023808194401697964) (lf 132506789404841) (lf 13087506460)) (node (lf 8117414157133615890572) (lf 58829979639883) (lf 1099011914909499570) (lf 138550143057966)) (node (lf 58827831894059) (lf 14295916693) (lf 3383707) (lf 13825253454)) (node (lf 16443220149) (lf 68725987057741) (lf 3408225) (lf 16443220149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e2a3f7c3650735 0x1fc63f287bf068e 0x17043f9c6450b11 0xcf23fbc1050feb) (w 0x19142e047f98072 0x1ff63fa82968ff7 0x14a3ffc0c70209 0x15f42e448018072)) (q (w 0x171a401c2990b93 0x20162c882990af6 0xcfa318c6330c61 0x31c3964807803a) (w 0x202e220846a9013 0x16a2406c3c105a5 0x1fcc2fe480f8c8a 0x204e32285b29023))) (q (q (w 0x1ad240ac3510fa9 0x1fec2d4481786a2 0x206e18a83e89033 0x124240ec2e70671) (w 0x191430f481f82e6 0x208e01d833e9043 0x164a412c0370679 0xd443df45938afa)) (q (w 0x20a627884a6904f 0xcfa415c80f0c3d 0xfe4347482d803e 0x16a40d8482f8f5a) (w 0x18942c748318afe 0x94434748338b5a 0x1cb41a88734906b 0x20e604a839e906f)))) (q (q (q (w 0x1bb241dc0c7020d 0x20fe37e883d8a4a 0x210629285330e39 0x21043cf85270e15) (w 0x148c29387149087 0x1c7429887d8908b 0x5fc0d84845908a 0x4d40f08016908f)) (q (w 0x212e12982929093 0x135a426c1fd0a3d 0x204084447788ee 0x21460f981e2909f) (w 0x136a429c8130b81 0xf0c2a648558976 0x216628584fc90af 0xa5c42dc7f50211))) (q (q (w 0x217e1e5843a90bb 0x218614282830d31 0x218e3ae86cd002d 0x1802432c57f0c75) (w 0x219e2e386018c06 0x1792434c6250bc5 0x21942c445e58c06 0x18f431f85c28b13)) (q (w 0x17c2435c29710cb 0x21be2fe886d8c8a 0x16d2438c57b0b71 0x21d62c588738c7e) (w 0x5a438c8710bed 0x18ea367c75f0d9e 0x1b0c00b475f90da 0x1d8c00b46c38e7e))))) (q (q (q (q (w 0x105416946d18da2 0xc241f6473f8832 0x203243cc40f10ef 0x15e42d6480d876e) (w 0x21ee2e281b30b5b 0x115422b827d0ac9 0x6ca43ec14b029a 0x3822d4c57f0b52)) (q (w 0x5a43fc011002a 0xfa2369c2d30da6 0x8ca440c2b90576 0x115c2b1488383b2) (w 0x149c384488588aa 0x14cc38148878f16 0x1a9a445c7431113 0x5a446c69b0a66))) (q (q (w 0x16c2360c7070d82 0x85c3cf45b18afa 0x1c7a447c7430e16 0x103c16948918a66) (w 0x1c2c1d3871c9127 0x18fc31e48958e1e 0x15ee2bd8590912f 0x1efa2c8c3c30a91)) (q (w 0x22663878747042e 0x1b363ca86cd029d 0x159244dc5cd057d 0x53a44ec45508ae) (w 0x210a36fc7d10dbe 0x1ae244fc3bd079a 0x167a450c69b0a4e 0xfb22bbc13b0aee)))) (q (q (q (w 0x1a41f5459f862e 0x229628585489147 0x219c14b48a7879a 0xadc15d83a09153) (w 0x62e0c584ac9157 0x22b638185270ea5 0x22be38785270f7d 0x12a2458c50b09f5)) (q (w 0x21ec14b48b38882 0x178632285e0916b 0x10d245bc63f0be5 0xb9c19f48b98e7e) (w 0x22f628585449177 0x1e5a45fc8690b1d 0x1382460c79b08f6 0x12c19f48c3898e))) (q (q (w 0xce401d8052918b 0xc5c1f448c7867e 0x94c12886949193 0x1a4412887369197) (w 0x19dc13086fe919b 0x23464028108919f 0x234e35e86e9002d 0x1b263ac86c9002d)) (q (w 0x2356228845709f1 0x235e0d988330211 0xc2c0c284c50955 0xb4c26584da8957) (w 0x5bc0b984e291b3 0x114c22b854691b7 0x237e17c84e291bb 0x1e8a470c5790c45)))))) (q (q (q (q (q (w 0x238e34387c107f6 0x12b2472c47d05f5 0x1842473c19d034e 0xbac19f48e98c8a) (w 0x96c0bf823491d7 0x21ee43d829891db 0x1842415c82b09ad 0x184624d84d71042)) (q (w 0xcfa410c4b309c1 0x13c19f48ef85d2 0x5d40ea48f185d2 0x59e0b8816691e7) (w 0x23d615b82b90671 0x18ea432c8650529 0xd443cd48f791d2 0x23ee22a84d091f3))) (q (q (w 0xa5247ec025067d 0x214c11948ff8b82 0x165431b856c9203 0x604481c13b0006) (w 0x5fc0da418182fa 0x40e2bd8102920b 0xa5a483c5c1052d 0x206414b490984c2)) (q (w 0x15b400148198362 0xc5c19e456d8ade 0x242e28185548adf 0x16aa486c5ad035d) (w 0x16d62da890f8c7e 0x155a488c253052d 0x85c337491390d6 0x214c14a4915842a)))) (q (q (q (w 0x24664298234922f 0x246e39c817f0df9 0xfaa48ec2150e01 0x15f42dd491f81b6) (w 0x4dc22884448afb 0x16ee409863a888b 0x12c2490c34b0f75 0x1e1a491c0390076)) (q (w 0x12ec254492586a2 0x188c2bc85c4924f 0x12ec2b145798532 0x224e20588928c47) (w 0x24943be492987d2 0x24b616d83389257 0x1852497c0dd07d5 0x7fc2b149318c4a))) (q (q (w 0x76c11949338ad2 0x12760bf849c926b 0x15a249bc63f0c25 0x136a49cc24b0966) (w 0x243c309493b88fa 0xae415d83ee8c27 0x173431b85e8921f 0x173431b85da8bd3)) (q (w 0x234a181c2bf0606 0xfba2edc04d00a2 0x12d42ac493d862a 0x86610c8752927f) (w 0xe7416d83b305a5 0xb6c1cf49418742 0x10d24a2c3b91287 0x251e169837906f6))))) (q (q (q (q (w 0x1d3a4a0c9451282 0xd941f749498696 0x20ae41581b29297 0xb4a4a6c2db05a5) (w 0x10141f4494f880a 0x254e12d867c92a3 0x255601180270741 0xcf24abc38105a5)) (q (w 0xbd41ce495980a2 0x257618482d292b7 0x136c2708177091d 0xecc1dc82d2891f) (w 0x258617483a092bf 0xfaa4b1c1190871 0xb4a4b2c2d30702 0xbd416949678792))) (q (q (w 0x25ae19483ea92d3 0x14724b6c37b05a5 0x25be2a2854d03fa 0x10d24b8c1f504f9) (w 0x100c4a74973872a 0x25de086843a92eb 0x10da4bcc3090675 0x7cc115497b821a)) (q (w 0x15240bc848c92fb 0x12419f497f8a8a 0xcee00e833a9303 0xce24c1c5ad0361) (w 0x193400b4985856e 0x18ec2ac464d8cb2 0x4f400b457f8afe 0x151422b896e827b)))) (q (q (q (w 0x26261a587ac930f 0x158a4c5c24b0ad1 0x1144221498d8706 0x22a645484308887) (w 0x109e21382cd0851 0x1be2214c3650739 0xfb24c7c6eb0696 0x20e24c8c40f061e)) (q (w 0xe1c27c4839901a 0x26561b083eb1327 0xce2480c901052d 0x101c2b34997862a) (w 0x122c1df85449333 0x15140bc85489337 0x256e4ad83a082f3 0xfba4cec8110861))) (q (q (w 0x18fc2c5496b92d6 0x8cc43a8106933f 0x21d411a49a184a6 0x26961dd839c9347) (w 0xfac1f4803f063d 0x26a61308294934f 0x17c2268c32f09a1 0x13722bfc3d90afe)) (q (w 0x12d424c49ab83a6 0x26be23d84e2935b 0x17ca4d8c38f0861 0xf743ff899f933e) (w 0x87c14c49b3818e 0x259e1e28966936b 0x26de17f80b707b9 0x138c26d81a509a1))))))) (q (q (q (q (q (q (w 0x185431285f489a3 0xbfc24f83d90c2b 0x26ee05a81049373 0xf724dec2e70741) (w 0x7c46349bf87ee 0xfc41249c1867e 0x21be4378430904b 0x130425349c387b6)) (q (w 0x271e1a486f0938b 0x10c22eac5d5057d 0x18f631e863f0bfe 0x1bfc4e4c26d0ced) (w 0x11b24e5c3f707f2 0x148c37a49cd804e 0x1bd429886e0939f 0x1b9412986e293a3))) (q (q (w 0x275629186fc93a7 0x21224ebc3510df1 0x14bc37649d9831e 0xe0c1c3843493b7) (w 0x78c006819093bb 0x2786408810493bf 0xcda4f1c2890d31 0x1baa2f1c6250bc6)) (q (w 0x941ce4625868e 0x8419c49e58736 0xba419d49e7867a 0xa244e9433b92c2) (w 0x8ca4e9c69910c2 0x149c37049e984b6 0x13e428689eb8dfa 0xe6a4f6c9d10882)))) (q (q (q (w 0xbca4f7c9e505e2 0x41a179c33913ce 0x12f44eb49f19022 0x1bcc37489ed05a6) (w 0xe44ec819093e7 0x27d61dd897e8073 0x27544fbc3bb0869 0x263c37a86e905e6)) (q (w 0x12f419789f30de2 0x1bcc37482d30656 0xd2c375498f93da 0x9c4ec89de93ab) (w 0x147c241846b08da 0x140425881f7029e 0x13144c7844109f2 0x27b4169832b0982))) (q (q (w 0x131637486f30d7a 0x263e37c83510de1 0x12f4169835d13b5 0x131437486f3131e) (w 0x23408249df8dea 0x27ce197843493db 0xd741dd89f985a6 0x27544b9833893f7)) (q (w 0x18dc2e649738df2 0x27522e6c2bf0c0e 0xcac197897305e6 0x1be44ef84c50dd2) (w 0x131437489468c0f 0x181e379860713be 0x277c30384bd128d 0x181e26286e90de6))))) (q (q (q (q (w 0xb4c195881d0c49 0x131437486f306ba 0x14cc37046258c0e 0x18944eac6ed12e7) (w 0x5c42a646258df2 0x12c24efc48308da 0x27ec4ea49fd8322 0x1ba437986250de2)) (q (w 0x174415f4625898a 0x21be43783d88ba3 0x11ac236802705dd 0x27fe175847293f7) (w 0x11ca01cc0390679 0x27e240fc46b103e 0x1ba4379835d072a 0x275c378883f098a))) (q (q (w 0x181c3798441103e 0x11ec2a246258c4a 0xc6401c84b093af 0x11ca01cc441002e) (w 0xe44fcc2eb105a 0xc744fe40398882 0xbbc0b2847293fb 0x53c0ee89fd000a)) (q (w 0x27f622089fb08fe 0x12fc37486bd0071 0xd741be84fb13fa 0x12f4169836306c2) (w 0x1bcc35e8625097e 0x181c22084c50dd2 0x131606389d28073 0x12b2303c50b0ac5)))) (q (q (q (w 0x31c11b46258ff2 0xbca500c6e313fb 0xc3c4a84a038616 0x2816281855692a3) (w 0xafa503c0c707b9 0xc3c1f445d38ba6 0x14040fb851e9413 0x47421d4a0b89f2)) (q (w 0x283e28784fc941b 0x1b8a508c3bb13dd 0x272606380b71392 0xafa509c19b09c1) (w 0x180c2fb45e98bd2 0x285e06f83ee942b 0x12b24f1c9e30dc5 0x1fec2f84a139426))) (q (q (w 0x5ec1218a008be3 0x274c11847fb83b2 0x5ec12187fb0dc6 0x2f44f147fb83b2) (w 0x1d41c449d3816e 0xe26205856280eb 0xc724f1c3b313dd 0x280625484a70082)) (q (w 0x158a312c3190c49 0x286e2888a19882a 0xfc41fb85630dfd 0x287e04686e0943b) (w 0x642510c73f0ac5 0x13e2511c23f033a 0x15044fd49dd93ba 0x282c512c9f7086a)))))) (q (q (q (q (q (w 0xb4c194830b0ad2 0x13e437486f313ba 0x140425380411446 0xe44e888b30882) (w 0x279441f49dd8d7a 0x1af44ca806b002e 0x14341c185010dd2 0x104374831d09f2)) (q (w 0x13144df4a27859a 0x180c31d85f70aae 0x1b8c2d985b90c8a 0x13161fb82430ff6) (w 0x1bba2d9c2e70735 0x1bfc5138315098a 0x140428188b30a22 0x110425382fd09f2))) (q (q (w 0x277437889d10072 0x15a426286fe8bef 0xb4c18783290dde 0x1bcc4ee86f10bee) (w 0xbf427c85030dd2 0x140425380411446 0xe44e888b30882 0x11ec26d44c58d7a)) (q (w 0x19162c581068bef 0xa622f9c5f30c7e 0xaf422246bd842a 0x110e09b8442888b) (w 0x5920f3c13503cd 0xaec1b641658262 0x147622b851c86db 0xbba223c137088d)))) (q (q (q (w 0xaec1b742ef856e 0x646099819086df 0xdc218ec2b90639 0x4d40f443718576) (w 0xbc615b82f083d3 0x78a0f2c13503c9 0x115c42641e3826a 0x147e22b851e8dc7)) (q (w 0xc820c9c1330325 0x115426743218572 0xc7e15c831e899f 0x1242246c4530919) (w 0x1154269449188a6 0x1fee09a885089a7 0x59a2edc0490bb5 0x4d451141678262))) (q (q (w 0xb6615782d8909b 0xc12183c2b1060d 0x4b40c143058562 0x11e622584788307) (w 0x12e2284c44f0a11 0xacc1ac444d889a 0x576095815c86b3 0x60221fc12f087d)) (q (w 0x22ac4a04181825a 0x21460a588d88973 0xa2b9c5730005 0x15c400145758aea) (w 0x15c62ca813a8007 0x4ea2cac5970275 0x166c09d45978b32 0x4ee2ce813a8b33))))) (q (q (q (q (w 0x14d215fc5cf057d 0x18fc2c145358c5a 0x160631985808b07 0x161a2c2c6030b09) (w 0x18dc29a45878b96 0x165631c85948a6b 0xa15fc639057d 0x18bc2cb40038c5e)) (q (w 0x166e31785d08b2f 0x17ba2ccc61d0b31 0x17ec2b9459d8bf6 0x172e2fd85d28ae7) (w 0x5a2bac5bf0ae9 0x50400b41318262 0x4de09b80168283 0x5a099c133002d))) (q (q (w 0x4fc00b4135826a 0x16fe34b8016827f 0x5a2e7c6d5002d 0x1b6400b45d18db6) (w 0x17be33a80168ba7 0x5a2fdc6dd002d 0x240a740178dae 0x3e007814e8013)) (q (w 0x53a009c013029d 0xad421f414f8d8a 0xaf4221443f8892 0x111e22884468893) (w 0x53a09bc2bd026d 0x1a8c2df414f8eca 0x173e3b485ce8b7f 0x174a2e8c7730ba1)))) (q (q (q (w 0x19fc2f745d38ee2 0x17ee3bb85fa8bdf 0x214200bc76d002d 0xca421a4603856e) (w 0x18b62e482968c3b 0x90c0c8814903c5 0x28944f5462f80de 0xc2c020862f09f6)) (q (w 0x131445989470652 0x110425386e90de6 0xdb2317c9d10072 0x18ce037813505da) (w 0x27a231bc8730465 0x2409a4639817a 0x106c21c463f801e 0x19fe12882948ceb))) (q (q (w 0x1a5e1b6806f09f5 0x2882362c32f09c1 0x161c07646d5898e 0x131c24745878c86) (w 0x1b6605a82328daf 0xc2417946db84a2 0x1d9608486988dbb 0x264a31bc6370b15)) (q (w 0xdf4280485186f6 0x178c2fa48d989f6 0xcdc45f81068bc7 0x251e08386989283) (w 0xce44c9c03b0641 0x15144f549dd867e 0x25cc376839b08ce 0xe041bd838710a2)))))))) (q (q (q (q (q (q (q (w 0xecc4b3883e92e7 0x25cc37986e9086a 0x274437486f305a6 0x138c0d288fa92e7) (w 0x69c26748fb89b6 0x286650c89e98ace 0xcf2511c25f0aed 0x1d7c1ee4a2585fa)) (q (w 0x96c1fd80bd0ab2 0x28a628689d6944f 0x26da2c4c5890ab1 0x18b42fc4a2b87f6) (w 0x274c37283dd119e 0xd2c37c84e10546 0xfc4197841b0cee 0x10d421d82ff0a9e))) (q (q (w 0x233e21e84988c5b 0x25ca4e9c86b0ab1 0x18b631786f70c5a 0x10d4194881d13a9) (w 0x1bde4e084708c5f 0x2744316862f0dd5 0x1a41b6462d92e6 0x270621e85008c5f)) (q (w 0x41a516c2530ff9 0xa54517c5c10fe6 0x31c519c2531463 0x94c3fe87fe946b) (w 0x27541dd89ea946f 0x24469462d8c5a 0x13f251cc00f0026 0x28f60ec8a3b86a6)))) (q (q (q (w 0x27060ec83531381 0x10644ea89f713d5 0x18b64b9862d0dfe 0x274a51fc47b09a1) (w 0x274e23d84db0966 0x2182520c2670ad1 0x6840ea4861943e 0x136c270856908fe)) (q (w 0x10144fb4a1f898e 0x1bbc4f589d51487 0x28a2316c9730c5a 0x225c2ab4973878a) (w 0x291e2e48294948b 0x1bf2524c75f07b5 0xbfc2bf4a4b8a42 0x14b43704a4d896a))) (q (q (w 0x29463168a4f8df6 0x155a529c99f07b5 0x96c05e8a499492 0x18e427783da94ab) (w 0x9844894a578aae 0x9b42b3491387f6 0x296e0cf84d294b3 0x297e2538a5d8962)) (q (w 0x186a530c07b073d 0x234a226c44d0b96 0xc541f6461b8076 0x19401f88d294c7) (w 0xe744f283e907d6 0x20944f388d294cb 0x17044da43e787ce 0x2d408349b58fe6))))) (q (q (q (q (w 0x29561fd8a5494cf 0x27a628b89e90ac5 0x295a52fc31514bd 0xf6a52bc3fb017a) (w 0x1e2534c0b707f6 0x1e607f80fb00c2 0x233a535c0210741 0x1bcc51c48cf8966)) (q (w 0x28e423f84da9473 0x28742b4851304f6 0xfe433b83f1098e 0xd662f48358943b) (w 0x17a61f889cb0ad1 0xb4a4e5c0930739 0x15a4536c41f0842 0x1ba405b89c90cee))) (q (q (w 0xbf41ec49c98de6 0x13142208353094e 0x14441ae807494df 0x29c60bd88b280eb) (w 0x10c24c6c3811319 0x29d630b8a738c02 0xe7c1cd806906dd 0x29e623e846a94ef)) (q (w 0xb842354a7b85c2 0x29fe2208a7a94fb 0xe7a540c2f709b5 0x29fc01c4a838126) (w 0x2a1e2208a0a950b 0x13e2544c441094d 0x10fa545c51106ba 0xb8423845cd8b9a)))) (q (q (q (w 0x2a3e28984fa951b 0x129a548c0cb11a5 0x2992549c4bd061e 0x15dc3074a6586ca) (w 0x252c067842c8c1f 0x2a5e170839a952b 0x10c254cc63d0aad 0x2a6e14a886790ce)) (q (w 0xc6c16382c91529 0x224a54ac365098a 0x33c4a54a9d85c2 0x11cc17b846c953f) (w 0x2a8e11e85689543 0x147a552c2511151 0x10042184aa783fe 0x2a241948a009553))) (q (q (w 0xbb41cf4a018882 0x2ab6540839a9557 0x2ab4557c2f910a9 0x23c4694aad8976) (w 0x48c21c4ab1812a 0xc74006836c9567 0x11f417082fa956b 0xb241708a76956f)) (q (w 0xb1c23e88fa9573 0x2af617e83ec9577 0x20fa55fcaaf0875 0x294c0824ac18772) (w 0x2b0e108829494a7 0x1044562c40d05a5 0x12c41978a5a958f 0x2645554a5b894e)))))) (q (q (q (q (q (w 0x2b2e25d85f69593 0x158a566c02702c9 0x2b342354acf898e 0x25c4694acd88da) (w 0x2b4e4ef8acc95a3 0xb4a56ac4bd094d 0x11aa56bc3bf076a 0x120453e4ad98902)) (q (w 0x11ac17a89fa94fb 0xf3c1e382d295b7 0x275c1c3896e878f 0x12144b74add88f6) (w 0x12f426d496f8592 0x2b86113854c95bf 0x592571c0cb07d5 0xe7c237802302e2))) (q (q (w 0x2b9e23d8ad295cb 0xb84572cae50a99 0x271618789c495d3 0x2bae261826b0ad1) (w 0x2bb628c82690acd 0x26464c884c11545 0x1bb2551c4070869 0x5d42714aef8a56)) (q (w 0x136c25f8a3915e3 0x130c13d856895e7 0x13740ba854c95eb 0x75257bc4bb090e) (w 0xfc421a4af98336 0x2bf61648a5095f7 0x2bfe13c827b1471 0x22a24e4c9c90d31)))) (q (q (q (w 0x2bd433b4b0184a6 0x155a57ac3f107f2 0xdac2804b0390ca 0x2c1e1a9886e960b) (w 0x19da584c25313a5 0xfc41fc856715fe 0x2c360d385669617 0x412401c8030c09)) (q (w 0xcac1f44b0f8102 0x103c3034b11865e 0x200e40184309627 0x2b5a58ac0cf01ed) (w 0x13f258bc3651622 0x2c4a58cc50f03ba 0x13e2589cad7162e 0x110453e46978d2e))) (q (q (w 0x2c6e2208ad2962f 0x15342878af311f5 0xd2c37c84850a8a 0x293c31683c9058e) (w 0x274237cc9eb138e 0xf2428585450902 0x2bce4f58a4f0c5a 0x26a37cc6f9138e)) (q (w 0xc2c19c49c7800a 0x295e12d8a56963b 0x1bd258fc2fd0671 0x11aa590c529103a) (w 0xc41814b2385ce 0xce417a82f28063 0x2c961bc881a8607 0x2072593c3150605))))) (q (q (q (q (w 0x176c4a34b298612 0x2cae18582d2928f 0x1a62596c19f0321 0x201c1cf4ad195a2) (w 0x145c4bf4b2f85d2 0xdf41694b318592 0x2cd626185649667 0xcfa4f4c9e905a5)) (q (w 0xb9c40e8b2f0c36 0x2cde56383ec8c37 0x1ec00e810915a1 0x186c034839e95a3) (w 0x1d9230dc5b305ce 0x12c23b2c07b022a 0x2cee18c8b398ff2 0xce2592c3811649))) (q (q (w 0xc5440e4b3d85ba 0xe7c558864e967f 0x2b525a0c3a3075e 0x1b41f34ad58616) (w 0xc5440d83ed07cf 0xcfc00f81649687 0x10c25a2c17305ce 0x14142ab4b4793e2)) (q (w 0x2d2e16484249693 0x14262e5862b0a11 0x10b2315c32912ad 0xb1c1648a951522) (w 0x131440d833b07de 0x142219dc365062a 0xcf2548c1f106ea 0x143427c4a958632)))) (q (q (q (w 0x154a5a7c35d169b 0xfba548c5591522 0x136a5a8c36b01ba 0x11ec40e8b538656) (w 0x1ba456b89d116ab 0x275437c86eb0de6 0x13c45914b57931e 0x2d6623d89d70b66)) (q (w 0xb4c5adc48511f5 0x2d7e4ce883a96bb 0x263c5ab8b5913a1 0x274637c86eb149e) (w 0x2c6a5abc3690739 0xb1c5014b1b88f6 0x1bf44e889d49407 0x2abc4c682d293a3))) (q (q (w 0x2bc42a3498d8976 0x20744c9833e955f 0x2c1c4de499385ce 0xc341848ab10dde) (w 0x273c1d1881d05fa 0x1bc416382cd07a6 0x274429b86f90dd6 0x29fc53786ee9563)) (q (w 0x26f219dc33b150a 0xcec4c9836515a2 0xb9c40e833f0076 0x17f42c9886d139e) (w 0x1bc455884310c0a 0x1be4375898f149e 0x23ea19dc3a313a2 0xcec41f4a6f88ce))))))) (q (q (q (q (q (q (w 0x277219dc9d10a6e 0x273a542c2c705b6 0x186e37c86eb0c36 0x273e16d87ef13b9) (w 0x23ea558c1f503c5 0x11fc4d54ad196a6 0xcec30d883c9357 0x131c4e4433b93a2)) (q (w 0xb4c37785db128e 0xe841ae836506d2 0x10c430285930eca 0xcfc19c803b1682) (w 0x1be437586f30dd2 0x110c54582d28bb7 0xb9c2478039098e 0x1bac37986e90bb6))) (q (q (w 0xe641e85370df2 0x256c4c6836513b9 0x18142c98765073e 0xce401d8b410862) (w 0x1bcc37482db067e 0x1be43758039058e 0x144c0ef84fc8073 0x236c00f8a3911a6)) (q (w 0x11f426d84710992 0x14dc01c883e8bb7 0x1bc44c789d10676 0xca44b64039949e) (w 0x186e24085448677 0xb9c5918b4508e5 0x1bbc1f88b428ecb 0x1bac378803907ee)))) (q (q (q (w 0x1d9437a483d8df2 0x1ba441e84470a52 0x1bfc37d86f90dd6 0x251e1758340907b) (w 0x20f637d883d15dd 0x234c174880712c1 0xd9446483eb0196 0x1bac200867707e2)) (q (w 0xfdc377883d0df2 0x275437880390dfe 0x20f61b58ae28dff 0x11c24b6c2eb08e1) (w 0xb4c175847d105a 0xc5c184836111a6 0x1bcc37483ed07d6 0xe7c03485b2905b))) (q (q (w 0x1944de48d385ce 0xc640c849c980da 0x2bd42f484a70952 0x120417d45e98976) (w 0x11ac17c881e85f7 0x120c114854c93a3 0x2b6616e8ad895c7 0x215257ac16f02c9)) (q (w 0x13c457f84c50912 0x17a425d86230ad2 0x263c1fc867707e2 0xe437f8a4f0dde) (w 0x131637c86eb0de2 0x27544c78a1d1325 0xe437886f90dd6 0x131437786ff149e))))) (q (q (q (q (w 0xe5419583388bd3 0x13e44cd817905a6 0x2a2c28586071616 0x14bc29186ed0dfa) (w 0x110c1f886f30dd2 0x1bac37485e90dea 0xe437f8a4f0df2 0x131637784c50de2)) (q (w 0x1ba45328b1313d5 0x293c01c83f10de6 0xfa22f4c4c50dfe 0x188e184887907ce) (w 0x13f411e806b1561 0xf9c416423d87d6 0x8f62b3823d06d6 0x11ac18b84f10bb5))) (q (q (w 0xb7423e8339067e 0x1bcc374862305a6 0xfc44c7823d0a22 0x1bac26286ff0072) (w 0x276a01cca4f0df2 0xe601c86f50bd2 0x2a0a11ec2df067d 0xda41cd42df901a)) (q (w 0xeec52543e785b6 0x131601c852b0dda 0x1bb404189b50211 0x18b41e483b90dfa) (w 0x193c01c84c50df6 0x17a61e48ac08bb7 0x1a62311c6fb0c5a 0x46409086e50bb6)))) (q (q (q (w 0xe421a84390246 0x259c4af883e8bb7 0xe42ed841b0876 0x231a327c6e90de6) (w 0x1bda33bc2db165e 0x20fc37a82dd0902 0x46433b86ed0a5e 0x176c528864f0866)) (q (w 0x176e37c86eb0072 0x176c21583291641 0x1bac57e84c5086a 0x8d2327c0390df2) (w 0x193c57746e590e2 0xce41f0839a8c9f 0x294437c86eb05b6 0x10d457786e98072))) (q (q (w 0x131601c864f098a 0x2bf421585e90869 0x1bec31682c70bb6 0x188a2edc039098a) (w 0x176a262c039098a 0xe426284350dd2 0xb6c1cd44c593aa 0x13122f4c3650bb7)) (q (w 0x152201cc03915e6 0xe1c16944c58a32 0x10e41e4873e8c47 0x144c2b3464f8876) (w 0x1bae2f98a2a8dd3 0x1bbe169832f09b5 0xcbc378c5f70605 0x1bd6112854c8de7)))))) (q (q (q (q (q (w 0xf6a37bc32d008d 0x110440f46f9817a 0x8c03481308dfb 0x20b61a487088dff) (w 0xd44387483f8e1e 0x263e1a8871890f3 0x2a924dac3f71601 0xb9c42249d587f2)) (q (w 0xd1c38449db9086 0x28761a5871893d7 0x1c3a525c34b0e11 0x13f438d4a4f8692) (w 0x98420088a894a3 0x2a0e43c871894cb 0x1c72552c3470e31 0x24c3284ac1843e))) (q (q (w 0x2bce128829695df 0x1c7444a83af15dd 0x11042584aef885e 0x2bfe130871e95fb) (w 0x2942585c25b0ab1 0x1c32528c5030a0a 0xbfc3864b21862a 0x1ff63fe81069683)) (q (w 0x2d0e05f80c30ae9 0x246612989191221 0x2d1606080c50ae5 0x2d4e20d841705a5) (w 0x3c3604b59886a 0x19e25b0c7130026 0x2bfe20d841915fe 0x2bd25b1c1bd08e1)))) (q (q (q (w 0x2d820dfc01f037e 0xde427c4b618012 0x2d9e2208b658706 0xdb25b4c04b0681) (w 0xe044a74b6b86f2 0xfb403683e8929f 0x2dbe56f896696db 0xcfa5b8c15f08d9)) (q (w 0xde43174b7380a2 0x2d863898b608c5f 0x3fa137c27304de 0x15a2030c0fb00c2) (w 0x2972139c1a1034a 0xb4a52eca890882 0x2d9c56d8b7585f2 0x21245824b778882))) (q (q (w 0x13ea582c7070d82 0x1b025bcc1dd0a1e 0x41a5bdc065104a 0xcbc2564b7d816e) (w 0x22641e1866096ff 0x40c2dc4899842a 0x1ad41a886aa8207 0x2e0e029833c9703)) (q (w 0x96c47685bb127d 0x2e1644983ea8b77 0x2e1e1cd86ff073d 0x4d25c4c1cb09c1) (w 0x7dc0f14b8b80ce 0x2e3e28084f9171b 0xe841ce82f505e1 0x1eec1a5877c9723))))) (q (q (q (q (w 0x2e561b285009727 0xd9427c81f70a01 0x2e660cb8902972f 0xd945cb81e30a01) (w 0x25964b589649737 0x11ac239817302c9 0x226644c870e973b 0xba44b08379073d)) (q (w 0x2e861708b9c973f 0x129a2dac5b50461 0x11c2596c4b1165a 0x256c4b24ba385f2) (w 0xb9c2394965873a 0x2e9e17082d2974b 0x12c25d4c2e71739 0x5544814bab862a))) (q (q (w 0x1614076415582b6 0x10920adc2330b72 0x16162b38565065e 0x1f0a481c8dd0f99) (w 0x2eb622884531646 0x11c25d7c395067d 0xbdc1cf4bb185ce 0xa9c1154bb385f2)) (q (w 0xa9e2a4817903f2 0x11ca2dac5b50369 0xe7a5dac01f0042 0x204c4834bb785c2) (w 0x11ec2364bb98462 0x2ef61e6843a9777 0x136a5dfc2dd1745 0x130c31f4bc1890a)))) (q (q (q (w 0x7cc22982430952 0x15240bc85450ff6 0xf8456b86969787 0x12a4258856708aa) (w 0xaec27d82430472 0x151a5e2c50b09f2 0x78c3fd814d16ea 0xaec5e18bc516eb)) (q (w 0x142c27d84f900de 0x12bc11f81e29787 0x158c2b2832903ea 0x9ac2b244af8982) (w 0x7cc229863f0986 0x15240bc85450ff6 0x2f145b28bc2978b 0x13e415d806f095e))) (q (q (w 0x134a257c50b09f6 0x8ac0a1817509c6 0xf1c16982f90a8e 0x2de414084a908aa) (w 0xaec2578b750486 0x2d9427d84f900de 0x12a419584b096eb 0x1d3c4d087e69787)) (q (w 0x1e325e2c7350d6a 0x1c9a48cc34b1232 0x24644454bc78696 0xfb40578bc5178e) (w 0xa2c23982ed0c66 0x4cc0c889e702c6 0x5240bd82bb03b2 0x18ce037824303c6))))))))) (q (q (q (q (q (q (q (q (w 0x2cec5ce839505dd 0x18ca48cc005031a 0x123448c81910506 0xb1c197832b097a) (w 0x90c0f18149028a 0x1232319c06f1786 0x6e40e184e108e6 0xc4c34b8191072a)) (q (w 0x151c31984a7061e 0x78c3fd81450292 0x2dd41638bc30486 0x13ec27c806f095e) (w 0xd1c3a0463396ca 0xd243dd49198e8e 0x2f161a3874696eb 0x23425e4c3470e9d))) (q (q (w 0xd1c3874bcb8102 0x2f3e3848bcd8e32 0x2f463db83470fa9 0x1e3a5e9c4bf0951) (w 0x2e725eac70d0a66 0x2f5e18e800505de 0x2f5c18c89f90269 0xb4c5a78361050e)) (q (w 0x12c45e18bd312fe 0x7cc31f87fb030e 0x151422981790a92 0x13e415d806f0c66) (w 0xd1c35549f989f6 0x2f6635a86a517af 0xa45edc07b11a1 0xa60b3821100ae)))) (q (q (q (w 0xa402bc9190e9d 0xa0421a813517b2 0xf8418d8289050e 0x1fec15d869714be) (w 0xa627d84f900de 0x59e3a783510e8d 0x14c4358491991a2 0x24645eec69b14bf)) (q (w 0x8ac03d80a90876 0x84414482811766 0xb2424082f70052 0x12bc5e184b113f2) (w 0x18fc3fd818717a6 0x114c0bc854903e6 0xaec03786330a8a 0x1eda014c4fb09f2))) (q (q (w 0x242e84633902a 0x1c6248cc7cb001e 0x1cd24fcc34b09c2 0x2a943844bdf8696) (w 0x2f8e1a4872697c3 0x2f961f1837b06dd 0x1abc004800f0b7d 0x1b8a5f3c6af0026)) (q (w 0x1d1a371c4fb11b2 0xe8c0554be98692 0x1d1c1a487408157 0x2fb6220847297d7) (w 0xdb25f7c44108d9 0x2c342b14bf186f6 0x2fce5f1872c961b 0x1e325fac3510f91))))) (q (q (q (q (w 0xd243c44bf78692 0x2fee1a587e497f3 0x1cb25fec4c30951 0xccc0234bff8692) (w 0x24961a489249803 0x300e1fb83f90d29 0x1dec602c3470f59 0x2f1e5e38734980f)) (q (w 0x30262bb860b087d 0xc7a5c8c3691721 0x1ef2605c3ef12d6 0xd243dc4c0d97f2) (w 0xf6416a85e2981f 0x30461a487a28bc7 0x1d8a5fbcbf70f81 0x24944904c138692))) (q (q (w 0x139260bc92b182b 0xd243bd45438a86 0x306e1a4878a9833 0x300c34284010f65) (w 0x30761a887e49807 0x196a60fc50b0ac9 0xcbc2674c218696 0x28ee2818a3a9847)) (q (w 0x1a3a612c34b0fb9 0x30643d14c278696 0x1eb41a5877a9853 0xb1c164842a9857) (w 0x238e60188e2985b 0x1aca601c3490f09 0x308c2b34c2f896a 0x279404d4c238aca)))) (q (q (q (w 0x67c5f34c31873a 0x30d60c28bd29867 0x10d261bc17509b9 0x137261ccb6510a2) (w 0xfc0704c3b88f6 0x14641348564987b 0x2de429486b6987f 0xe044eb86b10886)) (q (w 0x10bc35183d5084a 0x1cfc35540e781ce 0x29b4354867301ce 0x1a8c27184851126) (w 0x2bb419785190d5e 0x1a7a073cc3f0976 0xe8c10882211006 0xfc428c85450a8e))) (q (q (w 0x1cfc1e485448887 0x39c26c84430d56 0x1a8c28c8aed187e 0x121c57840e78d5e) (w 0x2bb61a486a49007 0x200c2a3855b09b5 0x121c5574c3f890e 0x31060e684e2955f)) (q (w 0x310e35b852d0d35 0x2abe5578c458a16 0x2f9a623caf10a99 0x39e0738aaf955e) (w 0x1512622cc4502f1 0x160c0764c498a32 0x94405e82950b86 0x224c53686a90ce6)))))) (q (q (q (q (q (w 0x88434f856707e2 0x1abc351821103f2 0x31242a484850a32 0x1a746228be70a32) (w 0x1b544b34c4581ce 0x1a9a36ac6af0d46 0x158c2638ad70a5e 0x1ac42a086a30d5e)) (q (w 0x275434f4c4988f6 0xb4c263856504e2 0x29b41c086a90ce6 0x1b543558c491126) (w 0x121c242854117ce 0x39c34e86af0d46 0x1aaa073cc450746 0x1abc26389670886))) (q (q (w 0x2f9a221c4db0d46 0x39c6228443187e 0x159c0fc85468887 0x39c2218aaf0a32) (w 0x110e17f86a881cf 0x1ac236ac2ff07b9 0x3441f549d588f6 0x29dc00382f0955f)) (q (w 0x2b5c5b542f186de 0x20c60bf8830987f 0x1aa2622c17f0935 0xbd44054c4987ee) (w 0x345964c4b85f2 0x27645f3815f03c6 0x1a8c27c85010a1e 0xb9c4464c4d8882)))) (q (q (q (w 0x31464ef8be6989f 0x2b32629c48308d9 0x31560a181850922 0x315e177800706d9) (w 0x316617683690b7d 0x316e169830f18ad 0x2ad41b5831b0b7d 0x31761a586b4956b)) (q (w 0x317e1a584e30d69 0x2a24258819f18a1 0xb1c17a82e5156a 0x143c2868c4f0882) (w 0x120c61942e59142 0x316c4fd8bc31512 0x1a8c62c82e505a6 0x143462784410d5e))) (q (q (w 0x3132172c8a10a1e 0x2f9c241846d004e 0x22842208a89033e 0x57c4ec819093f7) (w 0x2f9c241846d004e 0x9e45084410d46 0x1a9417789f717ad 0x2f5c00381e297af)) (q (w 0x17dc35a8027030e 0x2f0c4fd83290656 0x313c35786a305a6 0x1404450850f0a1a) (w 0xb8444640278882 0x78a013c2e5004e 0x9c01442e580de 0x12ba013c8a10882))))) (q (q (q (q (w 0xa1c56949fb8882 0xb4c17a848117af 0x143c0f189d91786 0x110435786a30a1a) (w 0x2284013800d000a 0x276645084410052 0x67c5f3816f18bd 0xb8455a4c338d4a)) (q (w 0x1a8c2588bc305a6 0x9c0028c4f0d5e 0x11044ec88d90a02 0x2a246278c32956b) (w 0x2f9c241846d0082 0x143c0138ab50312 0x110445089d909f6 0x12f423e82d2804f))) (q (q (w 0x12441638a5c8313 0x2e724ecc5130312 0x9c2208005031a 0x1bc0b185be956b) (w 0x2de427c84fb0322 0x58c0c84c338a1e 0x13ec03781dd0b7e 0x14544ec4c4d89f2)) (q (w 0x12945f38c33189a 0x5cc35786a3033e 0x9c405844108e6 0x30cc4504515956a) (w 0x9c22084730292 0x1c5ce49d9956a 0x6141be836d1867 0x202c0b989d917ce)))) (q (q (q (w 0x3136220802708e6 0x3132627c5b10bf1 0x1504169830f170e 0x13ec46c851f0902) (w 0x2ad435786a305ca 0x153c0c385151512 0x11cc0b989d917ce 0x1456013880b0882)) (q (w 0x228255acc3303c5 0x140428a86bb0a16 0x6140c38ab509f6 0x11cc0b989d917ce) (w 0x1456013880b0882 0x78a4ecc9fb1141 0x20aa55ac149050e 0x11cc0a8880b08ea))) (q (q (w 0x145425484b3004e 0x13ec55a86990882 0x5cc24882c90a3e 0x1ad4013880b08e6) (w 0x27645e184d30292 0x1a6622085150952 0x1204169850d0051 0x14545e180271016)) (q (w 0x1a6435186af0882 0x1a6423d88a08d33 0x236234cc0271016 0x2f4c0c48be703be) (w 0x11cc0b986af0d46 0x145425480271016 0x1bf2415c6990882 0xb4a4ecc2c90a1a))))))) (q (q (q (q (q (q (w 0x27645058ab58902 0x77c27c8be70986 0x5cc35786a300de 0x12a4013880b08e6) (w 0x1a6422085151786 0x130c28f46999056 0x144c26949d997ce 0xb4c24089d90292)) (q (w 0x20ac34c84fb11b2 0x5cc28a84a91786 0x1104013880b08e6 0x392013c6af0d46) (w 0xeac33040e5807e 0xea43df43a7874e 0x19721d3c3a70cde 0x79a1d4c791075e))) (q (q (w 0x79e0fb84f500de 0xe9e1d383a90f3d 0xea61cd82f713dd 0xeae0e981d117cd) (w 0x1a6c450853113a9 0x13e40338b8c8a2b 0x23645b2835d073a 0x8941108be68d33)) (q (w 0x275601386b69057 0x121c27149d98d62 0xe6c17b854c971b 0xcb419986f09867) (w 0x3fc31586f28de3 0xd2438c87090de2 0xf1c1e183cf06a2 0xf3438787070e26)))) (q (q (q (w 0x74c0e88b608de3 0x1cc626c98f0de7 0x1c3c14d82a30de2 0x13042b44073879a) (w 0x100438b871f0de3 0x6c4218817f07e2 0x163c3f985ad0bfa 0x314605a83a3020e)) (q (w 0xf1c38780730cf2 0xa6c3898707079a 0xa1434d82830dc2 0x2dfa039c2810e02) (w 0x314438784390c56 0x6c40bd817f0e2e 0x2d4083858f0b5a 0xa6c15187130e0e))) (q (q (w 0xa1434d82830dc2 0x2dfe16382810e02 0xfc45638b5f0e19 0x2f82628c7130e0e) (w 0x33c09b84bd13ce 0xc3c1f68b6d095a 0xfdc3864c599786 0x1bc438f843118b2)) (q (w 0x6c40bd817f0e2e 0x163c3f985ad0bfa 0xcb407d46f18746 0x20ec057870d07da) (w 0x1c3c62886f1020e 0xb1c5bf86790cea 0xa0c370829b0546 0xa0438082850d36))))) (q (q (q (q (w 0x68c02346f18746 0xe1407c80ff0066 0x1c1c14d82a305a6 0x14bc38a41a38e26) (w 0xbe417a8471070b 0x1b8446b81510346 0x2b5c38580830506 0x194438987070de2)) (q (w 0x68e142869b00e6 0x4225bfc5fd0861 0x1a6c4cec3f1133a 0x1c2a628c3a3050a) (w 0x2aa438f4c59870a 0xe8c2a0856718b7 0x11c41c1896898bf 0x54462c8c5f0a8e))) (q (q (w 0x314414186e111ae 0x1c044dd87f30bfa 0x20c4b3870f0502 0x1c1c3898ad70e16) (w 0x68c33c82850d36 0x1c2c387808318a2 0x1c1c3788ad712ce 0x1a6c14d829f0e26)) (q (w 0x1ce0398651050a 0x143c38a85290e35 0x1c3c4c786f308f6 0x1cc2a4854d0876) (w 0x10e2039c29f0546 0x1c3433c81a38812 0x1bc6083883b016a 0x211425988b30e35)))) (q (q (q (w 0x19e412d85591692 0x1c7420384090e3e 0x2bf4422496987e2 0x14841ee871b05fa) (w 0xfc44b4870d018e 0x5fc38b84390e3a 0x225c2d681b102f6 0x1bc42c5858f116e)) (q (w 0x1c041518c4d0e1e 0x1a6c03986e10502 0x210a4b4c283050a 0x1c1c2028c4d92be) (w 0xd4c5284c598e26 0x18e41ed855703b2 0x162c43988b7112e 0x1c7c33c825b0de2))) (q (q (w 0xee44af873f0cea 0x1c4c38388410e16 0x1c3406383f10e3a 0xa04380843b18b2) (w 0xa8c142869b00e6 0xd244ed87088ceb 0x22dc1ed83530736 0x10c444a81070b16)) (q (w 0xfc4142869b13e2 0x1bc603986750e1e 0x1c40ec85030405 0x225c07582330aae) (w 0x1c612d858310e6 0x19e438f80eb8c8a 0x1bc43868ac71126 0xa6c14f87130e0e)))))) (q (q (q (q (q (w 0x1a6c4b482810e02 0x2d1a101c3f1050a 0xa1434d82030746 0x80e33a870f07e2) (w 0xe8c44a86770e11 0xa1414184310692 0x1cc33a870f07e2 0xa1434d820313e2)) (q (w 0x314403d89648407 0x1c6c17087ef06ca 0x2b1c29088451086 0x31c05a870d0cf2) (w 0x1c4c3838203015e 0x1a6c38e82810e02 0x1cc33a870f050a 0xa0c4f38b828407))) (q (q (w 0x25740724675850a 0x1bdc07f806100ee 0xd2438488250cea 0xa1414087130e0e) (w 0x25a421c870f0292 0x18615182030536 0xcb402286751059 0x3e407d807705a6)) (q (w 0xa6c389870700c2 0x80c21c870f12d2 0x100407540458546 0xa7c10085670e3e) (w 0x1c0405a89690536 0x1c3c142869b0502 0x18615182030872 0xe8c1d780ad0ca1)))) (q (q (q (w 0x17fc082843100f6 0x2d420080710b16 0x144c290871a80e3 0x1c6038871f0ace) (w 0xa7c022867900c2 0x1c7414087010536 0x1c3c142869b12d2 0x1cc15182030872)) (q (w 0xa6c14f8070808b 0x25a438e82810e02 0x10e438782850d36 0x18603982a30406) (w 0x3e407f8033008d 0x52414d80610cf2 0xb1c151820312d2 0x202c55d4033808a))) (q (q (w 0x21144ed871b08fa 0xd2438481d70a42 0x1140a481450506 0x1c7414d82010ace) (w 0x1c3c019896900e6 0xce15182030872 0xf42022c3b9129d 0x111a023c2c7059a)) (q (w 0xaec37f4061857a 0x1ce1cb862e80e3 0x218203bc06d17c9 0xae431540ad8506) (w 0x3ae15d833a81cb 0x18fa07cc5110711 0xedc03a40fb8026 0x75e165896e80eb))))) (q (q (q (q (w 0x30fa100c28f1131 0x11540c442038576 0xa7e1df8c328313 0x269a165c00b1071) (w 0x2354505432d9102 0xace15983588677 0x14221acc2d11661 0xb1c36e4389889e)) (q (w 0x5560958154888f 0xc72284c8ab12c9 0x18ae25384a90082 0x1d207dc14f01f5) (w 0x103c4c84075883e 0x236428f84fa8c5f 0x19d600e8a6a8c7f 0xbba33bc2611605))) (q (q (w 0xbbe4058441139a 0x289a36ec3150679 0x115431546f185fe 0x1bfe22882cf0def) (w 0x20e6229845509b9 0x1242430c4b50935 0x1eda248c46d1542 0x1040c84895868e)) (q (w 0x64244cc4a9094e 0x22cc54480410336 0x11e63078478929f 0x134a307c1ff0a8d) (w 0x17ea4aec4a91786 0x1f34004800f0026 0x25a617f849e92cb 0xcce26d833311f5)))) (q (q (q (w 0x13824b7c31513cd 0x19404d49918992 0x29a43af8556934f 0x27c657686aa939b) (w 0x127a505c4bb09c1 0x106c4af46158c2a 0x29461a58788944f 0x240078013026d)) (q (w 0x4c0984a6b88a2 0x14761be851c95db 0x2cc634983fb0f61 0xcf2181c9850605) (w 0x13c4a349858376 0x2d1e1b284f8928f 0x15d25c1c36513c9 0x15d2058c0b30162))) (q (q (w 0x3441f640b380fe 0x30ce18d8a1697cb 0xe8445582f512ad 0xe042a44957873a) (w 0x1942df4c3f8a2e 0xf6c51d85568b7f 0x265c15b82f29477 0x9c3594c51862a)) (q (w 0x8942a34c598d6e 0x31861108a6a98bf 0x252a62fc54718be 0x152201ec03d0082) (w 0x46421d4c638456 0x3c004801698cb 0x4ca00bc7c50026 0x1b22633c0130012)))))))) (q (q (q (q (q (q (q (w 0x1e04009800f0012 0x31a60e98b8c8d93 0xb4a635c991029d 0x146428b8c6b1186) (w 0x173c29886c09187 0x2c008801518d7 0x159c2638c3f05a6 0x121423d88c30aca)) (q (w 0x31a429b890309c6 0x159426c85469187 0x31b62d88846987f 0x1a12637c5ad108d) (w 0x41c41d8c71816a 0x6bc3098c4498e7 0x30fe61f88c298eb 0xca63bc47b1599))) (q (q (w 0x146400989190a5a 0x31a461f84570a16 0x16d2461c8c303a2 0xa0c51c4c3f82fe) (w 0x22c429689189473 0x31a60098a6b01f6 0x9c413a85371206 0x9c413a8b611186)) (q (w 0x115426d49039186 0x15742724c7988a6 0x74c46184870a8e 0x142c2a3455d9206) (w 0x1df417f87a29187 0x31c60638c709207 0x26ca63dc55b0869 0x14b42e84c7d85fe)))) (q (q (q (w 0x13246348b6098ff 0x1574112822108aa 0x320629885ce98d3 0x1574110822516c2) (w 0x8942988b609907 0x243e1855d0442 0x157411282211906 0x3c29887c29907)) (q (w 0x8841128b611906 0xa9426e4c838aba 0x31a4641801308a6 0x15942ae8221044a) (w 0x31a4641801308ae 0x31dc2ae82250442 0x8841128a6b035a 0x8941108a390aba))) (q (q (w 0x14c43eb42a58aba 0x234040865c89bb 0x15742a185648faf 0x31a4152827503a2) (w 0x1c040bf8716854b 0x4c00486d08a87 0x31c339455d801e 0x2dc33d46d1817a)) (q (w 0x1944041870a9473 0x20cc41d40838fae 0x1ed42ae4c698362 0x4c00485ce8abb) (w 0x2462641c7c3001e 0x56446b49198026 0x1f62643c081190b 0x31a23ecc71d02b2))))) (q (q (q (q (w 0xd942844c8982fe 0xbdc17c87ee8a13 0x4d418b83a89917 0x1fbc27e846700ce) (w 0x3941c388511706 0x14244a58c8b05a6 0xd941f5896b121e 0x323605a8b0e9917)) (q (w 0x2a3a647cb8b0739 0x61c5fe4c9183ba 0x324e10a829497fb 0x163a37ac4830de9) (w 0x267c53449839306 0x1a0c2098566992b 0x1e7264bc7a10f1e 0x151264cc52d0a66))) (q (q (w 0x1f4a64dc45708a6 0x6cc423871702b2 0x327e25a8c44993b 0x2134650c00d03c5) (w 0x1cfc2898569047e 0x8fe22b833b0a02 0xaf415d82c50675 0x9841fd89cc9947)) (q (w 0x3296033839c939b 0xf72653c11b10bd 0x1fcc41d46e58dca 0x17e42c9883a9953) (w 0x172e1fe85ca9957 0xe22511c25d1445 0xa541ff83fd03de 0x7be25a893f0aaa)))) (q (q (q (w 0x32b61ff83fd0ba9 0x172a657c3750711 0x182421f45cb87fe 0x14142838c088c13) (w 0x141e0b189fe8a0b 0xffc1fe84e90b99 0x170c44b893f0aaa 0x298a274c4b5052e)) (q (w 0x11043cb45cd81a2 0x24ba4ffc5311932 0x21942aa492f86d6 0x298e2598a7090cb) (w 0x10043c7883d0d05 0x2db2538c3f107ee 0x176416c4c09862a 0x32c64f388628bb3))) (q (q (w 0x32c2659c2b307b1 0x2b32067c3ed019e 0xc5c0384cb182de 0x190429e8a7280e3) (w 0x2a6a29ec5571606 0x14e629e853b0a72 0x151a061c0c30ad9 0x94c5dc453d88f6)) (q (w 0x1c2c3ce81db0e86 0x1c2c4ff84fa8c83 0x57c6294a9b8f32 0x14c43cb4bb98882) (w 0x143c3668bb918a7 0x6143858a9b1086 0x6160bd86410f32 0x11643cd88c109c5)))))) (q (q (q (q (q (w 0xf4411186cc8c83 0x7340e58abb06f2 0x1e6c320853d13ae 0x172431d81ee9183) (w 0x12d424d861911d2 0x1d6c21788c103df 0x2306249817b0a9e 0x10e254dc1b90c81)) (q (w 0xfc43418cb58242 0x8d449f865d016a 0x17242be863b1926 0x12d424d861911d2) (w 0x149c46087911536 0x13f421e84491086 0x1d0c129870b09f6 0x614249817b0d4e))) (q (q (w 0x1b32460c4e70e52 0x1e6c32081cd0396 0x8c4102884a9537 0x155432185c90afa) (w 0x143c3cb8a9b096a 0x230428188430a62 0x5ec3a182530e16 0x1c2c64c8729030a)) (q (w 0x1e3c06389be830b 0x33a460c2fd062a 0xfdc3c783f114e2 0x26fe18584ac819f) (w 0x17245614a9b897a 0x312c24086430a9a 0x140c25982d30aaa 0xa45e184a911b2)))) (q (q (q (w 0x210c29889ff0f2e 0x94c385875d0f2a 0x12b2561c7990e86 0x1c2a65bc4bd061e) (w 0x2b0e5618cb99932 0x1c2a65dc4b30bed 0xcac47d4cbd98a6 0x11ec2a780cf0bee)) (q (w 0x33e4e984010d06 0xffc1fe83f70061 0x1e6c49f89ad03de 0x1e4c3ad8335019e) (w 0x13ea018c4e70926 0x1e6c21e84b51216 0xd243bc80cf0062 0x17042e188e9112e))) (q (q (w 0x1e4414a88430a4e 0x2192018c4930e16 0x8343ff40cf8a06 0x31c3f988130466) (w 0x20a0f7c25311fe 0x1fcc4eb8109079a 0x212c36685c10a1e 0x11ec27181cd0396)) (q (w 0xf34041810487fb 0xfc41f68435015e 0x225c4d6893f05fa 0x17042e187f311d2) (w 0x1c2c0f7878f052a 0x13ec21e884304a6 0xff43cd84b5019e 0x1a9c12980311086))))) (q (q (q (q (w 0x94c104885c8063 0x1d0c3858cbd0062 0x61464c8ac30d4e 0x241a018c7290e16) (w 0x20ea067c2531952 0x31c11985b90af6 0x140446c836c830b 0xc6145803083df)) (q (w 0xff62ac849707b9 0xffe1a985031491 0x125e44b88b71475 0x2d434184091565) (w 0xc614180309217 0x1e3a51dc1030469 0x1522485c0c71216 0x1902524c50f0442))) (q (q (w 0x2d4480464186a2 0x15b2561c6831203 0x79c29e456d8112 0xfc453883eb0ff6) (w 0x23e4538c7291612 0x1e3c42185310f2e 0x1e444d080af018e 0xc40ec870b0242)) (q (w 0x216c64948f98e52 0x2686385865d0106 0x23e45614ca984a6 0x94c01881d91952) (w 0x23e639486a70e86 0xc543cc84e91359 0x7043cd833d05fa 0xd243cb877914e2)))) (q (q (q (w 0x1e4c3ad88430a62 0x1e3c05788e90e16 0x17044098233018e 0xc40ec8253052e) (w 0x68c3c844e98e52 0x2d43c7868309d2 0x17044098233018e 0x94c01881d9052e)) (q (w 0x82414a44e98e52 0x1e5a538c7ff0b82 0x1c2c42185310c82 0x1d0c35388f909d2) (w 0x204c2bd8a7089d3 0x1e3c06382330b72 0xfc450246418d4e 0x223c1e684370a92))) (q (q (w 0x170431d82950422 0x1a0c05a82331026 0x190427487910346 0x94c01881d90e16) (w 0x23e439486a70e86 0x1a9c3a187291952 0xc6145870b1932 0x96c05a840102b5)) (q (w 0xc6141803082b7 0x68e13c827b0d99 0x1e7a274c2970e85 0x142c42146418a4e) (w 0x1902502c56711f3 0x3b2538c70b183e 0x3b62e18583016a 0x26da2c1c2510ff9))))))) (q (q (q (q (q (q (w 0x15842704ac3933e 0x190628586409953 0x1fdc1484cbf8ace 0x32d620e8cb48523) (w 0xbf425084990f31 0x1e3a660c4b3087a 0x330e05780c707da 0x3316409820d0465)) (q (w 0x23a46608cc3020d 0x92c14a85c10fe6 0x1d0c47c84fb0ac6 0x130422448f98d4e) (w 0x181c24183c7198f 0x142c45888c30a92 0x1e5447c8211111e 0x270a47cc1a30eba))) (q (q (w 0xd4c1b680690156 0x1e3c27e8791018e 0x157c07880f3083a 0x23e41f88413083e) (w 0x32fc38540ab8d4e 0x1514240879681e7 0x270c1d188430a62 0x157e38584fd06a6)) (q (w 0x31c2af855b14e1 0x29b420e878f0f22 0x2ac07983f10826 0x1a9c394875d0f2a) (w 0x158a055c0310f42 0x330c32084fb1982 0x17043f988e9020a 0x324c1258a0481e7)))) (q (q (q (w 0x1c2c32e808301e6 0x1ca401886a70f42 0xd4c42c83a681e7 0x22dc2fe83db0862) (w 0x31c3ff858b0fe6 0x104c20e878f0f22 0x2ac04180f307e2 0x1e8435387430e52)) (q (w 0x33144dd40ab8062 0x3ce14b85c10fe6 0x2d43a182510e16 0x2ac35387290d06) (w 0x2d41288290874f 0x157e1d38cb88523 0x1e740ed89010d4d 0x19063a182510e16))) (q (q (w 0x23e60fa81f70acd 0xf1c27c8483198d 0x8a40bc806f1186 0x159c13c81a303c6) (w 0x32e4421850b0c0e 0x157c3d0875d0f2a 0x223c51841a38062 0x25c2480c0b50e86)) (q (w 0x142c3038567034e 0x68c34186411202 0xc42af86a70f42 0x30042b541a38e52) (w 0x18c0a481f701fa 0x7a40f2800d00d6 0x3f40d48c0083cb 0x2e3c006806b00c6))))) (q (q (q (q (w 0x159c2b484f303ce 0x94434181e500c7 0x1ca42af81a30496 0x3f63a180310f42) (w 0x7640ed83a70f39 0x1a9a0d1c70b0e52 0x18c05541a99342 0x944341824b0f42)) (q (w 0xc407e87430352 0x18e3858c990e52 0x1a9c20981850f1d 0x3f624284e28157) (w 0x2ac34180ed09d1 0x28ba055c3f10d4e 0xd541d840ed818e 0x22dc2fe83db0862))) (q (q (w 0x1e7441d858b0fe6 0xf3c09d859d114a 0x84444782170426 0x28438586cb0f26) (w 0x3b414c8743018e 0x29b420e878f0f22 0x94412686830826 0x1d743ca80ab049e)) (q (w 0x2ae1f886a70e86 0x104c3c780ed0531 0x18dc64640ed842a 0x3b43418251016a) (w 0x68c03180ab0cba 0xc43d0870b0e52 0x223a018c6a70e86 0x159a031c211114e)))) (q (q (q (w 0x81411940ab8a16 0xa2c01840ed852a 0x6162c981068063 0xc20d1c2750d99) (w 0x82c11840318506 0x2cb20f2c1af0353 0x7a618a81e79672 0x225c0f28a630aa9)) (q (w 0x17042e1880f1026 0x3264629891104a6 0x32644ff80290a06 0x84e38586ed0f42) (w 0x796407881303c9 0x212c10282070b69 0x93612981e50b82 0x84c3cc824f82fe))) (q (q (w 0x1bb438587291086 0x84e3a187a10062 0x138446f832f05a5 0xe9e41885c086ab) (w 0x79e018844103cd 0x79a274c17f0f31 0x4220f3c7291182 0x21cc2bd8231041a)) (q (w 0x1ca40d885ab0b5e 0x157e38580310dda 0x1b340bb8adb0de9 0x47c155894f034a) (w 0x79c427865d044e 0x16ac2d788b70af6 0x1bb4385875d0362 0x1e5c10987a10062)))))) (q (q (q (q (q (w 0x14c44ff80290a1e 0x2fc06141e78e16 0x2fc0818236817f 0x83c10581530ae2) (w 0x83408540c382ae 0x13c41f74103845e 0x1e6c17e853d18ee 0x10fc0b48c9f093e)) (q (w 0x2d0c05f860b0ae2 0x1bb436587930eb6 0x1e3c057879709ce 0x22446b40bf818e) (w 0x89c0818237017e 0x24dc2bd884f0cba 0x6d42d585af10e6 0x1b2c3c9875b0186))) (q (q (w 0x96438585310dda 0x1a0c0f3879904ae 0xc42af824b04b6 0x22610987290f42) (w 0xb4c2408c4b15a5 0x1e5c014850d1786 0x5fc3cc853113fe 0x1d743ca808902f6)) (q (w 0xc4376870b0e52 0x1c2c4218c990f22 0x21c2b640898d4e 0x16dc107890c810f) (w 0x8da05fc2351476 0x16bc439857b0206 0x95c06181b50b56 0x1e4c3ad80bf04b2)))) (q (q (q (w 0x1a9c485870b0d96 0xb4c2408ad2817f 0xa42868bc312ce 0x1e5429889ff0f2e) (w 0x5fc3cc870b0eba 0x1bb442180bf02f6 0xc410980890f42 0xa143858c990e52)) (q (w 0x259c21d40898426 0x30e21c841b017f 0x23fa081c5310e15 0x42e3cc817f03ca) (w 0x76410288b113fe 0x1c2c4ff84ae82d3 0x79c61f879883cf 0x42a0b4c70b02d2))) (q (q (w 0x1ca40b481e7040e 0x22401886ed0e16 0x1d0c421870b1932 0x1e6453a8c448217) (w 0x151421e84410746 0x29b420984810d2e 0x2ac25983f1083e 0x1d743ca850b183e)) (q (w 0x14c464c87970f22 0x210c12886830496 0x1c2c39487430216 0x42e04480310dda) (w 0x1a9a0b4c2710345 0x120c62f41a3850a 0x31d2106c27502d2 0x10f41068c1f0966))))) (q (q (q (q (w 0x5fc28587971162 0x12cc60f42138f32 0x142c21e820d188a 0xb3442889e8841b) (w 0x224c2b3422f8592 0x230c138848104af 0x1bc34b87fb03c6 0x24c410684f9045e)) (q (w 0x1e540ec82310b6e 0x5fc28582a50eba 0x1ca404489fb0f32 0x6a2117c0310dda) (w 0x84c10686190afa 0x1e640bf822f1162 0x40c3cb870b13f6 0xc437680890216))) (q (q (w 0x1c2c64c88430e52 0x13e40a482e48353 0x159a117c4cf1162 0x83411742598a22) (w 0x307c0558799065e 0x1bb439489fb0a16 0xa940d4824b0062 0x1e5c421810b0112)) (q (w 0x82c109420d8206 0x1e62109cc9903b2 0x18642d881e7120a 0x2243858c99041a) (w 0x1ca401886ed1086 0x2ec05c8572845f 0x4ec2cc85bd04c6 0x325c06381a28173)))) (q (q (q (w 0x55c0a980b904aa 0x6541098237045e 0x18640bf84cf0afa 0x2ac1068799065e) (w 0x32640f3850b183e 0x1d6c0818843054a 0x1c2c39486cb0f26 0x2242a780310dda)) (q (w 0x6a4125810b051e 0x2ee04186a68173 0x1a0a081c38106a9 0x92c12880ab083a) (w 0x854031865c8217 0x792031c7430e16 0xa4c2e081e709d2 0x1ca408580630e16))) (q (q (w 0x1d0c42180b90112 0x30a018c0310dda 0xc464c40638232 0x186c22440318e16) (w 0x1cfc20a869712ce 0x2ac4cc84c3099a 0x8940b486cd183e 0x142c3ae87950442)) (q (w 0x13e41b581e28217 0x120c22488b10d2e 0x2ac260827102d2 0xf241e284191442) (w 0x42c45288c312ce 0x2243ae87950a16 0x326401888430172 0x31c24b40318e16)))))))))) (q (w 0x14843cf408987ee 0x220c04440b98f3a 0xbfc5034089818e 0xafc2f683b08217) (w 0x66c0d284ac8277 0x5a61d3829682af 0x1a384a6 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053941280395296874),(19,1094503917570736158),(20,1121530463943221474),(24,14362820694),(25,12953460790),(28,1425454),(30,1094495120404078731),(34,68917073748282960992985282),(35,1008925627905581208),(43,1080987069697228864),(48,16242262243),(49,9187505493130475724957),(56,8080624277619236724887),(57,119861331779735),(58,9335146994218279608473),(59,133055739748507),(60,544757697290793403921059741836),(65,117657944973335),(67,117570471175457090184601610),(68,8458542304514273450104985848602655),(85,1139547611231649980),(86,106108710928407),(88,123615100178952994481725446),(89,1012654900665982928595003260938),(92,136355683942486),(93,963857191877132311),(95,9187505493131147100320),(97,9187505493130475733149),(103,562999985562935327),(114,1026942225639629000),(115,9335174030106943537182),(117,1026942225236975816),(118,96725650417215588662698010),(121,19647258443769185900404762),(124,1139544312226996437),(125,1026919683100868776),(126,136905372541104),(129,8892357585753643434160),(133,104576031414278396255363103),(152,873790146729820294),(153,873792345753075846),(154,873796743799586950),(155,124804368777350),(157,297135835857889432578000699416),(158,873791246241448070),(159,873793445264703622),(160,873797843311214726),(167,107214464712872),(170,2089335797133173826439968242941962),(171,129206173704365),(173,4612122900030191558685),(174,10847144912192706764806),(178,95668787273862),(179,131956429291584),(180,481920898283561007),(188,136905573990569),(192,2170465435547780508135207559380998),(193,10994736881380184383498),(194,29058392090),(196,72846525446946367144100034),(197,1062978718233223343),(200,837765199746654346),(201,1053944579064422538),(209,563008781655957551),(223,11879637135),(235,9298280542513911234761),(241,102266662445202),(244,8670987648569691291822),(247,8966135553199758000274),(256,8265118744344961491001),(257,75264044968212307621019794),(268,9150449786876590481433),(286,113812943519879),(287,2765625921717467369494812263307431251170148523),(294,4611978784842451378218),(295,4612167939325604323375),(299,76473561128674390548431036),(300,1139544311153205436),(311,869298643206905910),(313,139102986313901),(328,2398342472748662759446),(335,1121514518809747640),(338,139104932995265),(339,9187577545776375799960),(345,34458075595187426402336786),(351,1769969634775760962),(357,8412683683694915035271),(364,1468229559387742214),(367,68916704736828746720600217),(370,116010960453811),(375,73450914556265487358607560),(376,4908912642396202648349303235002568),(377,8486466158039662133442),(381,1121523315305423046),(385,1035947225669820618),(386,12175328513094859710474),(387,12175328519691929477130),(398,981897982156300426),(399,1053955576194228362),(400,1053962173263995018),(406,8634067138824709456076),(409,1135039612953886861),(413,9298276039463033012434),(428,9335174029561080512725),(438,981902380739747986),(439,1089990970819895442),(440,1089990970954113170),(450,15435751478),(452,36272091640008665385680948),(468,70428415467721786926940354),(469,8892199937224012447774),(483,9187505488733100589209),(499,8966090515553747280019),(510,7708172341677700124820318760296474),(511,74054491540395679445123098),(531,1135030266232520860),(532,1094495120471548054),(545,8043492043707663343646),(546,16242229475),(547,8486488679886425268418),(548,15705358563),(550,277331515939669829996165742636),(571,1657391190910009385),(572,297137347494842329581366870050),(582,1080992019110232232),(583,9150670557827942875336),(584,9150666051479267508390),(587,1032515441575152628765896966170),(590,13355929156954310008879),(597,8670987641972487217325),(599,1139547611231772898),(604,8412728725739107090582),(610,1139547609419415733),(616,9298244509318241878237),(617,1135039063399170220),(622,133056342933559),(642,2535600817310809674953263623241762),(643,1040455772629491847),(644,8966144560948835467414),(650,132506788806686),(654,1135041812513841332),(655,1135043461982617780),(666,14352107383980324208694),(668,4612231007314788229180),(670,1121530463808970936),(673,1053944571010342955),(686,1008905284121591904),(695,120410415939723),(697,14942159955973048975366),(698,15089733908562725388294),(699,15089887040847405711394),(700,24763703352),(701,3514655),(702,3547451),(703,37782916774058281973399612),(704,3449113),(705,292766413452714010),(706,76473561110659443088392348),(707,1715922039589806106),(708,1292601819780579388),(712,1121530462063755417),(713,3547423),(714,14499591230488700059682),(715,14647165183078376472610),(717,1787984033285242946),(719,990912328437547147),(724,27716345894),(726,3481903),(728,3547439),(729,1040450275608510671),(733,309519165923766777377276010522),(735,5829869268256850755614),(740,3547457),(741,14942425704640249831490),(742,8670960626971927077021),(743,1035908187906162790),(744,1089951383434608754),(745,1080944184179867760),(746,1837523629186318402),(748,1837524728832122886),(749,972895731106570441),(752,3383631),(753,7342218522535402266698),(754,3514703),(756,8966104026902922125513),(759,702641815480746012),(760,2842945),(761,23287029786),(763,136905372827879),(765,1116972981198831736),(768,3514721),(769,8892375595203209781421),(771,1139547611231781084),(772,222109000056931),(775,1121523863249158325),(776,4169450608248966889514),(777,2973999),(778,1562807901146923050),(782,123709555318987),(785,9039931538342447481026),(786,129758144356491),(789,8707921672962785788108),(790,1094498417932353582),(791,1139539913039519931),(792,3449209),(793,131956832206950),(796,11585118278274758623261),(798,209463475404888),(799,9298276039463032750258),(802,27917541402),(806,684627416971264024),(807,9335174022963675021472),(826,118211594018951),(827,4612208486566060294173),(831,1441187618846343197),(843,9003105606939157643476),(844,1094498968695120058),(862,175926222970905),(864,80273610948662),(865,864771402066083904),(866,132505983885488),(868,927840490828922958),(871,981864992377716826),(872,711654509138894875),(873,64080595611984007657504902),(874,12765628834750780792858),(875,76473708761179824573751496),(876,11584825526706189361181),(877,11584848044704326213661),(878,129207314800782),(879,1135006073687965820),(881,9298276039463032791218),(882,27808651491857247890653210),(884,1139544311153000629),(885,37782879876059934434238490),(887,72846340947973834312057026),(888,37782916841612276182507549),(889,1085473625149415478),(890,1121523315305357481),(891,8671001163217602461900),(892,12765561280206010277917),(894,614091710584585833374241325254),(895,129207985979598),(927,9335079445721964413122),(943,3121499),(946,1040455773166624942),(1003,963853886832238615),(1004,1117019159478525991),(1015,1094495120471548102),(1016,1117024664017289336),(1017,3383583),(1018,2629919),(1019,176473696845846),(1020,113813010866315),(1021,102266997989522),(1022,35738154688538),(1023,1288079525166702614),(1024,783720354011013254),(1025,136905372410025),(1026,19260776504),(1027,113812742267015),(1028,8264979067335235330075),(1029,1094503917638443206),(1030,8412692696941886718105),(1031,3383599),(1032,2892063),(1033,3383611),(1034,131956831207521),(1035,131951999328286),(1036,35738154819626),(1037,1058466873409683663),(1038,127008023109834),(1039,74962256293719262832951494),(1040,16174678125),(1041,113813078196363),(1042,13892804747),(1043,136354475212913),(1044,9039999100585275711690),(1045,9187347845151808798750),(1046,13825220662),(1047,8855419025868775497821),(1049,2482463),(1050,8855139778499468304443),(1051,131956429242426),(1052,16175112368),(1053,157236270161951),(1054,1094495670428213395),(1055,15034073142),(1056,2031703),(1057,2031830),(1058,2031846),(1059,166033436925999),(1060,8965991420966902775942),(1061,1441220604597854264),(1062,851278747542053002),(1063,157233854013465),(1064,133605831188693),(1065,2629947),(1066,139104396075240),(1067,1121523864993988761),(1068,1139547611231568050),(1069,21542199318),(1070,35738154688534),(1071,123708548317337),(1072,13356005721448725102634),(1073,963850593868234838),(1074,4612208495362153349176),(1075,176478126571608),(1076,3481935),(1077,25569009724),(1078,3383643),(1079,3579082731499056414794),(1080,2842939),(1081,3416379),(1082,2580767),(1083,990912328437964954),(1084,15033311286),(1085,35737886384166),(1086,1139536612692541596),(1087,878304192523108507),(1088,14765744323),(1089,1414228693312036890),(1090,16980418780),(1091,16644685902),(1092,12885614656),(1093,14362869824),(1094,14362591262),(1096,16912449623),(1097,9335079443522806939842),(1098,1035951067181662287),(1099,3416445),(1100,8707921672960638042284),(1101,1747451636638908482),(1102,16980418748),(1103,15101272217),(1104,16644292638),(1105,990912324880752787),(1106,1139547611231617208),(1108,436899747295928380),(1109,14430003350),(1110,16644571200),(1111,16644833376),(1112,1139547611231699122),(1113,1094504467595583658),(1114,35738154819622),(1115,3416411),(1116,9335079445721628868802),(1117,127008023109774),(1118,1139547611231748312),(1119,2744607),(1121,1139547611231748280),(1122,113812742463627),(1123,932353986195079302),(1124,990912328639307915),(1125,1134992872366907451),(1126,8929061886975671803965),(1127,1630433372470599754),(1128,35737886253078),(1129,1040450275608486035),(1130,16309330130),(1131,25841073643542),(1132,133605831123122),(1133,16174620839),(1134,16711983288),(1135,132505715417264),(1136,3481969),(1137,1135030266030686301),(1138,1085494518286459078),(1139,129206173802669),(1140,3383659),(1141,127007485706375),(1142,94905289007684416478355482),(1143,118211392684167),(1144,118211392954503),(1145,864792845160399020),(1146,1695939),(1147,3121515),(1148,139102986346675),(1149,1135039612953886924),(1150,113809588076679),(1151,226503757889592),(1153,8265123242997524987979),(1154,1360145915297783846),(1155,27649384508),(1156,175930249584669),(1159,14698438810),(1160,175930249584699),(1161,563013731203162141),(1162,1116976274834137143),(1163,173177443942456),(1164,8929251051358054056050),(1165,9150422825756194070571),(1166,837705268711596057),(1167,990912328639144095),(1168,131956428505167),(1169,129207784038539),(1170,16107815009),(1171,1139543212648317098),(1172,76472970792326687528386754),(1173,131956429406286),(1174,118211393175753),(1175,1094495670428459155),(1176,3481963),(1177,139104060407989),(1178,11585073225236054728730),(1179,3416427),(1180,139102985756733),(1181,132506990731465),(1182,1058466323049865370),(1183,14020088508102268911676),(1184,355825057190371354),(1185,972895730905194646),(1186,1013428127551529110),(1187,1040445326933483655),(1188,131954280882240),(1189,1094495120404332698),(1190,68916704772862492213305538),(1192,1058469622188753101),(1193,7084252354570109820987),(1194,118211594215559),(1195,8412710711340798935190),(1196,113813010899103),(1197,118211594494102),(1198,9298240006267967209642),(1199,8412728726839155589314),(1200,968389382498336903),(1201,123709823377565),(1202,1116991675178483832),(1203,9187505493132019597506),(1204,13355924648408021327914),(1205,120410617782426),(1206,1044962121035858055),(1207,129207314800775),(1209,9187573055923462873301),(1210,8412728729038447247554),(1211,123709554942103),(1212,986402131606552718),(1213,1013430876934234263),(1214,864792845294567576),(1215,75264635363109006095352008),(1216,113812742332555),(1217,19260629034),(1218,932356185419800747),(1219,9298280542513307254996),(1220,131956025802831),(1221,139104060407869),(1222,76473450479740094625972418),(1223,16106922038),(1224,139104395591853),(1225,8634116677871190270156),(1226,1094498968963555482),(1227,129207314800838),(1229,1121530462063894697),(1230,995348849868660758),(1231,2842911),(1233,1292566082363932698),(1234,1121520016703504534),(1235,711653963477475462),(1236,1441220604597829661),(1237,1085497268072095913),(1238,13356005721448725102666),(1239,136905372786864),(1240,1585320401323089943),(1241,3394610777814538117142),(1242,4612122917624928018491),(1243,104576031414278396255133725),(1244,32342381650910976496230442),(1245,1288061931101593622),(1246,1040449725517127830),(1247,1062978718568915114),(1248,133597307232307),(1249,3579082731499056414746),(1250,1139539913509396685),(1251,711652314142883979),(1252,1040449725315375251),(1253,972895731106177177),(1254,37783211917454912755327005),(1255,73450877590710949338775753),(1256,74962256293719262833090758),(1257,75264524642054433703206972),(1258,1058472916629209118),(1259,1121530463808970968),(1260,1058432781501906974),(1261,16644694215),(1262,1053962173465329862),(1263,1121523315976634537),(1264,194065882890262),(1265,569520428081687583222958457026),(1266,118761685926023),(1267,13893189767),(1268,5132066196407620016681475903127746),(1269,113257281757238),(1270,1288077325875011610),(1271,69521204589670402503540930),(1272,123159128031262),(1273,130307229155533),(1274,616567892894588977933727752392),(1275,136904298954967),(1276,129754183884854),(1277,1139547611231772903),(1278,11584965138294637936671),(1280,601710194387062244390360170690),(1281,8671005660219421860034),(1283,12765561280205473407007),(1284,1058466873409683661),(1285,139104396075184),(1286,123709555220639),(1287,1121529911972372658),(1288,616563661100750440629039333570),(1289,1085497268340605101),(1290,3514715),(1291,986403780672577675),(1292,626471413208890032881827225804),(1293,1139544312227045589),(1294,16106774582),(1295,76473450461721297264574638),(1296,76473561164708137047490754),(1297,123617277192009961460531234),(1298,13892698187),(1299,68917073748281861346967709),(1300,9187573055923462799573),(1301,104576695564619044209549341),(1302,157788307726395),(1305,4611978784842518355994),(1306,4612095881731566403615),(1307,4612095881731566198806),(1308,6862891406993494630427),(1309,2213875024314985824278),(1310,134156726722611),(1311,76171514199766513923948765),(1312,1139540462862344379),(1313,1121520016971981005),(1314,1878069771875614780),(1315,238048629981240),(1316,1121529912375124149),(1317,13825351734),(1318,309519165923766794971811274812),(1319,15033032758),(1320,133054732320881),(1321,3394610782210705539094),(1322,4612208486017445355549),(1323,940939013525403965817992208413),(1324,1139544860908806301),(1325,9298240006267967611082),(1326,76171292834334579537576138),(1327,126454440845342),(1328,118761685827607),(1330,563003285641371677),(1331,157234122448925),(1332,12765709898993713274909),(1333,124806650757288),(1334,9335079443521531822237),(1335,76171219020334487643455687),(1337,235851754471512),(1339,8929206035155875692742),(1340,1085494518957547718),(1341,1085494518957662409),(1342,1121523315976626377),(1343,8966203116541158547657),(1344,132506990485703),(1345,16107962422),(1346,1053962174002225353),(1347,623996742166823858302160109778),(1348,1094504467595583690),(1349,1139544311555875029),(1350,1044962121573015718),(1351,1139544311555596466),(1352,63140865398124028221031242144504447042),(1353,1085496717980950733),(1354,129206508961931),(1355,1040450275608510665),(1356,4612208489316651565116),(1357,1085496716705767594),(1358,626467483757195877473953833154),(1359,8966104026352293486731),(1360,127008761258150),(1361,139103322202328),(1362,131947905540150),(1363,1135043461982617789),(1364,1585335794821431325),(1365,1040450275608019079),(1366,9335137998014275797193),(1367,990912328639144093),(1368,103916332540050),(1369,123709823656093),(1370,75264229494205887253414082),(1371,1085494518286573769),(1372,8929264583050610270409),(1373,1135039612953878729),(1374,120960977158219),(1375,9335137998014946812064),(1376,1116928445541433369),(1377,86744375574962615928217629),(1378,68916926165314924583600285),(1379,8412710713539151020189),(1380,1040450275608092807),(1381,1139547611097555175),(1382,1044962122310992040),(1383,1139544862318362829),(1384,1135039612953886923),(1386,1085496717980852429),(1387,9187505488733838868674),(1388,1121523315976560841),(1389,70126220951343373106135234),(1390,623997044361412295409798979800),(1391,132506923630797),(1392,1121523865061171353),(1393,1121523315305160857),(1394,616564265785070719723181228206),(1395,9187564043226314375342),(1396,616564265785070719723181252782),(1397,1139539913106481325),(1398,564559297457987292910505246854),(1399,9150301215920327696438),(1400,132506721919145),(1401,175926223003677),(1402,97318457368710),(1403,9335174030111171870889),(1404,864788446912536744),(1405,15101263965),(1406,1094503917571096746),(1407,8302030241391251529782),(1408,4612122918174683832379),(1409,4612208486566060326968),(1410,73450582456301171074187318),(1411,7784962898852928225354),(1412,75264524642054433703206971),(1413,14020088505352482938909),(1414,139104597278893),(1415,1288059732078313497),(1416,130306826453197),(1417,626472924476817990714052501698),(1418,66499000473371151367766155),(1419,9187573052624927908041),(1420,1121529911972421813),(1421,75264598474127207284015278),(1422,129206509478086),(1423,13893156939),(1424,1058459725509378102),(1425,1044962122311327951),(1426,1058466323519676623),(1427,71032878391041000176476354),(1428,1040451924875927757),(1429,71032804572534009650282690),(1430,8670987639222433071242),(1431,118761685901447),(1432,9150566931049000927325),(1433,9039931532844889342146),(1434,1139544861915447469),(1435,68916852301775236653883546),(1437,129207784562827),(1438,127007486197961),(1439,1058472920723677391),(1440,981843547941068854),(1442,122407096840658888262115334),(1443,1099011914909573335),(1444,14020088512500852293692),(1445,8265136760399987286172),(1446,1121529913046376658),(1447,1121529913046393045),(1448,1094495119531794579),(1449,8412728729037172129949),(1450,9187564043225576104141),(1451,1094493471136465043),(1452,8412728726288393060509),(1453,9298280541963685560521),(1454,623997044324487280414646960322),(1455,3579082731499056226335),(1456,98967590600758),(1457,1044962120431968431),(1458,133605831155925),(1459,1094503917571219669),(1460,932356186829086859),(1461,981904030141407378),(1462,120960977551507),(1463,616566986015765833424005963970),(1464,1044962122311000233),(1465,113812742463647),(1466,131956428636239),(1467,4929207435329698817189611755372738),(1468,1121529913046163637),(1469,932330345151381558),(1470,157236269932573),(1471,226505905635416),(1472,131956429013022),(1473,1094495120471548039),(1474,76472970792326687394119834),(1475,7969961822627082592394),(1476,132506990272685),(1477,873796744135131270),(1478,136905372336297),(1479,1094498968359354514),(1480,73450730012249808406995078),(1481,131956429406304),(1482,1094498968963571890),(1483,1094498968963571893),(1484,16616688737389691836617105506075492358),(1485,8966135553749580988562),(1486,1040455772025503878),(1487,968391031765778567),(1488,8523413693780588871814),(1489,1040450824424702118),(1490,1040455773166624934),(1491,69823878766432928203858114),(1492,8523413693780991524998),(1493,1058470171944542378),(1494,125908511481958),(1495,977399330801049742),(1496,1044962121573064870),(1497,128107534688406),(1498,127008760782983),(1499,1040450275608436886),(1500,9187573052624927580329),(1501,1121528813870399654),(1502,136904298463385),(1503,1040450824827379878),(1504,136905372827849),(1505,129207784546474),(1506,1008911877231206464),(1507,131955221282874),(1508,1080969470195392576),(1509,292764765795901465),(1510,131956428365878),(1511,131956429406262),(1512,1080990369439334479),(1513,1085496717980573866),(1514,14631485530),(1515,9187523510829668040891),(1516,1080987069696950302),(1517,83017490432031),(1518,15436333086),(1519,131953878229050),(1520,131955220553782),(1521,113262180704314),(1522,990912328102273181),(1523,810742502202261534),(1524,123158187860032),(1525,123159128309824),(1526,1094503917571063974),(1527,1094503917638443174),(1528,995415378779332754),(1529,123159128260666),(1530,16108003425),(1531,138553499172988),(1532,133054732320865),(1533,136355548954703),(1534,1139539913509134509),(1535,123157785206842),(1537,128656685744225),(1538,1080983763846643791),(1539,1080983771161567322),(1540,1058466873409659027),(1541,8634062630277010899082),(1542,133055941034098),(1543,128657893703759),(1544,123159932780623),(1545,15033983055),(1546,131956429406287),(1547,16107962574),(1548,119860592648282),(1549,136353267253345),(1550,136355548954721),(1551,1139547611231781052),(1552,113259899133976),(1553,9335151511563211866284),(1554,131957099675727),(1555,131951864963100),(1556,123159933730906),(1557,131956026753114),(1558,1135028616763613340),(1559,8633787863964255625246),(1560,7969961829221736317074),(1561,1058466323049701515),(1562,1085496717980590253),(1563,1085497268139139241),(1564,133605831221461),(1565,1121528814205984944),(1566,7490215850328657715346),(1568,132506721837225),(1569,16241639454),(1570,13355929156955920621615),(1571,1121528813937426601),(1572,8043492053604476100638),(1573,1094503917571219657),(1574,9150612004984600494274),(1575,2842927),(1576,8671005662968670707912),(1578,614090803705735664516096958635),(1579,65894353330339971014918343),(1580,1040418382992457758),(1581,12987642788329841672221),(1582,131951999180830),(1583,9187577554575019221164),(1584,9187500971938058436776),(1585,75264635255001721095913624),(1586,123709554942109),(1587,68915929865476964667949194),(1588,409860004838195231),(1589,126453636219014),(1590,238051448545327),(1591,233653402034223),(1592,981870484633411611),(1593,1288149350664855583),(1595,9187564043226314031272),(1596,1974501),(1597,1139545411805782232),(1598,32342160285471893740576790),(1599,1089951383434608695),(1600,1035908187906162743),(1601,1035926881885814886),(1602,463901001343295510),(1603,463901001343295513),(1604,481935191867514911),(1605,8966167083895043580058),(1607,65289927305004256930644102),(1608,1139544311555645621),(1609,1441187618913443865),(1610,10588994098295986184221),(1612,16242098231),(1613,16711983320),(1614,1360215745761861679),(1616,102266662445195),(1617,138555110088899),(1618,972895731106341011),(1619,123708548309145),(1620,1139543211708489904),(1621,190771374809119),(1622,15053106169082507141186),(1623,36272091640011414164750388),(1624,8560329705971848167591),(1625,57491423260008244302139953962296098834),(1626,139103321694361),(1627,1085496717511073962),(1629,136905372786797),(1630,15436791894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577747,get4 s2577747 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577747 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11340d4c17f0461 0xdd41c4813903d6 0x225c2ac8557064e 0x26d42e085c31026) (w 0x4e61fb8253052e 0x21720f2c07b0ffd 0xbe453641e780f6 0x83645288c30156)) (q (w 0x2062109c937093d 0x1724488422584a6 0x17e2118c643045f 0x24dc622422f845e) (w 0x95624482d2846f 0x2d7a131c2ff0939 0x2f243a0428f87ee 0x149429587e8864f))) (q (q (w 0x1fb41fb87b086ab 0x42441981b48713 0x10c41c889e0874f 0xe3c52943b19386) (w 0x155a1d8c3b1071a 0x13c42a4443f87ee 0x12261308680889b 0xa224ec5031489)) (q (w 0x30ea267c4f509ee 0x2df2274c1a70342 0x11ec38c455f8b26 0xd243c1456b8e2a) (w 0xe1629983848adb 0x15c621883f71831 0x151c1c082f907a1 0xd1c3ee45998a92)))) (q (q (q (w 0x19422dac7850b3b 0x19522dbc9151582 0x192210cc9150432 0x2161c58083010a) (w 0x319a2dec18717a5 0x15222f6c14f001e 0x1a5a305c5190446 0x13044df461b8a16)) (q (w 0x129c15c8b2a8c6f 0x9ac134855c8c83 0x1a0e3e589188cbb 0x1f92365c48709b5) (w 0x312435d46cd868e 0x1a3c05b87ac8ddb 0x1e3e479854c8e53 0x1e461fc8ac316f9))) (q (q (w 0xec23c9c3490f7d 0x2f434043b1818e 0x5dc0ea47958ef6 0x19e429386928f2f) (w 0x20c623d854c8f3f 0x20ce15e82b708d5 0x38e002800701c5 0x3ea447ca730b5d)) (q (w 0x9843f648a783ee 0x31c38048c18d26 0x242e48d87de9203 0x235a182c02f0609) (w 0x16a2486c2070412 0x138a2d4c5c1041e 0x14843c4491588fe 0x246e1a387e29233))))) (q (q (q (q (w 0x1fcc43985c101d9 0x260c08340ed8b16 0x25c648187b8929f 0x2e24ccc3470e69) (w 0x14b44ec40b986aa 0x84c2d543558a62 0x84e0a881af087a 0x88c4d0c50f0a91)) (q (w 0x1e1425a8786937f 0x27661a3878c9387 0x32f23d0c8910f41 0x4c2f74891870a) (w 0x1c9a2f7c00f0012 0x120c2a349999332 0x148c35849e18452 0x12f42fb49ff8d72))) (q (q (w 0x2400985d2940b 0xfdc3d54a2f801e 0x6844c84a318fc2 0x13ec03787fa9323) (w 0x2f0c1694a4589f2 0x298e26385f694a7 0x190616984c10c81 0x151a538c26b01f5)) (q (w 0x31bc2c74a738a1e 0x27f60bf89fc94eb 0x281a560cbc50e9d 0xf7a30ac17f0c2a) (w 0x17b2180c0c50602 0x5de0bb8ad38336 0x24007801318fd 0x14a438a4b3996c2)))) (q (q (q (w 0x1c6a5afc52d1687 0x287226ecb5f09ba 0x157c2fc4a1d854a 0x1df41528920978b) (w 0x3ec00981ee9243 0x1ccc41d86b297a7 0x306641d86a49803 0x29aa61fc1d114d5)) (q (w 0x1c32624c27504e2 0x3122629c7b10a4e 0x9c44b24c678906 0x3ec0f74c6f84ea) (w 0x1ae405a88ec98eb 0x31fe39c87ed0d26 0x323639a817f0fb9 0x1fb264bc83b0d75))) (q (q (w 0x28aa64fc71f0a4e 0xd5434d4a2b978a 0x1e341a587e6978b 0x32f629387389973) (w 0x14943c54cbf8e02 0x330e60087aa9983 0x1c02662c5990acd 0x1f92663c70d1076)) (q (w 0x332e38c8cc98a4e 0x333632885310ccd 0x31d60098a6b18e9 0x4c00780090d9d) (w 0x28be3e48a2e8d9f 0x1a3a367c7a70d9d 0x1a52667c7e70802 0xd1c3644cd196fa)))))) (q (q (q (q (q (w 0x33043bc4a2f945e 0x1e344e185588ef3 0x334e07d88b09983 0x22945b2848b07a1) (w 0x12ec44c448b9186 0x335e5b2833a99ab 0x231a66cc9d1073d 0x148c39c4cdb835a)) (q (w 0xb341e94cdd8e62 0x33862dd868099bf 0x1dea63fcc7f0fbd 0x336260cc7271832) (w 0x1f8266cc2e7175a 0x2072671c73b02fe 0x207c2d98ab900e2 0x11641738bad13a2))) (q (q (w 0x116466c40718922 0x3366229846a903f 0x1e2a672c5210fc9 0xb9c1cf49199232) (w 0x33a60c784b099cf 0x3c0a7800915d9 0x9d613a8b3495db 0x277248ac1d31229)) (q (w 0xb9c40e84e10656 0x33ae1a38782966b 0x1a12676c3470f09 0x12c2677c9bb0ffe) (w 0x1a242f74cf18266 0x1f54297879a8bdf 0x1ea429187b08d13 0x36446a850899e7)))) (q (q (q (w 0x114c6454cf586ca 0x111e16184469917 0x2862501c2c31405 0x112c23c4a19882a) (w 0x4be09785048897 0x13e223cc90f166d 0x144450c423f847e 0x4be227812e8a0b)) (q (w 0x2772081c8390205 0x67c2f6444f859a 0x286642387de9073 0x1ee259bc3490f0d) (w 0x30843354cf7896a 0x33e615d84f89843 0x1eca67dc0bd0d29 0x1ea267ec6bb19a2))) (q (q (w 0x31ca67fc68b017a 0x2982680c6430b26 0x48c21d4d0385aa 0x341e4368a689a0b) (w 0x1be24c2c9850959 0x204c4368233147a 0x25444af89ee9a13 0x5cc0384d0b86ca)) (q (w 0x1c65918ba5103e 0x1b6240fc36507d1 0x2a5c16946d984b6 0x1cac5be867a952f) (w 0x3436428833a9647 0x13ea687c1d913f9 0x1594535845501f6 0x107421c4d1184ea))))) (q (q (q (q (w 0x345605e86d49a27 0x345e35889bb0d15 0x2572591cb230d39 0x18f421f495d8266) (w 0x148c3ed4d1987ee 0x6d423083369a37 0x347629187d488c3 0x15ba68fc35d09f9)) (q (w 0x28944d94d218096 0x28961f888a89367 0xb4a3fcc0410ff1 0x94c29c46d78dae) (w 0x26d43a04d2387ee 0x4d4493863e9a4b 0x349e09b81330282 0xb1c167832b091d))) (q (q (w 0x3352694c9dd0672 0x33c266ac927033a 0x1b42804cf19102 0x1b543524d2b80d6) (w 0x21442114d2d8d66 0xde61bc82d29a5f 0x22643982530111 0x259a698c5f30da9)) (q (w 0xdbc4b04d338612 0x28825cfc007173e 0x347a510c2c70982 0x208c19c4d1f8a22) (w 0x27d269ac2db1047 0xc441f44d378a1a 0xaec15b839a9a73 0x1e3e25f878e9a77)))) (q (q (q (w 0xc4618880df07d9 0x34ca4e8ccd913a1 0x12454a4cd98572 0x2e1c09b8ba4952b) (w 0xcb2469c2e711a6 0xc6c1f44d339a72 0xc244af4d39865a 0xc2c4af4d3d8572)) (q (w 0x5fc24f4d3f8572 0x21604280ba9a83 0x2cbc40e831911a5 0x1f343bb82d28177) (w 0x34ea6a1c3bb0772 0xb7417d4d458776 0x2074194899285f7 0x35261948a5a9a8f))) (q (q (w 0x6426a5c2db0e7d 0x22946164d4d8ff2 0x1c626a7c1210152 0x25c5ab4d519496) (w 0x257609f895c96af 0x25726a9c10d1765 0x98449f495d826e 0x1fbc69d8ba69aab)) (q (w 0x5e44be84fa974f 0x8ac46e4d578a92 0x1c0246ec14d028e 0x356638b867911da) (w 0x2d726adc47b15b5 0x355439d4d5d98f2 0x357e33d87330e6a 0x11ec236816f1719))))))) (q (q (q (q (q (q (w 0xd745084b8d98ee 0x174a514c3bb1452 0x27d2069c0d301ae 0x326c1bd83870b66) (w 0x545c740d78776 0x8ca63bc2bd0576 0x11045c74d61815e 0x149c38b4d6393de)) (q (w 0x86610c87029acb 0x1f843c686d50f65 0x33ee67d87b29acf 0x1c0a48bc9170469) (w 0x35a634f874b190a 0x35ae010801d073d 0x1d54378c4b50de1 0x19f43a2874d0e82))) (q (q (w 0x1b543464d6d8e9e 0x8d412d86810d0a 0x33bc2c58873116e 0x1bc435a4d6f98e2) (w 0x1aa435286b30ce6 0x170446582968de3 0x31c1ed4d718fe6 0x20410a88d09ae7)) (q (w 0x1e2c29187829aeb 0x1ffc4cf8d729aef 0xd4c4ff8cf31af3 0x121423e839b00f6) (w 0x13445a982f71766 0x35e2679c3f118f2 0x1d2a6bdc07b06a6 0x35fe3818d7d8a62)))) (q (q (q (w 0xf646c0cc6d0bf1 0x17cc5034d8385fe 0x14c43d44d85818e 0x32243bd4d878e1a) (w 0x1f4a6c4c6a50f0a 0x33023e9c7170a62 0x362e3a082530462 0x94c503875f127d)) (q (w 0x1e8c3dc89030d56 0x1b526c6c7470f76 0x41c34f4d8f90da 0x41a6c8c6d11222) (w 0x1aa43a28c711ae2 0x35b43a48b529b27 0x2f412d86e49adb 0x1aaa6cbc2ff1b2b))) (q (q (w 0x34943bd4d859b0a 0x33026ccc3a30f1a 0x18f63a082530c7a 0x1d325e4c9b51791) (w 0x362c3c64d9b936a 0x35966b287de9b17 0x42e3d6810b0d69 0x2bca6cec3470e59)) (q (w 0xd4c37c85f90b92 0x1a044438a3f13de 0x1dec3c083f1185a 0xcbc428842a95e7) (w 0x1e0a6cfca010882 0x2bcc3848d9f0a62 0x2bce6328a0d0e82 0xbfc0bf8d950f3d))))) (q (q (q (q (w 0xfc414580391aca 0x8bc37c4d9598a6 0x365a117c1a30d1a 0x1d3433e8da182fe) (w 0x68c3a2422f845e 0x27bc1a9822f0f56 0xfc46ca8c9b147e 0x30b4145803915e6)) (q (w 0xbfc46586e48347 0x1ecc3aa8cfb19c6 0x2bcc1f881a30fc2 0x3194116828b0072) (w 0x121c57c41a3941a 0x123c25684e1045f 0xb3c4f9832915be 0x367c4f7837b0856))) (q (q (w 0x3194142828b185a 0x140c68441a38346 0x96c4258b030b82 0xe7403d8d6e95e7) (w 0x16e450a86f906a6 0xa0c01c88ed02fe 0x1e543c280cf0e82 0x1e343bd86a50d02)) (q (w 0x17e40c288a0819f 0x2bca0c2c6d10daa 0x1a343ef8717042e 0x14520c2c6d1030a) (w 0x326c2688d71020e 0x1b441f880cf030a 0x164c6c841858346 0x1d3436a85f90b92)))) (q (q (q (w 0x68c06786d1030a 0x21d4639418587e2 0x364a3a6cc7111da 0x1b520c2c1a3030a) (w 0x28566b286d11b02 0x330c41d88ed0ce5 0xf6c2fc85930afa 0x326c51f89ef06a6)) (q (w 0x33c11686d1142a 0xa0c01c83f1185a 0x1a12476c1a3030a 0x23b435487ab0e9a) (w 0x68c0c282830072 0x17e42c98c96830b 0x33ec1f887e10daa 0xfc406781850f66))) (q (q (w 0x6e414640cf8346 0xca425684e10546 0xdec21d842b13e6 0x30b40678d9f13de) (w 0x1fda067c1a3045a 0x28ca0c2cc930102 0x8aa3a6c0c70b6e 0x15142a681cd0a1e)) (q (w 0x2d4c3a6848501fa 0x1bda3a6c12118f2 0x1d345e246f788a2 0x2d4c21d8a7f1afe) (w 0x1bdc5a98a7f1b0e 0x220c24b474d8836 0x8b43a6828c8fef 0x19c50787ec8e9b)))))) (q (q (q (q (q (w 0x1c7c61886df0a4e 0x138c25f828d039a 0x256c1cd83a91502 0x162c45b8d7306a6) (w 0x1ecc35d80c7020e 0x29fc11683f10e9a 0x1bdc5a9843b0242 0x33c20d81a319e6)) (q (w 0x33e067843b0246 0x108a09ccd230271 0x4e20d1c2c70592 0x33c3be84d509ce) (w 0xe43bd87570efe 0x155a09cc7410516 0x303a118c5030462 0xf620b4c25302d2))) (q (q (w 0x5fc0d4849f1382 0x23a4436881305fe 0x4e406781688dbf 0x275a0b4c28b0072) (w 0x5a45f4474d8a1e 0x1e5a09cc139019e 0x12b427084db0336 0xdec0758423065e)) (q (w 0x358a0b4cc790346 0x8b4145816916ae 0xa1409c80cf0346 0x5a629887da8273) (w 0x4e43bfc0cf17ed 0x22bc04486448273 0x22845f58c53018e 0x2244b88a068c8b)))) (q (q (q (w 0x17042e1851510da 0x28fc6c38beb1222 0xfc463c84d10c8a 0x2242e189108a2b) (w 0x11041978d2e8c8b 0x204c3fb47979402 0x24443fbc5c10b86 0xfc44f880c71107)) (q (w 0x23b6067813904a6 0x23b647680cf17d5 0x23b647680cf1851 0x7441d5882b1341) (w 0x214421186c51057 0x1abc4508a3f0892 0x25c64768139019e 0x1df43dc8cab0da9))) (q (q (w 0xd2444349c1818e 0xe24e0c3f11382 0xcbc24749f18506 0x1df469887b8940f) (w 0xe2507c0c707e2 0x1b14519c1cf1b12 0x320a507ca0f0692 0x283c2114af38a62)) (q (w 0x326c51f844910a2 0x4e406789711382 0x1e5c422413991da 0xca40ab86c491db) (w 0x1edc298870e92e3 0x33c09c8797141f 0x1e0c298870897d3 0x2fa464bc349181f))))) (q (q (q (q (w 0x4e606781390f2e 0x74415489a114d5 0xcbc36284a703a6 0x33c09c8c288553) (w 0x94c66040cf8efe 0xd2c66541398e82 0x268646a8a968eff 0x33c3bfc77f110d)) (q (w 0x2fa65168106952f 0x22bc614c3471995 0x33062ce87b89957 0x24aa661c93104c5) (w 0x367c4224ce39956 0xd4c0f2839c99e7 0x348e129805683cb 0x34be0a684510c7d))) (q (q (w 0x10ea6b1c36903c5 0x2ad42a24d6f824a 0x2ad620b841b1936 0x212a6b8cc9b00c5) (w 0x33843c24d818422 0x32346cb4ce18f0e 0x362611687dd0d1e 0x18ea441c2531105)) (q (w 0x1a34347893f0dbe 0x94c44180bd0f2a 0xfc46168d9f1ada 0xb842788ae49107) (w 0x2ad45a989a10902 0xe444184170836 0x2a5c64d80cf0516 0x4e42c386809107)))) (q (q (q (w 0x152209cc2530da2 0x82438b45879b02 0x21b46778b030daa 0x155c321863b0b26) (w 0x1fdc09c85870a06 0x1bc43688d6d04a6 0x33c1f88c2d1b3e 0x11aa09cc883152e)) (q (w 0x268424082e109e2 0x105c20d8ab516a6 0x4e654b8c9b0272 0x1eec3b78caf1791) (w 0x155c49f81eb096e 0x15f431d82330ab2 0x139c36a85f910da 0x21b465941eb9982))) (q (q (w 0x2f241ba89110b82 0x15642ab84b705fe 0xdcc1a182b2896f 0x12dc31d886d07b2) (w 0x1f1c25bc2ff1792 0x2e3a441c38b0f76 0xd4c47489ad087a 0x220c49f8a4d0c76)) (q (w 0x2d5c11684e705fe 0x2b040f580c91982 0x32629b8d231256 0x12dc2be805d0465) (w 0x2242fc858b0ffe 0x1f1c35a810b018e 0xe2c1a3874f09ce 0x3246c68d8b0b3a)))))))) (q (q (q (q (q (q (q (w 0xfc409c87971a46 0x19f202eca97019e 0x172443686f91222 0x140c2ab86430c76) (w 0x30b4508897f06a6 0x326c02e80cf07e2 0x2a5c64d8063152e 0x2261298d7e80c7)) (q (w 0x1fea031c05d00c6 0xa7c28080c980ce 0x7946b9410b873a 0x190c31d859310da) (w 0x161c09cc5030aae 0x1d0435280c70fee 0x7960318a9707e2 0x1b4450883ff12fd))) (q (q (w 0x7ae64d83f1185a 0x161c3fb80c718b9 0xea2118c3f10462 0x15121ffcbb31af6) (w 0x8c434f83ff0272 0xfc40f281eb16a6 0x2a5c64d805d019e 0x1ec6bc406380c6)) (q (w 0x17404480628273 0x1724488816680c7 0xfc428185570c86 0xb3c54b80cf12fe) (w 0x68c4f7837b0846 0x174044805d00c6 0x18e64d897e80bb 0x22649f875f0da9)))) (q (q (q (w 0x10ea0f2c28500b9 0x155a118c5490542 0xfc411885031a02 0x330c2fa42318de2) (w 0x362434686d5096a 0x1b441188ce104b6 0x79406783f11b3e 0x17454b82830072)) (q (w 0x13e2118c05d1a0a 0x13ea150c54508ce 0x17e421e857d1a1e 0x31c17f86d50c2a) (w 0x12de61786b487ff 0x8c60678231182d 0x13e427d82211ac5 0x48c06145878a92))) (q (q (w 0x191c04086788b3b 0xd4c3398d790c2b 0x10ec4f7825b024a 0x7941f88c2d03d6) (w 0x33c54b805d0462 0x1c6202ec05d1a0a 0x305a0f2c7d50a62 0xe6a02ec0cf00ba)) (q (w 0x33c61541eb8542 0x1760678cb900ba 0x1e7c42580bd0fed 0xfc445685b704a6) (w 0x314c02e83bb077a 0x11aa067c05d0776 0x114422988d5072a 0x33e02e80cf144e))))) (q (q (q (q (w 0x33c02e83bb1089 0xe41428a14819f 0x367c4438c530506 0x33c02e83bb07e2) (w 0x23546b18d2e819f 0x33c4224231829a 0x8b41dd8231144e 0x36643be40cf80ba)) (q (w 0x1c72118c0cf00ba 0x934425843f0a76 0x1b7c0bf85c10c76 0x22bc4568d6504a6) (w 0xfc428a828b0072 0x11ae06782310f2e 0x32aa28ac28b0071 0x8c6067823108d6))) (q (q (w 0x11ae3a283a31449 0x8c43a287a304a6 0x1df2118c0cf00ba 0x33dc3dd453b8c7a) (w 0x191e60287a28c7b 0x14ec3238bc91725 0xfc43cb8231147e 0xe0421182cf0746)) (q (w 0x12b2118c0cf00ba 0xfc4580453b8322 0x8c45078d7f0746 0x3612118c05d019e) (w 0x1ee417f83f1050a 0x2282323c7a30efa 0x33c11882851382 0x20438446df98a6)))) (q (q (q (w 0x10c43028593020a 0xfc432d86a5018e 0xd1c0f246f18746 0xa141a486f08ebf) (w 0x331a378c3c30c8e 0x301451f87a90a62 0x1aa421886050b26 0x1b7c378877b050a)) (q (w 0xe8c11683f10c8e 0xe040678423059e 0x31a2323c23100ba 0xa0c256803902f6) (w 0xca43d182850d56 0x33c211832f0c8e 0x1b7e118805d0702 0xe40bd8c6906a9))) (q (q (w 0x40c14184ad0066 0x303c3af8329065e 0x1e5c36f82851b0e 0x1741c080cf0846) (w 0x26b2067c2310c8e 0x367c68d423185fe 0x17044368d670c8f 0xfc4465821f052a)) (q (w 0xa1467e429599f6 0x33ec6b385f90b26 0x19c414a87550c8e 0xeec1de8a270fda) (w 0x33c3e8805d07e2 0x245a02ec0cf17ee 0x1e14128821f02fe 0x1e2c3ca86810cb6)))))) (q (q (q (q (q (w 0x3592067c5150e82 0xd4c01c8c531b06 0x33c42289a10516 0x105420c83f1194e) (w 0x8b420e887d0e7e 0x35e435240cf80ba 0x31f4450421f8ef6 0x1ec10f8c531aca)) (q (w 0x26841708353073e 0x10641f880cf108a 0x107443e873f082a 0xb2a067c05d045a) (w 0x34546b2421f85c6 0xa564368c530f3e 0x2b32323c5b70531 0x1b7e228814708a6))) (q (q (w 0x5fc05e82510dc9 0x1b963dc86871206 0x22ba378c25111fd 0x1e56443875f8692) (w 0x19c28040cf819e 0x2f423e8c39d171e 0x1fde6bb87f10a46 0x29b453d88cf1275)) (q (w 0x1b542fa893118f2 0x31c1f88d6505fe 0x220e68e87e48dab 0xa2c467cba105a5) (w 0x2b2422a832f1516 0x2152481ca010882 0xe7a48bcabf1aa6 0x268417083530272)))) (q (q (q (w 0x240c4224139804e 0xb4a481c0cf00ba 0x11541978a8b0272 0x1741f88a010882) (w 0x33c48188450273 0xcbc5458424927f 0x26224bfca010882 0x1e9c39f877b122e)) (q (w 0x79c5d9491780ba 0x245c354898910aa 0x1cfc20e868504a2 0x1e9c3bd87450f46) (w 0x79e067805d127e 0x21123d3c2c71695 0x12ec603491792fe 0x211402e8a010272))) (q (q (w 0x33e0f380cf1206 0x27bc503837b0849 0x342447f41398e7e 0x1d1c34380bd04a2) (w 0x355a0f3c50b0f46 0x2ecc224864f1a9e 0x151464d873f0902 0x11ec49249038a16)) (q (w 0x1514452821103ce 0x33c48183f10a16 0xda43fd41e780ba 0x11244f7893f89f6) (w 0x1e9c28588a503ce 0x8b402e80cf1206 0x112449f83a883cf 0x8b40f38a6d0902))))) (q (q (q (q (w 0x142c2a28c9b114a 0x291a0f3c05d019e 0x19cc34f85f904a2 0x24fe3688d7907b6) (w 0x1d1434282910d51 0x193c03d810d127e 0x326c1f8873f1766 0x2294108850b0a8a)) (q (w 0x7e4473827c8523 0xa443d3858501d6 0x229464d850b045a 0x305a148c37b06a6) (w 0xa4420e8a6d090a 0x326c0f389fb0752 0x174067850b0a8a 0x221c1ff88a0819f))) (q (q (w 0xe41f88c531aca 0x79e06782850506 0x114446a8d6309f5 0x26e2148c73f029a) (w 0x268422443ff82fe 0x262653d8844927f 0x15724dcc285019d 0x17bc36780170f22)) (q (w 0x1b1451981d10756 0xb4c39f848f1356 0x144c2ad851108ae 0x26e4067805d03ce) (w 0xffc23086b08757 0x3064083817f05fe 0x16c42c988691802 0x1b441ed85f90bea)))) (q (q (q (w 0x2041d343ff845a 0x1c3432f817f02b2 0xffc3d587a90d52 0x49422487d106a6) (w 0xeac3d3843b156e 0xa0c01c83f11372 0x338a1d5c22d019e 0x79c22b805d0e7e)) (q (w 0x24fc3e843ab8756 0xa0c423803887ff 0xf6c2fc85b11aca 0xffc1a98c530da2) (w 0x26e41d582c7045a 0x79c28880cf07e2 0x262467143ab80ba 0x144411683ff09e2))) (q (q (w 0xeac5368421083a 0x79e0f3845700ba 0x4e455f82a31415 0x12ec50084190dee) (w 0x1e9c37f81388757 0x4e625d8a010756 0x1064148845705a5 0x8c5ce4291882a)) (q (w 0xeae1708aa1073e 0x157642284618882 0x79c11682830522 0x79c48b805d019e) (w 0x115c68845ef80ba 0xb4a0a6c14d028e 0x107c13b814d0aba 0x33c14185ef0842))))))) (q (q (q (q (q (q (w 0x22820f3c1e700ba 0x1e7c44385ef8f22 0x221a37fc8af1aca 0x1b44119493f9852) (w 0x21b46398d2c9313 0x26e630285fd0b26 0x119c169837b0735 0x307c224832f0902)) (q (w 0x8845358c4904ea 0x326c2a281790b0e 0x33c0f3850b114a 0x1cfa067c05d045a) (w 0x26e421841e78772 0x280462986d1115e 0xe8c1f8828b0dae 0xcbc3d3822d10fa))) (q (q (w 0x1d1a2c3c381084a 0xa542fe46e58dca 0x1b9414ac8870862 0x161c01c83a307e2) (w 0x174067887d03ce 0x25fc5034587845a 0x94423546e58f4e 0x161c3a287a30d0a)) (q (w 0x21f40f384250dca 0x1740678381045a 0x221c36a88a0884b 0x11c2235c28b108a) (w 0xbe417a8a7b0426 0x5fc17f86df14da 0xe44228d65110e 0x33c02e846b0427)))) (q (q (q (w 0x1bdc4c642f9884a 0x161e4748c4488d7 0x108423582f918a5 0xbe6067805d084a) (w 0x22bc212c87d03cd 0x11ae116805d019e 0x11aa36ac8350e9d 0x33c1d183f1052a)) (q (w 0xa544bf87f6852b 0x8b402e842505f2 0xbe45c94295819e 0xa5602e8295083a) (w 0xa5614a82f91249 0x33c45783b90521 0x1bfa148c22d00ba 0xa4414a842f050a))) (q (q (w 0x33c141821285f3 0x24fc14a805d05f2 0x245c02e42138522 0xa461098291085e) (w 0x5345368c4b1089 0x174109829104ee 0x5366298295019e 0x1b444c48a3d07b5)) (q (w 0x17f443686050afa 0xa4605e8d088427 0x301214ac8a90e89 0x342448342f9854a) (w 0xeec3438747017a 0x752212c24b0a16 0x22a433e446b8372 0x109421885fd0522))))) (q (q (q (q (w 0x1096125850b0746 0x2482372c5310cf1 0xeec21282a5124a 0x92c1d18294884b) (w 0xe042c284250f46 0xeec1f8805d0a16 0x1e8c17c80cf029a 0xfc42c284250ef6)) (q (w 0x17428583bb0702 0x1d2214ac0cf029a 0x227412582771152 0xefc14a8a6d0f6a) (w 0x33c1d1814d0776 0x108a02ec3f100ba 0xb0c1628ca31a8a 0x8b463b805c819f))) (q (q (w 0x17046c78d6480bb 0x1e7c4508297016e 0xa24456814d910e 0xa5602e8cbf07e2) (w 0x1a4c3ef89b70d71 0x1704293886d0f16 0xfc42db829915fe 0x32fc14a8289115a)) (q (w 0xa56213842b00ba 0x53457f85271181 0x46c0a6c3f1115a 0x109c215843b052a) (w 0xe6c53789ee852b 0xa54166837b10a2 0xa240a64295985a 0xe042158cbf029b)))) (q (q (q (w 0xa56213805d052a 0x23a419d843d0461 0x357c526863b06a6 0x19ec390873504c2) (w 0xbe639387330e76 0x1f8435d8ac319a1 0x1e32212c78d0d2a 0x98464f44898912)) (q (w 0xbe40a6842a8dff 0xfc4213829500ba 0x35940448cca829b 0x1e7a044c887193e) (w 0x2264508089016e 0x1cd411888f71aa9 0x1ccc39d867b0e42 0x1bfc3cf42f98e4e))) (q (q (w 0xbe414488ad0112 0xa540a68851087a 0x278a044c05d07e2 0x33cc044414d86f6) (w 0x17465f408998a6 0xbe61a58886852b 0x22414ac2810529 0x1c7405b8b0e8113)) (q (w 0x1bfe33786930d72 0x140c2a482111351 0x21b42e4863b0aae 0xbfc13083d90bf2) (w 0x1ccc39d867b0e42 0x1c7a3fbc72b0e4e 0x340c19b416982d2 0x17d42c988690212)))))) (q (q (q (q (q (w 0xbfc41ac3d90bf2 0xa245ee8c0f0fa6 0x361c50883530776 0x28fc50883530fee) (w 0xfc402e83bb1936 0x1fde61684270112 0x19ec34e8c951645 0x1a9243ec72b0e76)) (q (w 0x1aca460c68114d2 0x230417f868d14d2 0x2df4352468d87b2 0x9940d548c18d02) (w 0x121c0da8be702f6 0x1ac434d84e502b2 0x185408441ab9056 0x16c42c981ab16fa))) (q (q (w 0x2de4212868d0bf2 0x321c32f41ab8892 0x6ac3d4870d0d52 0x2834092862d10fa) (w 0x28441a987f70506 0x10ec51f832f0662 0x1741f88a290856 0x109c1dd8c9b185a)) (q (w 0xbfc61241ab8112 0xa5c2e0886d07b2 0xa245e3426584c2 0x12242c488c08663) (w 0x170a244c7411386 0xd4c14b81eb093a 0x309c4a4826504c2 0x1c62132c4250912)))) (q (q (q (w 0x992244c66b042a 0x6ac02e83f10662 0x99621380890776 0x1eb4130886b1aa9) (w 0x1ecc34287450f56 0x9960d583f104ca 0x154c0f284b50fa5 0x1a34436863b02d2)) (q (w 0x140c198849d884a 0x28441a983bb00c6 0x1741f882651856 0x6ac2138089185a) (w 0x135c0f8844a84cb 0x23840a983fd0aa6 0x235c0be88b7112e 0x2044a7858b0b1e))) (q (q (w 0x1a9438488c1016e 0x1e144e187870cb6 0x1baa0a9c6c70d02 0xd2c3ee86b50e52) (w 0x14dc2128153184e 0xa0c3168c2b08b2 0x12746c34153824a 0x18c508850306a6)) (q (w 0x10ec1328a0d02a6 0xeec61683f10356 0x11aa0a9c4270112 0x12b4362848702ae) (w 0x28440758adf0552 0x10ec215832f1936 0x30b40a98d9f029a 0x55e21380890776))))) (q (q (q (q (w 0xcbc0ab882900c5 0x28440a680eb0856 0xeec64d81531b3e 0x22661684270112) (w 0x106c55d8c7905a5 0xa1c5f9414d882e 0x55e6528c3082a7 0x22402e814d02a5)) (q (w 0x54e04a8aaa829b 0xb4a0d5cc79147d 0x105c20d8abb0dbe 0x7c40d5879483e3) (w 0x178a0a6c14d0112 0x7c61ce839f06a6 0x2d4a132c14d1089 0x106c1dd8c9b16b6))) (q (q (w 0x303c1a48a0e8553 0x22413282a90663 0xef421d414d829a 0x154c23b812e84cb) (w 0x2384498863b0462 0xf6412f85f510da 0x4be25a82ff149a 0x105c20d8a271341)) (q (w 0x4bc1a98d9d0553 0x1cec39087350e72 0xfc439787270e66 0x24c4118442588b2) (w 0xbfc1ec8ccb0bea 0x1f2409787cc8463 0x3592097c7c50e92 0xfc44438c9f0462)))) (q (q (q (w 0x11441548353087a 0x289c1d58b528463 0x327c0978231050e 0xd4c22c83f1110e) (w 0x1e5420b82310676 0x174044814d084a 0x13c453e8b52825f 0xeec55a89a11936)) (q (w 0x1cd2118c4170836 0x11ca154c7271b3a 0x1af21d5c2ed02c6 0x1c2432d841790ce) (w 0x1f02212c77d0e82 0x5c423844278c7a 0x3054118892a88d7 0x2f2c33044778462))) (q (q (w 0x1d1c38782010d56 0x127644781b08403 0x5340448477025d 0x10ea097c14d1856) (w 0xa5409744e5944e 0x4be0a6808908ee 0x1fec2a44295908a 0x18ec2a9850309f6)) (q (w 0xd4c1b483d910da 0xfc41dd8b530216 0x1cd417f84b50552 0x1cbc39387330e76) (w 0x20d45ee410b8892 0x55c09080c28553 0xbfc15483530a02 0x303c22482890fa6))))))))) (q (q (q (q (q (q (q (q (w 0x17408583bb1936 0x2240a6812f052a 0x361c0a68c1707e2 0x2adc422410b825e) (w 0x4be3978a2716a6 0x224097879719b9 0x1745e3805d0216 0x5362988730825f)) (q (w 0xe044f742958e02 0xca40c542a986f6 0xa1c097418b865e 0x289c2ae8b52825f) (w 0x106c097810b0dee 0x170414c412f8112 0x4bc476810a88ef 0x157602e8294825f))) (q (q (w 0x3f22c4c0890462 0x178e2428bc10f1e 0xa7a2fac3bb1ae1 0x170414c8211089a) (w 0x6c418e880f14b6 0x9240bd818f1afe 0xeec20d80f101de 0x178c01c82310186)) (q (w 0xa1c1dd8c9b16a6 0x3be044810b0b12 0x256c0ab8d4f0185 0x2d4c2fa80ef099e) (w 0x42c09783bb1936 0x326c044859d0112 0x1572044c12f0776 0x3be044810b0f2e)))) (q (q (q (w 0x1b1426d822f0959 0x108c0c58329065e 0x27bc278806281e3 0xf0c24e8200831f) (w 0x12b40bd818f0746 0xe41f88289094e 0xca4197812f01e2 0xaa421180ef0316)) (q (w 0x42c04481a30f2e 0x22414080ee8113 0x2c640bc8c628113 0x32f2077c37b070e) (w 0x1cbc0f387011206 0x10ec08e8b2281e3 0xf642fc859301e2 0xffc399835305fe))) (q (q (w 0x105420c872b07e2 0x3c639781e7083a 0x193c6a7810d024d 0x32fc28585451766) (w 0x107439781e70e7e 0x2f7a085c05d0112 0x22402e87270272 0x266c13a8c60825f)) (q (w 0x4bc28584af114a 0x1cfc0f380f10216 0x1c9c3978089083a 0x1743938bff00ba) (w 0x3c6625846080bb 0x191a085c5270f99 0x2434468412f994e 0x17e42e4812f0d72))))) (q (q (q (q (w 0x1f7c3a982ff07b2 0xd4c03d85270f62 0x79c17089a1073e 0x10641f8810b0e7e) (w 0xa1c01c8887082a 0x1a6a085c08900ba 0x164c09781398212 0x1ec1ec85f90b92)) (q (w 0xb844d0839f06a6 0x1c0c17f873f03ce 0x42c38687130e2e 0x22420a841907e2) (w 0x1e7a085c845110e 0xa244578d650bde 0x3044443810b00ba 0xb4a085c10b110e))) (q (q (w 0x106422a828701e2 0x11044bf8a011516 0x2114078c05d0112 0x10743ca410b8216) (w 0x17414080890216 0x4be22186b28217 0x3ba0c5c3bb1205 0x30dc46140ef8702)) (q (w 0x112445880fb090e 0x3054212418f8bee 0x68e28581790746 0x9ac1348a2f0cb9) (w 0x9a4135818f0346 0x237407785850ac2 0x62c285805d07e2 0x1612077c0890216)))) (q (q (q (w 0x112415488b114e2 0x224085850b00ba 0x29ac669418f8f4e 0xdec2c2826b0347) (w 0x5e4111818f03d6 0x3bc1e18c9b114a 0x42c285805d0316 0x38c12440ef8112)) (q (w 0x43460f809b0946 0x133c3278d4f054e 0x15141d48bb306d2 0x142c02e83bb0e7e) (w 0x3bc257845101e2 0x22d2071c0890216 0x1c3c3a387b702b2 0x63e144805c8317))) (q (q (w 0x1d1433e855f0d3d 0x62c21888a90c0a 0x29ac0bc83a3031e 0x1614125826904d6) (w 0xe407187a70552 0x142c02e83f1050e 0x42c07784af01e2 0x38e02e82810112)) (q (w 0x305a066c0cd01e9 0x2b5c2a28485083a 0x2274536850b0842 0x17408580e304da) (w 0x149c360405d8112 0x1ddc0058011002a 0xaec06784f90a16 0xbc202ec05d057a)))))) (q (q (q (q (q (w 0x22602e89ef0552 0x33e293852d0fd1 0x33c38d85210e39 0x2d4c5138ab881c7) (w 0x2b744ba808881df 0x1e741dd89f703ae 0x33e2044c7730f96 0x131c16980f1857a)) (q (w 0x3d644286070a16 0x21604180850d35 0xeec1818c7919b1 0x62e15181d48217) (w 0x2f4a0c7cc6d0c31 0x31d20f5c6970a1e 0x15142a6850f02ea 0x3f45e08485034a))) (q (q (w 0x12fc50942019936 0x8c60dc8af8845f 0xdec2a4897d09f9 0x259c10042a78a1a) (w 0x101c34b84510e7e 0x142c07884150832 0x1514242873e8403 0x3c410083bb1936)) (q (w 0x96c39842018a16 0x21fc48742a98d16 0xc0e4ba843485e3 0x28e21ffc8710df1) (w 0x213a20ac1050ffe 0x201c5cf441b9022 0x1845c38ba48843 0x1f2c184831515ae)))) (q (q (q (w 0x1421082e70ee6 0x137464c82e7019e 0x2dcc5e58c428843 0xc2c10a8061173a) (w 0x1f2c1e18ad70cda 0x326417380cf0ee6 0x29da211c42109ba 0x234c18c82e7089e)) (q (w 0x137421087730846 0x108c46983171932 0x108464c84dd0ee6 0x1841418b9c8847) (w 0x234c56b830b084b 0x110e17387730f96 0x1d4422183190849 0xb9c06784210846))) (q (q (w 0x234a210c4dd1932 0x108440e44239ad6 0x2342210c4dd1932 0x2942212c2990b52) (w 0x11363f184438842 0x1132212c90d0849 0x32641e182271062 0x155a226c0cf09ba)) (q (w 0x2d4079444f84c2 0x3ce39b8691119a 0x118621081211819 0x1d4424ec28701e5) (w 0xd243de44cf889a 0x133c35b855d8236 0x1186210878908c2 0x133e210855d0f11))))) (q (q (q (q (w 0x133c2aec4251885 0x11343a884610df6 0x20c40fe851c88c3 0xf0c48d84cf93ae) (w 0x1e2406784dd1932 0xf0c1ce854f0842 0x246a28ec0cf1932 0x1e2426e80cf13a6)) (q (w 0x10c58a454f8842 0x10041fb86910f5e 0x10c066455f87e2 0x98412986910e6e) (w 0x2ce42af854f0496 0x1f2c1118229014e 0x11842268751019e 0x147404a808f0ba2))) (q (q (w 0x20c448d40439932 0x137464c83c30086 0x10e2108789019e 0xf0c021843b0f79) (w 0x10e23080cf1932 0x87c209849d02c9 0x2b8c22687511572 0x11c41e180430fd6)) (q (w 0xb7c62180cf0902 0x1f2c3b984dd05c2 0x1ada053c2c71932 0x1d4414380f30516) (w 0x1fac0538a6d089a 0x3363b987cb0086 0xb4c19785f71235 0x1e2426e89cb06f6)))) (q (q (q (w 0x118421d87bd0842 0x29c64c80cf0786 0x1bec2ae87730f96 0x29e2268751019a) (w 0xb4c26684e90ad1 0x275c28c85171672 0x137406787730f96 0x9ec13580f2819b)) (q (w 0x15a42b181ff1672 0x33448d40f38f96 0x137457180a7019b 0x10c3f5843b0f7a) (w 0x326406783c308c2 0x3ca0ffc4210f12 0x7fc53e80610986 0x2ce4053844d0ea2))) (q (q (w 0x10c3f58ae30c16 0x33c64c83c309ba 0xb8406640f38f96 0x3cc35b8093073e) (w 0x2b8c21d87bd014e 0x1e2426e80430fd6 0x33c64c83c30842 0x1024077404388c2)) (q (w 0x10c6ba866c814f 0x3be1d685d4819b 0x310a079c1fd0455 0x10845fc40cd819a) (w 0x7fc04487bc83ff 0xa942108533019e 0xd2c3f14089819e 0x1e2406687510112))))))) (q (q (q (q (q (q (w 0x2bc411540898842 0xe72066c1fd054a 0x3342678add12f6 0x1ef41dd89d71062) (w 0x110c3f1847b03fe 0x326426e80430112 0x2072021c7cb019e 0x2172044c4230076)) (q (w 0x1fd45be40cd84c2 0x10e021871a819f 0xaca0ffc0b50b05 0x2cca10fc373071a) (w 0x9ee2a68549090a 0x123216fc21111a1 0x260c08443ad9766 0x6c0b58b988843))) (q (q (w 0x6cc0d8805b005a 0x164c2d88109020e 0xb42ba444383da 0x6cc0d8805b0036) (w 0x1fcc4078109020e 0x118628b89d6889b 0x12762fb81a5135d 0x5b626b816d0895)) (q (w 0x172414c8443052d 0x112e17a89968887 0x133606e80691815 0xb3456f847f0dad) (w 0x95442a451d858e 0x153e4cf83de84ab 0x157623d8b6f13ad 0x1b7425881bb15f1)))) (q (q (q (w 0x17dc50141bb862a 0x20ca2afcbc105a6 0x16dc10c456188f6 0x15d669d875c8433) (w 0x160e4eb83a90a89 0x2e1417e80af1281 0x1822c4c88107d2 0x121c45e89df15ee)) (q (w 0x42445f83368b53 0x31c2a7883a8ba3 0x17be57d8d308bc7 0x14642d4849d0d91) (w 0x2b6436945f593ae 0x4c0078009098e 0x17d424e85f714d6 0x20cc2d484570a32))) (q (q (w 0x11864eb846108f6 0x146434185291905 0x15342a284c91006 0x1a0a2fac8bd09b6) (w 0x3ec64188b10a52 0x31e4264861594d6 0x1852316c5f5090e 0x18562fa848718f2)) (q (w 0x18544c88c1f09b9 0x327414a46158c5a 0x18f61ab83da8c5b 0xa9c536873f0b09) (w 0x7e412b84dd0156 0x185428c860b0a92 0x31e42fa8485090e 0x1caa153c8f508c2))))) (q (q (q (q (w 0x15a220accef082a 0x13244938971033a 0x11841538c0e8beb 0x15e62bc84d688c3) (w 0xe21c8c3910209 0x2d4c21c460b850e 0xfdc218461590be 0x1e6429987168cbb)) (q (w 0x183e0fc860e8cdb 0xe233ec4670a89 0xa1c3538743084a 0x1c2c01882890502) (w 0x1a0e1d18a648d03 0x1532110c22114e5 0x2342079c54501e6 0xf1c4524685810a))) (q (q (w 0x52428c8c228d1b 0x1a461c083d08a33 0x173230ac1210c29 0x6fc19f45cd958e) (w 0x13d412283ea837f 0xf8c036836c89eb 0xbfc1ef43e386f6 0x1a9e194833887bf)) (q (w 0x39235bc2190d09 0x1b1e19e833f05ea 0xfa61f48c3d07d5 0x1cd217dc3c905f5) (w 0x137236fc7ad018e 0x21d436c44dd86ca 0x1bde4c684608dd7 0x157a37cc5290085)))) (q (q (q (w 0x674254455f897a 0x634258419d8ad2 0x2bc083418d8632 0x1c2e03288a28df7) (w 0x10a1a2c345060d 0x1bb4355471b8a56 0x1c9e08486b48ddb 0x1f043be8da10d0d)) (q (w 0x238c39687a30f72 0x1cbe47a87588d0f 0x1fcc05b839114d1 0x9c25b439190da) (w 0x170c44b85590722 0x9e1fd871b0b82 0x9840138cbb0ab1 0x225c35c869f0d62))) (q (q (w 0x14bc2e085c30722 0x1c0a013c3fb0a4a 0x9e29980271212 0xe21c8c3f70761) (w 0x127438c44b79912 0x1774182473386a2 0x166c1ec83db096a 0xd341d2838d1522)) (q (w 0x18143218431068e 0x1c14292852b0bf2 0xc161fb85330e22 0x224429287330e39) (w 0xe36299870f0716 0x30a1d2c1070d35 0x20c090859b8e0e 0x1c741c5869b0296)))))) (q (q (q (q (q (w 0x5b2399c5250a66 0x5740008183096a 0x16542cb85a10b4a 0x108446b825d02d6) (w 0x163c4708299052e 0x608487f30b82 0x127438c87330c16 0x19e44488711071a)) (q (w 0x65434d871d0d7e 0x149429785330716 0x1a121c6c889004e 0x143c29e82110446) (w 0xf3404283928b2b 0x12cc24c855307ae 0xb5432e870f0bee 0x20c423885030746))) (q (q (w 0x31d40ba816f0a7a 0x181430c86430b2a 0x11ec27184430bd6 0x149438e869b07aa) (w 0x1c4438986bf0e0a 0x1c6c2208717087a 0xe4e299838b1122 0x30c00081210105)) (q (w 0xc14430870f02fa 0xe4c38c84430c32 0x1c6c21e84410e2e 0x149438e869b0a5e) (w 0xe2c44886bf0e0a 0x14cc38387110e26 0xe4e44f8ae28107 0x214000825f10b9)))) (q (q (q (w 0x110c182870f0726 0x149438e869b0a5e 0xe2c44886bf0e0a 0x1c62000c5330e22) (w 0x2de463a8001171a 0xf5414380390106 0x2244292871d0e36 0x19e429987130716)) (q (w 0x2224013838d0a66 0x1dc2000c5330e02 0x1ac09940278ac2 0x7402586c08107) (w 0xe3637589ba860b 0x10fa1c9c1d10d91 0x225c1198d7309de 0x31c2c58873116e))) (q (q (w 0x208a1ebc3f71076 0x125c2e1443f85ce 0x13be2438c40892f 0x95a2cac3cd024d) (w 0xa9a12bc2c90a2e 0x20e22cbc33515ae 0xecc6a1445588aa 0x169628584f88b43)) (q (w 0x1412230c2a508c1 0xb4412b4505859a 0x17ae69d8b8684af 0x34ca364c2cf1441) (w 0x232469c46eb9192 0x35e16480d68e37 0x13322aec5610ab9 0x31e426844cd801a))))) (q (q (q (q (w 0x1cce63c848e89a3 0x2b6a39bcd3b13dd 0x34ec1d447519066 0x1d761648d368753) (w 0x95205dcd3b0175 0xb3c28e4255828e 0x1be037839c859f 0x1bda13dc2bb04f5)) (q (w 0x14463451d854a 0x1dce1e68d4e8def 0x95a2cdc7130b35 0xb0c3644257858a) (w 0xb46168875c8d93 0x1ba167c2c3059d 0x15846ad406f80ce 0x1e161de8b828ebb))) (q (q (w 0x11223c4c3c31705 0x9a4535478f8906 0xcbc60f479584d6 0x1e542b347978ace) (w 0x35417681368f33 0xd9467a85090742 0x1e9e09184368f3b 0x1ea653380b51345)) (q (w 0x1ba23d7c05d0ac5 0xcd460a427184e2 0x1ec606484fc8dd3 0x3ea150c50d0541) (w 0x17cc1ed47bd91f2 0x125e24b82968be7 0x12f4270817709b5 0x20438641779786)))) (q (q (q (w 0x1bc28047c58cbe 0x32840c8406f86d2 0xda40f085008f93 0x1f8e17f85e28f97) (w 0x98a3f4caf316c1 0x3ea0d4c1a91272 0x22c40558607034e 0x1d3c10b87e484c7)) (q (w 0xd1c44347e58e32 0x1b96372868a8fd7 0x69e05581a70c0d 0x221c6b282ff0931) (w 0x94c0c247f598a6 0x172414c88ac8fef 0x1fdc3a348078c0a 0x143c28987ec9023))) (q (q (w 0x20a61a98a689047 0x232c33d82610e75 0x15d46a5839a9057 0x115425848338716) (w 0x188c21a4455894e 0x2b7c2ae8b6f05f6 0xf1c570455d88f6 0x1bbe1c086ee8c47)) (q (w 0x2a7a41ac9851a99 0x259c2a648398636 0x219e1e1839c90c3 0xa2365c4bd0d95) (w 0x4dc280486b8a1e 0xe741f58b8b00ca 0x207c1b289e50636 0x2216435845490fb)))))))) (q (q (q (q (q (q (q (w 0x223e036806b10b1 0x23e4078837909f9 0x236436940f18a26 0x245358013029e) (w 0x26078800f01f6 0x2112007ccad0861 0x53e18780f195ae 0x7645ca844910fa)) (q (w 0x207c1f580af0466 0xde61b287690f86 0x4d44228ad71705 0x14244b5831b00ce) (w 0x76411980af1296 0x140c27c84fd0892 0xd941bc83f10aae 0x225c43987690f86))) (q (q (w 0x27942df839c8467 0xb4c263856886f3 0x42c18145bf94da 0xcfc194894c8217) (w 0xc0e35186af067a 0x14c41dd80890d61 0x25d402e869b1142 0xc0a044c6af0d46)) (q (w 0x22ec4ff40d781ae 0xee44e740d781ae 0x35c5e28089058e 0xee45d38bdc8113) (w 0x1744ba84050806 0x223435186af0112 0x11ec3778adc8113 0xc0e0e0803881af)))) (q (q (q (w 0x2f414b85f107b9 0x17c60ba801287bb 0x1cac05b86d10cf5 0x132449d467b98e2) (w 0x1abe240873e8d47 0x19ba0bcc50b02f1 0x952368c7531926 0x1c3212ac4bb1436)) (q (w 0x5e40d146d39202 0x22fe1d1865c9147 0x207419f803b11a5 0xb6c59548c1965e) (w 0x2ec19f833d06b2 0x2e4205dc33508c2 0x139c0eb4359800e 0x25ac56b8582918f))) (q (q (w 0x130c0ce48c9921e 0x157e166855e833b 0x68a465c0fd05a5 0x22940bc8c9b03f2) (w 0x110469541f98156 0xd741db839c919b 0x312c2f58aa091db 0x323a2f5c44105c2)) (q (w 0xd7416288d916ca 0x23d655b85be858b 0x170212cc41f04b1 0x207402e441f8b0e) (w 0x15a420783290b0f 0x264c02e48f7898e 0xd944aa81649203 0x29ac28985671202))))) (q (q (q (q (w 0x1a8c23888db037a 0xb8423e8a7b11be 0x227447b82d3131a 0x237e1438b9c913b) (w 0xaf400582b718ee 0x245461f489d913a 0x240e522854891ef 0x241e592844b05a5)) (q (w 0x35f2486cb5312c5 0x1c0c010801f17da 0x245e58f85e28043 0x142248dc3650ce9) (w 0x2e543618067119a 0x843a484411246 0x866bf88890e86 0x16620fcc1a703f1))) (q (q (w 0x142c34688a512ce 0x12fc0ba8c828d87 0xb1c5e084e311f6 0x12142a2850f0a9a) (w 0xb4a0ebc3c903ae 0xa5a3a1cb671896 0x7447e47498496 0x1e5e28587969113)) (q (w 0xc2194c32913cd 0xc2c59648fd870a 0x249639781329243 0x249e03480651279) (w 0x10e2495ccd713c9 0x317a498c43b03ce 0x2c34224893998ce 0x106430d86c90ace)))) (q (q (q (w 0x186e4b383c50a16 0x24fe04c80970bf5 0x1e7406a80db1735 0xa245c7479d8a12) (w 0x1af43a9494d86ca 0x18642e486bd8a4e 0xa2c142890b093e 0x1f7c4a6843d0512)) (q (w 0x3641f782fd0636 0x24c04b893f0cde 0x14cc34083650f3a 0x1f34422852d0086) (w 0x17421b493f8a4e 0x14cc340889f19ce 0x306a21bc52d0086 0x14cc34081131176))) (q (q (w 0x23d2089c527108a 0x1a4c1a88ccb113a 0x206464f824b04a2 0x1a043ef890b049e) (w 0x211429680430a66 0x149c39c87cd0eee 0x2ed402a48f58072 0x15622089230eca)) (q (w 0x22bc089811711ea 0xa2449f8845086e 0x149c14287530516 0x24c296804311da) (w 0x22ba089c5330d02 0x43c08d88bb1836 0x211429986810226 0x82c0d441138a4e)))))) (q (q (q (q (q (w 0x242c12781af193e 0x1d4c49f8c530fbe 0x17044748813101e 0xa1414580390d7a) (w 0x44c33782890e72 0x2a8452941178a4e 0x21ec0d8815102f6 0x17408b84410d32)) (q (w 0x14cc34088bb0f16 0x1ddc422852d0086 0x203c3a9893f0f9a 0xe410c86bd0b82) (w 0x19bc14482850516 0x2e3a08bc5270226 0x1ce20d4cb9d0732 0x15429380391432))) (q (q (w 0x1af42e0880f022e 0xa2c14281130cde 0x10c29986810512 0x15629388450a5a) (w 0x305a089c5270d72 0x14345d3411793ee 0x4444b588c915ae 0x4462b083650f3a)) (q (w 0x10f40bf818f12d1 0x2e320c7c28b0072 0x1540c784378516 0x1f842208436831f) (w 0xa2c1768af4886f 0x1ee235ec80b17de 0x74400b47e19b36 0x10dc3f089150442)))) (q (q (q (w 0xf5402e80f5031e 0xed41df83bb0746 0x10c02a847b0d7a 0xcd429986810a5a) (w 0xd9446a8110802f 0x171c30085708223 0x1b3a0c7c7451222 0x63c48a822103a2)) (q (w 0x1743d180f50f66 0xe8c19a80170222 0x11ec1da83bf0776 0x1a04296804300aa) (w 0x8841c940178a66 0x1e34692847b122a 0x444377877b01ea 0xe8c2b087810efa))) (q (q (w 0x11ec1da83bf0776 0x2d545d68ad6831f 0x63c4d743938ac2 0x63c00b89ae831f) (w 0x14cc34085310726 0x5e02a852d0086 0x23dc27889cb01e5 0x5d423d874d13ae)) (q (w 0x72c576418f9062 0x5d40c7846d171a 0x326c23d874d1062 0x1a0402a8017135e) (w 0x5e29680430a66 0x1565768a6b1775 0x1540e581d10519 0x20c43a68c9b02ea))))) (q (q (q (q (w 0xe4e116828c831f 0x11ec1c9822111ed 0x14b40218017135e 0xe4c658846c8727) (w 0x2d8a1c9c9af08f6 0x7cc27e8437872a 0x237402a850f0a7a 0xe4c0e681cb039e)) (q (w 0x11ec4d7818f0786 0x14b402185330d02 0x22ba0c7c017045a 0xfac4af83f10862) (w 0x31c3008c5312d6 0x24445f485c7015e 0x1f343bb85330d02 0x22721c9c3a30a4e))) (q (q (w 0x77c55888f90702 0xe4c64f882309fa 0x72c0e789650ea6 0x10c2998681039a) (w 0x63c35c822d0a5a 0x9c21c9c0170a4e 0xa6c4b2889d0702 0xa6e14681d303a2)) (q (w 0x22ba1c0cac70b0d 0x207c21c8c53051e 0x31fc24f82fd0702 0x211c2d58873126e) (w 0x93c4568abb0546 0x14cc340829b193e 0x1f343bb80170d72 0xe41d187df087a)))) (q (q (q (w 0x10c220818f1216 0xa6e293822d0a5a 0x1eba151cc6918a5 0x70421b8baf09b2) (w 0x314c0638be9193e 0xe4c3a9836509e2 0x14cc340829b039e 0x14b402180170d72)) (q (w 0xb4a14dc527031e 0x24cc56784d9151a 0x1ef44b28d1f0a26 0x1f343bb81cd037a) (w 0x9c44b2438184e6 0x9cc1c0828d03a6 0x16ac259823684e3 0x259428988470aca))) (q (q (w 0x74c0e88c6f0072 0x2a7448042378506 0x9ce19784d908e2 0x1e7c62982910b81) (w 0x92c13c8893052e 0x144c13985651276 0x7340e581bd12ca 0xfc411b8753051a)) (q (w 0x8b4299868104e2 0x10f43e68777002e 0x14b402184410fbe 0x2b1211bc527031e) (w 0x1fbc4b583eb05c2 0x31c3498c5306ca 0x1d4c5f480af016a 0x1ae42998681039e))))))) (q (q (q (q (w 0x10c3e68777002e 0x327c14d85270a5a 0xa8a139c18f046e 0x1f343bb8abb158e) (w 0x211c2d5887318fe 0x63c29387df0d72 0xa8a13cc22d002e 0x127c17e8279103e)) (q (w 0x242c42385ab126e 0x1f7c11b82730072 0x14cc340843d0882 0x1ae4116852d0086) (w 0x8de00b8527031e 0x242c5e1869905a5 0x29ec3e6877702f6 0x31a45cb8c5284e7))) (q (q (w 0x22b40e981d112ca 0x9c464f8273049a 0x14b402185330d02 0x149c0c786b9045a) (w 0x93601c8237002e 0x9c61b288931a19 0x934138876500b9 0x1f343bb852d0086)) (q (w 0x8dc53d8527031e 0x2e92126c5330d02 0x327a0dfc2e7037e 0x41c1c080ed04a6) (w 0x314c06381bf00ba 0x73c4b28753172e 0x8dc12681cd0396 0x14b402185330d02)))) (q (q (q (w 0x5c293818f0d72 0x8de12980ec837f 0x41c11b82831159 0x149c35c8c53018e) (w 0x9360c78c9f002e 0x15a412580ed020d 0xa0c1698753098e 0x14b4021824d1516)) (q (w 0x1a0453d87cd0eee 0x1ae462980c70a66 0x3b600b8527031e 0x131c2b489ab18dd) (w 0x1ddc545828d05a6 0x13ea126ca7b0f9a 0x22ba138caa71562 0x17cc1c48b310246))) (q (w 0x9ce64f8c530a4e 0x9cc15587fb0dc5 0xcec1a9836904e2 0x10c29986810d32) (w 0x31c0df822d0a5a 0x149c00b86b918a6 0x271831e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,7084261361771176714298),(1,14647012050793696149510),(4,5132051337499854574891833459310760),(7,123323420671525002857349186),(9,1026919682631073939),(11,1085494514460090423),(16,8966176086144683466816),(19,136904701403248),(20,1121530463943221474),(24,14362820694),(25,12953460790),(28,1425454),(30,1094495120404078731),(33,1982578),(34,68917073748282960992985282),(35,1008925627905581208),(42,75264524642111064458494120),(43,1080987069697228864),(46,1094496220117393614),(48,16242262243),(49,9187577558973267247304),(55,1094498968762245267),(56,74962330121229603585056975),(57,119861331779735),(58,9335146994218279608473),(59,133055739748507),(60,544757697290793403921059741836),(65,7158142938951252525190),(66,117658348617751),(67,117570471175457090184601610),(68,8966198607443301482526),(83,599232802892935526924194168989),(85,1139547611231649980),(86,106108710928407),(88,123615100178952994481725446),(89,1012654900665982928595003260938),(92,16644980950),(93,5132066194896241327188360813887630),(95,9187505493131147100320),(97,9187505493130475733149),(100,102266997989527),(102,562985689629827094),(103,176477723418653),(105,8855279415932480438384),(107,5111783787408689523997073242390722),(113,2031858),(114,1026942225639629000),(115,9335174030106943537182),(117,1026942225236975816),(118,596756922740555270429467959351),(119,123314123386405014953541657),(120,8486529213932875907266),(121,9187523502581048737944),(122,76473745663681218024734920),(124,1139544312226996437),(125,1026919683100868776),(126,136905372541104),(129,1085489020795371696),(133,5050916747929848845424482624012482),(136,616567590700032061075007062175),(137,16643448862),(139,1121528263376298190),(151,8634058098081557733406),(152,873790146729820294),(153,873792345753075846),(154,873796743799586950),(155,124804368777350),(156,157240766414870),(157,297135835857889432578000699416),(158,873791246241448070),(159,873793445264703622),(160,873797843311214726),(166,126456319918135),(167,581901340111458275621525348546),(169,1040450275608043655),(170,2089335797133173826439968242941962),(171,7969961829223145652376),(173,4612122900030191558685),(174,10847144912192706764806),(178,95668787273862),(179,131956429291584),(180,16913318012),(182,7464223873909382567510261274869794),(187,8892389114799929794740),(188,1139547611231617193),(192,2170465435547780508135207559380998),(193,10994736881380184383498),(194,2398346975798534291481),(196,72846525446946367144100034),(197,797232803100295329),(198,1058470171138973835),(199,1121528813869031479),(200,837765199746654346),(201,1053944579064422538),(206,1139539913509404845),(209,76473745663674068514472104),(211,1139547611231649965),(212,4929197530297747504649627273150598),(213,9298280541963685781725),(221,71032730817082911465283752),(223,1085494515668049975),(235,76171514199764314497818726),(241,102266662445202),(242,16108011632),(243,76472970819354333613318338),(244,8670987648569691291822),(245,5050921699085469258634026959601832),(247,8966135553199758000274),(248,65289927034732198289334346),(252,1139547611231650008),(255,35738087579677),(256,9335174031211086225629),(257,75264044968212307621019794),(262,626472924476817976968210743453),(265,7160294778276284340555670570369083),(268,136352327991353),(271,4206308057702352912402),(272,1121529913448865973),(274,562985691509022762),(279,132506923385005),(280,105564995936424),(281,8458366513103154531687713296842811),(283,10588994084000791715866),(286,113812943519879),(287,337600488073151205944757994323605647114411),(294,2821381868102298403037934297315582958260961400),(295,4612167939325604323375),(298,626471111014333120970506125481),(299,1139547609620979900),(300,1139544310683238557),(305,626472924476817994562544238760),(306,123709487841433),(311,869298643206905910),(312,623994626103877135386253156407),(314,1139544861915488429),(317,75264524628593670587252920),(327,4612122917624927969311),(328,1022612225890252600466699935773),(330,15436562490),(335,1121514518809747640),(336,75264598429080764441837767),(338,139104932995265),(339,76473745654660274002067534),(340,8486340029207381065789),(345,34458075595187426402336786),(351,1769969634775760962),(354,8966135551550423122054),(357,8412683683694915035271),(359,9335169526511544410281),(360,75264598469620858474914005),(364,1468229559387742214),(367,101709187899414),(370,116010960453811),(375,73450914556265487358607560),(376,986395533261389980),(377,8486466158039662133442),(380,16644685937),(381,1121523315909451977),(384,12765628834200420605963),(385,11879440430),(386,7637740259473471168566),(387,12175328519691929477130),(392,990912328303599755),(398,981897982156300426),(399,1053955576194228362),(400,1053962173263995018),(403,1080977173152276544),(404,121509928083591),(406,8634067138824709456076),(408,15436873934),(409,1135039612953886861),(413,9298276039463033012434),(418,99740549559798609098661898),(426,129203219914782),(428,8966153565948462940307),(438,981902380739747986),(439,1089990970819895442),(440,1089990970954113170),(444,65289927304984464110731294),(450,1884247),(454,4611951758295274070038),(456,4612122917624860860447),(466,157240766414874),(467,211692274780987414),(468,8597218685024632193230),(469,1040455773166362759),(470,8855486620552029077654),(472,3579082731498989117471),(483,9187505488733100589209),(491,37783175050993310567456799),(494,27808651491859996736970781),(495,12765628834200420999194),(497,121510397894811),(499,8966090515553747280019),(500,66499000698567076326113426),(510,7708172341677700124820318760296474),(511,11621863147636018077725),(522,10552519497145680912406),(523,3579082729848245248025),(525,194067493543961),(527,11843296142911737389103),(528,25841342078998),(529,69823436044572409724002442),(530,35737819275295),(531,9298240005718076661856),(532,1094495120471548054),(543,127008023109771),(545,130869909619371662761017375),(546,16242229475),(547,1035948325181448397),(548,15705358563),(549,1058466323519627465),(550,15238852613418722279455),(551,14020088509750529499165),(554,1058470170803470504),(560,1139547611097399374),(565,1044962120432033961),(571,27649384504),(572,8412701696994047139994),(580,1080947480969355321),(581,5132066197314019215469570044534936),(582,1080992019110232232),(583,9150670557827942875336),(584,9150666051479267508390),(587,601692660903768064224496418842),(590,136905372786861),(597,8670987641972487217325),(599,1139547611231772898),(603,783685165141942303),(604,8412728725739107090582),(610,1139547609419415733),(614,8634062628076712550547),(615,76171514204273961841918163),(616,1135039612953886941),(617,1135039063399170220),(622,126458535796947),(626,68917073748280760425775261),(628,1121528813870096557),(631,136905372328105),(634,9039999091788108751027),(642,9335147007963584798933),(643,1040455772629491847),(644,8966144560948835467414),(650,1302574),(652,9335174029561348718773),(654,626472924403062544563535626318),(655,1135043461982617780),(666,14352107383980324208694),(668,4612231007314788229180),(669,71335294236807155785498762),(670,1121530463808970936),(673,1053944571010342955),(679,1292583126337929242),(686,616566986015761329824378511554),(687,616566986015747811327707029698),(688,136905372786883),(693,1121524407836917814),(694,126457662455905),(695,120410415939723),(697,14942159955973048975366),(698,14497112150),(699,15089887040847405711394),(700,508966138500620344),(701,3514655),(702,3547451),(703,37782916774058281973399612),(704,3449113),(705,616567892931419408538531381442),(706,76473561110659443088392348),(708,5132014196880787449238776181211167),(712,1121530462063755417),(713,3547423),(714,75263934283230518485172380),(715,5132066196709630052102306700738752),(716,75264635291046463315312792),(717,1121520013012082742),(718,9187505493130476003485),(719,990912328437547147),(720,1013429227600052344),(722,1139547611231699154),(724,9335174030110903435433),(726,3481903),(728,3547439),(729,1040450275608510671),(730,1080992567254663265),(731,136349642924089),(733,309519165923766777377276010522),(734,1085496717980688557),(735,626470506071704371203474423965),(740,3547457),(741,14942425704640249831490),(742,581900735316453022437379367069),(743,1035908187906162790),(744,355825057190371350),(745,1080944184179867760),(746,1837523629186318402),(748,1837524728832122886),(749,972895731106570441),(752,3383631),(753,409872651033993247),(754,3514703),(756,8966104026902922125513),(757,8966176092743297212554),(758,1026919682631098536),(759,68010046828697926813081626),(760,8412548562510545256595),(761,414381199000330266),(762,9335137998015013953709),(763,136905372827879),(765,1116972981198831736),(768,3514721),(769,8892375595203209781421),(771,1139547611231781084),(772,222109000056931),(773,1531950),(775,136904768463029),(776,4169450608248966889514),(777,2973999),(778,1026944423119003801),(781,42041886288397049912948045810308235457),(782,123709555318987),(785,75264192587193745604616345),(786,129758144356491),(789,8707921672962785788108),(790,1360215745762902063),(791,1139539913039519931),(792,3449209),(793,131956832206950),(795,1139539912234213546),(796,11585118278274758623261),(798,12765664863547799822362),(799,9298276039463032750258),(800,626468692683038006252437831874),(802,73446855664506345747865631),(803,175938504687681),(806,684627416971264024),(807,9335174022963675021472),(814,1585335794821455960),(822,15705227370),(826,118211594018951),(827,4612208486566060294173),(829,8043618172539943247899),(830,9187577554025263595719),(831,1441187618846343197),(832,1753174),(833,977349845126225949),(834,7895918115856058875935),(835,5111746643766496111482519551737903),(836,131956832125040),(838,626472924476817982466171535513),(840,8265136759850902552728),(843,9003105606939157643476),(844,1094498968695120058),(849,1139543212379676845),(851,121509928083654),(855,626472924107896624987082825922),(859,74961296887348556594683935),(864,80273610948662),(865,5132066197314092988935067343012024),(866,132505983885488),(867,1026942225639661710),(868,1139544861915750605),(869,1121528814138663081),(870,1117024657037074511),(872,96723216019005593306497079),(873,981886976972283931),(874,8855301932278463569979),(875,626472622171585122908642017474),(876,11585118260681968443421),(877,11584848044704326213661),(878,129207314800782),(879,8855419042361449373723),(882,15436316700),(884,16107962447),(885,1053963273782313099),(886,9298167939323516395550),(887,72846340947973834647601346),(888,1855518784564428829),(889,1085473625149415478),(890,1121523315305357481),(891,932353986195079307),(892,1982567),(893,19194404895),(894,614091710584585833374241325254),(895,86447346399161059162128475),(901,120960977133715),(909,990912328639283339),(915,1288161445427413014),(916,8855419025868774957083),(919,1597518),(921,1117025214578606280),(923,8486475169637500305608),(927,9335079445721964413122),(929,73450914551760238665105602),(932,21476384833),(934,9187573055923462799541),(936,8560329705974532849870),(942,75264524642109967430238414),(943,16644833359),(946,1040455773166624942),(953,5050921698178590426475167734767767),(956,136353804828750),(959,16644964558),(962,8966131050149953347719),(964,9187573043827760636039),(967,1121524965713928361),(968,3948040130970779901981),(969,136354475212879),(970,1139535512979595432),(971,1139547611231527100),(972,9335151504415446753448),(974,73450766964291902169669782),(975,16644276252),(976,16913186940),(979,1013430876934512797),(980,270248416054075421),(984,9003105598140916899991),(994,981868287690530839),(996,6862999541770848927915),(997,1094498968694907027),(1000,8966135552100313743546),(1001,15705358442),(1003,963853886832238615),(1004,1117019159478525991),(1009,3948013104425213583391),(1010,1117024661869035577),(1012,126455918198952),(1013,136353267196001),(1015,1094495120471548102),(1016,1117024664017289336),(1017,3383583),(1018,109416937314146673645944930),(1019,37781330205429360616488985),(1020,13892935819),(1022,35738154688538),(1023,1288079525166702614),(1024,783720354011013254),(1025,136905372410025),(1026,19260776504),(1027,194080446873656),(1028,8264979067335235330075),(1029,1094503917638443206),(1030,8412692696941886718105),(1031,3383599),(1032,4543735157975533664551676160458777),(1033,3383611),(1034,131956831207521),(1035,131951999328286),(1036,35738154819626),(1037,1058466873409683663),(1038,127008023109834),(1039,1094495670428688586),(1040,16174678125),(1042,13892804747),(1043,136354475212913),(1044,12766097227253968789533),(1045,1135009371148263485),(1046,13825220662),(1047,8855419025868775497821),(1048,1121528813870317752),(1049,626466576952150700410548142287),(1050,584378730572463725123344892075),(1051,131956429242426),(1052,8966176086146227085451),(1053,157236270161951),(1054,1094495670428213395),(1055,15034073142),(1056,2031703),(1057,2031830),(1058,2031846),(1059,166033436925999),(1060,8965991420966902775942),(1061,1441220604597854264),(1062,851278747542053002),(1063,157233854013465),(1064,133605831188693),(1065,2629947),(1066,139104396075240),(1067,1121523864993988761),(1068,1139547611231568050),(1069,21542199318),(1070,35738154688534),(1071,123708548317337),(1072,75264192587205291147804856),(1073,963850593868234838),(1074,4612208495362153349176),(1075,1121514518809354390),(1076,3481935),(1077,1121529913650462901),(1078,3383643),(1079,3579082731499056414794),(1080,2842939),(1081,3416379),(1082,2580767),(1083,990912328437964954),(1084,15033311286),(1085,35737886384166),(1086,73450914502215694894686402),(1087,878304192523108507),(1088,14765744323),(1089,136355549855856),(1090,9187573052624592257192),(1091,16644685902),(1092,13892771975),(1093,14362869824),(1094,14362591262),(1095,1139547611231117459),(1096,1884374),(1097,9335079443522806939842),(1098,1035951067181662287),(1099,3416445),(1100,8707921672960638042284),(1101,1747451636638908482),(1102,626471111014315102174688477372),(1103,15101272217),(1104,16644292638),(1105,76473745663674070930456748),(1106,1139547611231617208),(1107,1103507265045233832),(1108,436899747295928380),(1109,14430003350),(1110,16644571200),(1111,16644833376),(1112,1139547611231699122),(1113,1094504467595583658),(1114,35738154819622),(1115,3416411),(1116,9335079445721628868802),(1117,127008023109774),(1118,1139547611231748312),(1119,1585386374235431003),(1120,8523368657784718016706),(1121,1139547611231748280),(1122,113812742463627),(1123,9298280541962477576307),(1125,75264524628591471094153392),(1126,1094503917570711699),(1127,4685801187413691864390696734933126),(1128,35737886253078),(1129,69823436044572409723961478),(1131,25841073643542),(1132,133605831123122),(1133,16174620839),(1134,136904567160984),(1135,1040455772025610374),(1136,3481969),(1137,1135030266030686301),(1138,1085494518286459078),(1139,129206173802669),(1141,127007485706375),(1143,118211392684167),(1144,118211392954503),(1145,864792845160399020),(1148,139102986346675),(1149,1135039612953886924),(1150,15436791994),(1151,226503757889592),(1153,9187577560622266253498),(1154,1360145915297783846),(1155,71032804604064704868483266),(1156,175930249584669),(1157,9150639005139001606187),(1158,8412728717491897098397),(1159,14698438810),(1160,175930249584699),(1161,563013731203162141),(1162,132506654875817),(1163,7637843809275256201247),(1164,136355683876942),(1165,1094495120403849351),(1166,837705268711596057),(1167,990912328639144095),(1168,71032730763038616022532234),(1169,129207784038539),(1170,770195809891303502),(1171,1058466322848080019),(1172,76472970792326687528386754),(1173,76171477315281166639186055),(1174,118211393175753),(1175,1094495670428459155),(1176,9335079445721561710752),(1177,139104060407989),(1178,11585073225236054728730),(1179,3416427),(1180,626472924513724994056789401772),(1182,1058466323049865370),(1184,355825057190371354),(1185,972895730905194646),(1186,1013428127551529110),(1187,1040445326933483655),(1188,131954280882240),(1189,1094495120404332698),(1191,25841342079002),(1192,1058469622188753101),(1193,7084252354570109820987),(1194,118211594215559),(1195,8412710711340798935190),(1196,113813010899103),(1197,118211594494102),(1198,76171182131329593450250374),(1199,8412728726839155589314),(1200,968389382498336903),(1203,9187505493132019597506),(1205,120410617782426),(1206,1044962121035858055),(1207,129207314800775),(1208,1085496717645291693),(1209,9187573055923462873301),(1210,8412728729038447247554),(1211,123709554942103),(1212,986402131606552718),(1216,113812742332555),(1218,8707921662516351344815),(1219,9298280542513307254996),(1221,139104060407869),(1222,76473450479740094625972418),(1223,16106922038),(1225,8634116677871190270156),(1226,1094498968963555482),(1228,1080977172749623354),(1230,995348849868660758),(1233,1292566082363932698),(1234,1121520016703504534),(1235,711653963477475462),(1236,1441220604597829661),(1238,13356005721448725102666),(1239,136905372786864),(1240,1585320401323089943),(1241,62567150454755190760529942),(1242,4612122917624928018491),(1245,1288061931101593622),(1246,1040449725517127830),(1247,1121529912375025817),(1249,8855491110951476633678),(1250,1139539913509396685),(1251,711652314142883979),(1252,1040449725315375251),(1253,972895731106177177),(1254,37783211917454912755327005),(1256,9150666051479267909830),(1257,75264524642054433703206972),(1258,1058472916629209118),(1259,1121530463808970968),(1260,1135020364117450849),(1261,16644694215),(1262,1053962173465329862),(1263,1121523315976634537),(1264,1121530463137374361),(1266,118761685926023),(1267,13893189767),(1268,5132066196407620016681475903127746),(1269,113257281757238),(1270,1288077325875011610),(1272,1581102),(1273,130307229155533),(1274,616567892894588977933727752392),(1275,136904298954967),(1276,129754183884854),(1277,1139547611231772903),(1278,94904624852840169098043423),(1280,601710194387062244390360170690),(1282,1121528814138876109),(1284,1058466873409683661),(1287,15436873824),(1291,986403780672577675),(1293,1139544312227045589),(1294,1139547607875051574),(1295,76473450461721297264574638),(1297,123617277192009961460531234),(1299,68917073748281861346967709),(1301,4612167953620597465117),(1302,157788307726395),(1304,9298212975316300472413),(1306,4612095881731566403615),(1307,4612095881731566198806),(1309,2213875024314985824278),(1312,1139540462862344379),(1313,1121520016971981005),(1316,1121529912375124149),(1317,13825351734),(1319,15033032758),(1322,4612208486017445355549),(1323,940939013525403965817992208413),(1324,1139544860908806301),(1325,9298240006267967611082),(1326,76171292834334579537576138),(1327,126454440845342),(1328,118761685827607),(1329,1139547611097522381),(1331,157234122448925),(1333,124806650757288),(1334,9335079443521531822237),(1338,157787099717679),(1339,8929206035155875692742),(1340,1085494518957547718),(1341,1085494518957662409),(1343,8966203116541158547657),(1344,132506990485703),(1345,16107962422),(1346,1053962174002225353),(1347,623996742166823858302160109778),(1348,1094504467595583690),(1349,1139544311555875029),(1351,1139544311555596466),(1352,63140865398124028221031242144504447042),(1353,1085496717980950733),(1354,129206509101195),(1356,4612208489316651565116),(1357,1085496716705767594),(1360,127008761258150),(1361,139103322202328),(1362,131947905540150),(1364,1585335794821431325),(1365,1040450275608019079),(1366,9335137998014275797193),(1367,990912328639144093),(1368,103916332540050),(1369,123709823656093),(1372,8929264583050610270409),(1373,1135039612953878729),(1374,120960977158219),(1379,8412710713539151020189),(1381,1139547611097555175),(1382,1044962122310992040),(1383,1139544862318362829),(1384,1135039612953886923),(1385,1026919682966642856),(1386,1085496717980852429),(1387,9187505488733838868674),(1388,1121523315976560841),(1390,623997044361412295409798979800),(1393,1121523315305160857),(1395,9187564043226314375342),(1396,616564265785070719723181252782),(1397,1139539913106481325),(1398,1026919682631073959),(1399,9150301215920327696438),(1406,1094503917571096746),(1409,4612208486566060326968),(1410,73450582456301171074187318),(1411,7784962898852928225354),(1412,75264524642054433703206971),(1413,14020088505352482938909),(1415,1288059732078313497),(1416,130306826453197),(1417,626472924476817990714052501698),(1419,9187573052624927908041),(1420,1121529911972421813),(1421,75264598474127207284015278),(1422,129206509478086),(1424,1058459725509378102),(1427,71032878391041000176476354),(1428,1040451924875927757),(1430,8670987639222433071242),(1431,118761685901447),(1434,72846414748459278966317232),(1435,131955220676705),(1437,129207784562827),(1438,127007486197961),(1439,1058472920723677391),(1440,981843547941068854),(1441,15435980854),(1442,122407096840658888262115334),(1443,1099011914909573335),(1444,14020088512500852293692),(1446,1121529913046376658),(1447,1121529913046393045),(1448,1094495119531794579),(1449,8412728729037172129949),(1450,9187564043225576104141),(1451,1094493471136538771),(1452,8412728726288393060509),(1454,623997044324487280414646960322),(1455,1884275),(1456,98967590600758),(1458,133605831155925),(1459,1094503917571219669),(1460,932356186829086859),(1461,981904030141407378),(1462,120960977551507),(1464,1044962122311000233),(1466,131956428636239),(1467,4929207435329698817189611755372738),(1468,1121529913046163637),(1469,932330345151381558),(1470,157236269932573),(1471,226505905635416),(1472,131956429013022),(1473,1094495120471548039),(1476,132506990272685),(1477,873796744135131270),(1478,1121528813870399662),(1479,1094498968359354514),(1482,1094498968963571890),(1483,1094498968963571893),(1485,8966135553749580988562),(1486,1040455772025503878),(1487,8929206034605582499975),(1489,1040450824424702118),(1490,1040455773166624934),(1491,601708682971479263127449272524),(1492,8523413693780991524998),(1493,1058470171944542378),(1496,1044962121573064870),(1497,128107534688406),(1498,127008760782983),(1499,1040450275608436886),(1500,9187573052624927580329),(1501,1121528813870399654),(1502,136904298463385),(1503,1040450824827379878),(1504,136905372827849),(1505,129207784546474),(1506,15771877406),(1509,292764765795901465),(1510,131956428365878),(1511,131956429406262),(1514,14631485530),(1515,9187523510829668040891),(1516,1080987069696950302),(1517,83017490432031),(1518,15436333086),(1520,131955220553782),(1521,113262180704314),(1522,990912328102273181),(1523,810742502202261534),(1524,562985691508891674),(1525,123159128309824),(1526,1094503917571063974),(1527,1094503917638443174),(1528,995415378779332754),(1529,123159128260666),(1530,16108003425),(1531,138553499172988),(1533,136355548954703),(1534,1139539913509134509),(1537,128656685744225),(1540,1058466873409659027),(1541,8634062630277010899082),(1543,15436726350),(1545,15033983055),(1547,16107962574),(1550,136355548954721),(1551,1139547611231781052),(1552,131955221004312),(1558,1135028616763613340),(1560,7969961829221736317074),(1561,1058466323049701515),(1562,1085496717980590253),(1564,133605831221461),(1565,1121528814205984944),(1571,1121528813937426601),(1573,1094503917571219657),(1574,9150612004984600494274),(1575,2842927),(1576,8671005662968670707912),(1577,16644784218),(1578,614090803705735664516096958635),(1579,65894353330339971014918343),(1580,1040418382992457758),(1581,12987642788329841672221),(1582,131951999180830),(1586,123709554942109),(1589,126453636219014),(1594,73450656238788712510881960),(1595,16309051578),(1596,1974501),(1597,1139545411805782232),(1600,1035908187906162743),(1601,1035926881885814886),(1602,463901001343295510),(1604,481935191867514911),(1605,1094502817254269082),(1606,8855491099955487432747),(1608,1139544311555645621),(1611,15436726369),(1613,16711983320),(1615,16913465468),(1617,138555110088899),(1619,123708548309145),(1620,1139543211708489904),(1626,139103321694361),(1627,1085496717511073962),(1631,16644522042),(1634,626472924513693461712236642456),(1636,136355548889143),(1637,16644964464),(1638,15436283928),(1639,9298239962829606887517),(1642,76473450479738993235148974),(1645,932353985121140783),(1647,9150593986187239162008),(1650,136355548913776),(1651,1040450275608486038),(1652,1058470170803527819),(1653,1035941171577012321),(1654,1053955570086527073),(1656,581900130890490747562029564038),(1663,8486484144393913065499),(1667,15237573604870793191453),(1669,40380067307745012927016967075641491650),(1673,139103321718941),(1675,86446682316374402262327318),(1676,4612208489316584456252),(1679,1139544310817661106),(1680,120410416210059),(1683,614091710621479301175191879814),(1684,74962293200719308108980422),(1685,133605830647955),(1686,856725236946700783730016108570),(1690,118211393167499),(1693,14497276099),(1694,68917073739274662092333259),(1695,71032804631086303169601739),(1696,13355924648406880313391),(1699,8634116679520659103951),(1700,9298240006267967611085),(1704,16107814966),(1706,114852565058373786924490781),(1708,777497073694557694128294322202),(1710,76171514199766512648683714),(1712,1414215499172503602),(1714,16644915306),(1716,8486367051900562825238),(1717,118761685377159),(1719,123709555220633),(1721,12765561280206010277919),(1722,35737819144217),(1724,3394610782212584628246),(1727,15436611648),(1731,15436824666)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577747 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x327c1388be90ea5 0x14cc34080ed049a 0x31c116852d0086 0x149c0c786b918a6) (w 0x34ac1f540ed802e 0x1a0407683651736 0x8b429680430a66 0x119c58884de81db)) (q (w 0x1944e483a1065a 0x9361b283eb0882 0x22241968b1109c1 0x9342fd82ed0742) (w 0x14cc34083650dd6 0x14b402184410a4e 0x10c2208b34849b 0x6fc076824d0a5a))) (q (q (w 0x9c62998681031e 0x314a139c1bf09c5 0x6fc076824d0ffe 0x5c293818f0d72) (w 0x24dc41087f484f3 0xe8403d82790b16 0x1a04138827308ce 0x10c220843d0a66)) (q (w 0x6fc076824d0a5a 0x1f8c35c4271831e 0x314c29384410fbe 0x5c0df80ed049a) (w 0x10c1388353031e 0xb9c48b42738a5a 0x9c41a982730f16 0x1a04076824d18a6)))) (q (q (q (w 0x63c00b86b90a66 0x39200bc1bf0a4e 0xce44608d471896 0x40a076c05d05ce) (w 0x63c3bb8017037e 0x119c271424d8a4e 0x8b412687ef0fa2 0x5c0768365037e)) (q (w 0x149c0c787770f9a 0x14b402185330d02 0x173c0d285f0802f 0x112441c8bc109c6) (w 0x15140fe8b830fa2 0x2b1c242829f077e 0x63e1b287690f86 0x1f0c4ba840703ad))) (q (q (w 0x2ab421641a58ed2 0x3820dfc2c70592 0x24f44938115006e 0x6940df87370dba) (w 0xd9421487d10892 0x8cc2ff4037831e 0x1f6c21882a9034b 0xe8c1dd8b130f6e)) (q (w 0x1f0c116818f006e 0x5c42285310ed2 0x10c299868107e2 0x1ec42a440378a5a) (w 0x2a6c3658ad2831f 0x143428782d30d8a 0x93c3a541bf831e 0x72c0e8803903af))))) (q (q (q (q (w 0x13fa0e8c0170a62 0x1b12064c5490192 0x143c1698c8303a2 0x134424380c90a1a) (w 0x1f6c0df87d30892 0xe6c1ce846105b6 0x1da401b805d066a 0x5c42285310f86)) (q (w 0x1a042968043045a 0xa3c35841bf8a66 0x320c0ef81350092 0x169427f87db03a2) (w 0xe8c6c387d30892 0xeec3db81030d8e 0x15042438ad70652 0xdc02e87690dde))) (q (q (w 0x14c43e1852d0086 0x6fc2998681077e 0x20d2126c017108a 0xcbc1268a9b12e2) (w 0xefc56b80e50206 0x1da43e1822d037e 0x17400b88450a62 0x10c2998681006e)) (q (w 0x2b5c59740e58a5a 0x313c31641038652 0x12c35880391ae6 0x2a6c075833d0092) (w 0x173c69a87f905a6 0xd4c1b4835d0206 0xdc6c3805d01ca 0x10c299868107e2)))) (q (q (q (w 0x1da43e1822d0a5a 0xde00b88450a62 0x12c3e984b70d61 0xcf454d8d870092) (w 0x1a0418687f9103e 0x5c29680430a66 0xe72072c0370a62 0x3ae1ae850d031e)) (q (w 0xc6449681bf85a6 0x3241ce424d95ae 0x11245ae835d0a1a 0x39456b8461049a) (w 0x14b402185330d02 0x14c43b487c3045a 0x32619a8017108a 0xb4c59783e70b9d))) (q (q (w 0x1da43e18ad701d6 0x13844c2819081cb 0x2a6c18584bd045e 0xe40e981d6849b) (w 0x138c30181c10026 0x140427c81df0a82 0xcf42e7836900de 0x1f6c3e1833913ce)) (q (w 0xb1c01b82cd01ea 0x39412684490fa6 0x1a0411680c90a62 0x211429680430a66) (w 0xe8c5834013802e 0x320c287890309f2 0x121c27083f703a2 0xc24568832b1b0e)))))) (q (q (q (q (q (w 0x3d43ed801305fa 0x27dc3db82c7059a 0x93422487d3006e 0x2114064853101ca) (w 0x10c2998681045a 0x311a009c0170a5a 0x4c2b6406f890e 0x14c43db8531002e)) (q (w 0x14cc34089f7002e 0x4e00b8845006e 0x1edc0098ceb03c9 0x20942e740178a62) (w 0x1f44224893d124e 0xde1b284291706 0x1a2c15481a51551 0xc243ed881f158e))) (q (q (w 0xe8c1df8ad71626 0x21141168017006e 0x14cc34087690f86 0x14c43db852d0086) (w 0x162c08e8d16802f 0xaa433b82330e96 0x8441f884090d16 0xa7c3ed887d0876)) (q (w 0x1ec281850b0892 0x26940c787d105a6 0x5c1dd8a4305a2 0x10c299868106ca) (w 0x2114009822d0a5a 0x5e29887690f86 0x1a0400b805d13ed 0x211429680430a66)))) (q (q (q (w 0x1e0c00981e5112a 0xda455840378a62 0x32628585a509f6 0x1b1c10980510321) (w 0xfc453684310c4a 0x130447384ad0c0e 0x92c06484490616 0xdc00b8d87045a)) (q (w 0xe8c29680430a16 0x14cc3408ad7077e 0x211429887690f86 0x2ac536858481cb) (w 0x1a041df83b501ca 0x14c43b487c30a66 0x14b4021850b002e 0x1ac2072c42f108a))) (q (q (w 0x2ec1a98d79022a 0x11241cd80bb80f6 0x240c1f882f71766 0x3940fc88bd00c6) (w 0x4c11685330d02 0x361c29887690f86 0x10c2858037002e 0x1122072c8450a5a)) (q (w 0x25141f888330176 0xeec4fa81f91206 0x1a0428580e50f6e 0x8b429680430a66) (w 0x1da43e188450026 0xdc00b8d870a62 0x464081809a8177 0x30b44a283e70ee6))))) (q (q (q (q (w 0xeec4fa84350876 0x1da400b80370c66 0x14b402180130f86 0x2ec42285330d02) (w 0xa4437840e58a62 0x63e04087fe8207 0x33fc6668b0f0d61 0x1d2c0918227023a)) (q (w 0x190c2e485931096 0x15341f882110aa6 0x1f6c00b84350876 0x39428185310176) (w 0x4c40a41a5908a 0x6943db81d18a62 0xa0c40041a58a62 0x5ec51d82530e96))) (q (q (w 0xc2c063833d095a 0xe7416986b100f6 0x173c1b483e716ae 0x12d43e98625165e) (w 0x14cc34081a50966 0x1da43e1801303ca 0x1f6c01b80171b0e 0x39428685310176)) (q (w 0x6962968043108a 0x123418581430a75 0x2cbc2e783e705a6 0x12d43e986250506) (w 0x8b429986810966 0x1da43e1801303ca 0x14c405d87db006e 0x69429680430a1a)))) (q (q (q (w 0x125a01bc0e5108a 0x78c3a582a919fe 0x8b45ab811d0232 0x2ec3ed80171b0e) (w 0x10ec21a83f10a1e 0x211429881d10f6e 0x10c299868101ca 0x8243ff41a58a5a)) (q (w 0x1f6c12982371606 0x39428185310176 0x74e00b8d87018e 0x33343218593031d) (w 0x1d2c01b81250aa6 0xfc40d286b103a6 0x7443db84350876 0x2ec3ed80171b0e))) (q (q (w 0xde07285030a62 0x164c0c782850d61 0x10c412986050e96 0x1edc66683f71a32) (w 0xdc1d183bb0786 0x2ec3ed80e50a06 0x14c442280171b0e 0x26f200bc5330d02)) (q (w 0x12409b8369012e 0x4da01bc8bb009a 0x25ac04c809701b2 0x2ee22883650f3a) (w 0xeec072c013182d 0x5c0808113006e 0x14cc340852d0086 0x14602888ba834b))))))) (q (q (q (q (q (q (w 0x3920e8c0c90155 0x44c1dd801700a2 0x14629986810202 0x6940288765182d) (w 0x44c1dd80170026 0x14629986810202 0x152a072c67d0735 0xa841cd41a58f62)) (q (w 0x1f420e9cad705a6 0xe820ebc39b08ce 0x13e427e846700ce 0x75c23387ca8427) (w 0x75e10985410736 0x8ce42f89750871 0x9c613584c90ad1 0x1b64139c87514cd))) (q (q (w 0xba4027834084f3 0x29d43ff428f862a 0x9fe274827e8523 0xeec33785270ca1) (w 0x94c1fd83dc8537 0x90612085688543 0xa8e1f38d350c99 0xaa60e78959024d)) (q (w 0x3b2168c2e71181 0x23944ba43298fde 0xe6c1bd832914ee 0x14843374329886a) (w 0x25d4076804315ba 0x199421a832905c2 0xca632c829b199a 0xd0621a840701d9)))) (q (q (q (w 0x101c02e8b2f0545 0x199419484350e7e 0x199a151c29b0cb2 0x2a8a1c0c2a30df2) (w 0x22e21c4c3290536 0xca432c86651572 0xa8c1c483810536 0x7e435788bc8547)) (q (w 0x1742018ba68653 0xb446664381887e 0xa8e1518c208713 0x228c48182750891) (w 0x9d652483290a16 0xa8c14d86590711 0x11045498b768537 0xe265f680428547))) (q (q (w 0xe4e1f983f51135 0x6fa1eec7970085 0x12bc02141bf95ae 0x103456b8ba687eb) (w 0x2e54021440d8822 0x10b63a1887c8823 0x1c0221bcc130eb1 0x1a04299866d02fe)) (q (w 0x115e22b88a6887f 0x10a14dc0810535 0x214210448d8a02 0x12be142869a892f) (w 0x10a263c3bb0e6d 0x216402144d19402 0x137e02e860689b3 0x1a0214dc29b0fad))))) (q (q (q (q (w 0x13ee1dd84e98a56 0x2ef2262cad70989 0xd6402144ff824a 0x140610c89a886b3) (w 0x144e24e874d00a9 0x10a29dc4ef0071 0x1104435454b9166 0xd961b280428aa7)) (q (w 0x10a0eec1dd0085 0x143c02141df83be 0x13e627c80428a1f 0x10a27ec4fd0085) (w 0x212402144418882 0x18627380608adb 0x10a279c4f30085 0x13c402144f789ee))) (q (q (w 0xdbe273836e89e3 0x10a285c50b0085 0xd7402145118a22 0xd861b0804286bb) (w 0xdc21b1c3630085 0xdac021437189ce 0xda61b4804286d7 0x10a286c50d0085)) (q (w 0x252c02141e183c2 0x111627384448ae3 0x10a2c3c4e7130d 0xcec02145f1932a) (w 0x17fe30380428677 0x10a301ca1b0085 0x2a1c02145058a0a 0x18b64b980428c0f)))) (q (q (q (w 0x10a319ca8b0085 0x202c021464d94fe 0x1d603a80428cb3 0x10a332c8510085) (w 0x3e4021466791b2 0x19de5a7804281f3 0x10a33ec4e715b9 0x2c6c021468b962e)) (q (w 0x1ae654480428d5f 0x10a35ec4e71571 0x2c4c02146c58fde 0x1a5e34b80428d97) (w 0x10a367cb510085 0x2d9402146d98dfa 0xf9e1f380428dc7 0x10a2f4c5e90085))) (q (q (w 0x20f402146f196ce 0x1bf65cd80428df3 0x10a39bcb970085 0x297402140298052) (w 0x1da65bc80428ea7 0x1da3b9cb050085 0x30e4021407789ce 0x1df645880428ef7)) (q (w 0x10a31fc63f0085 0x2e0c02142ef85de 0x1e0e5a380428f03 0x10a3c5cc1f0085) (w 0x2a3c02146998d32 0x1e7665180428f2f 0x10a3d7c8c30085 0x8fc02147b19632)))))) (q (q (q (q (q (w 0x1ede5c78042847f 0x10a01ec03d0085 0x142402147bd9916 0x1f4664880428a13) (w 0x10a055c0ab0085 0x83402147d7914a 0x7be0f78042841b 0x10a3edc9fb0085)) (q (w 0x24bc02147df95fa 0x1f8e5dc80428fc3 0x1c205cc4e70171 0x139c48c407189ce) (w 0x1fd668580428fdf 0x10a245c48b0085 0x349c02147f99a3e 0x20062738b9e8ff7))) (q (q (w 0x38a405cd2b0085 0x17402140e389ce 0x205640f804280bb 0x10a3a6c74d0085) (w 0x31dc021481f974e 0x208e5ab80429043 0x10a267c4e7099d 0x7ac021483398ea)) (q (w 0x16962d2804283d7 0x10a41ac8bd0085 0x3d402142018402 0x1a36346804281eb) (w 0x10a41ecbef0085 0x13d402142218442 0x1e263c4804289eb 0x10a424cb4d0085)))) (q (q (q (w 0x69c02140898112 0x212e4478042834f 0x10a0d1c1a30085 0x21f402148519146) (w 0x95612a804290b3 0x10a131c2630085 0x20e4021417982f2 0x1f2e3e580429073)) (q (w 0x10a004c0090085 0x221402146458c8a 0x3b6076804290bf 0x10a435c89d0085) (w 0x96402141d183a2 0x40e081804284b3 0x10a2f5c5eb0085 0x139c06b46c38d86))) (q (q (w 0x21d6466804281af 0x10a109c2130085 0xdc02147438e86 0x4460888042806f) (w 0x10a010c0210085 0x6a402141d383a6 0x6960d280428353 0x10a3c2c7850085)) (q (w 0x3ac02141f983f2 0xb16162804281d7 0x10a214c4290085 0x324021487d9256) (w 0x2ee05d80428193 0x10a30dc61b0085 0x246c02141d783ae 0x29e27380a6910b))))) (q (q (q (q (w 0x10a1a0c3410085 0xca402143818702 0x9d613a80428653 0x10a151c2a30085) (w 0x103402141bf837e 0x10b62168042881b 0x10a26fc4df0085 0x26fc02144e78a26)) (q (w 0x10e2a980428a27 0x234a2a9c6d50e69 0x3400a800715ae 0x223e1b28c0a8dab) (w 0x8d244ac3f113ed 0x2f41fd825b07fa 0xff61ff8638817b 0xa6a1ffc8970ab1))) (q (q (w 0x17dc5f04639824a 0x227614087029137 0x337a451c90713d5 0x73c5c648a5858e) (w 0x7243b241cf935e 0x191a453c8bb174a 0xa2438046478b82 0x1c4c30a48b184b6)) (q (w 0xcc15548b38e0e 0x13ee27d80e28557 0x1c1c38983cb1219 0x22e61e685128797) (w 0x22f638387131219 0x139609184e51565 0xf6424c85510a7d 0x17e430c86350e3e)))) (q (q (q (w 0x13c4221847514b2 0x2ed43708471087a 0x1b04380804f003e 0x1c441a983690bc6) (w 0xe8200fc7050d7e 0xc34386801f17b6 0x1c5c34d82fd1a7a 0x22ec58e890d103a)) (q (w 0xe8c4af8a270772 0x139438182191182 0x210c42280e313b6 0x7e38e87070e26) (w 0x86445e88d10d35 0x1ec42183b90e06 0x1c1c51383a11566 0xcda027c8430e26))) (q (q (w 0x1fc2f3844d0bb2 0xa6446884430b82 0x178c38082870dc2 0x1afc388871705fe) (w 0x1382186c7090e0a 0x12f45e188db0462 0x354418684410712 0x10e409187030432)) (q (w 0x2114420801f0ca2 0x289c4af871d0a46 0x1c341a987130e0e 0x210c27d804f06ca) (w 0x13c45e869a809f 0xa4a027c8430772 0x8c638182190496 0xa1c37084431139)))))))) (q (q (q (q (q (q (q (w 0x22f434d883b0e02 0x1c4419b85e70b26 0xb541dc87050d7e 0x1c2417f8843009e) (w 0x1bac360430d803e 0x1c5c186870d0df2 0x1c4c3838a2709f6 0x211402782ed072a)) (q (w 0x6e44fc430d9086 0x181c5e184c1047e 0x13c1ca830d0882 0x21144af83b90766) (w 0x1c2438387131086 0xf2c027c4fb003e 0x1c4c08c80c318ca 0x13ec21a41198e0e))) (q (q (w 0x1a0405389f68373 0x1c1c38980e30a56 0x225c2aa40a796be 0x12d448882530b86) (w 0x8fe281850b0e3e 0x2bc06388770e19 0xee63a480aa861b 0x2fa43f9871f0b82)) (q (w 0x1674381830d020a 0xf341dd8967010a 0x46434d87070e26 0xbec5a98b59014e) (w 0xf2e38087070e26 0xb6c3868a610ffd 0x1fcc21a8b530812 0x244444885c10776)))) (q (q (q (w 0x46434d87070e26 0x10744fb88908933 0x167438184990e3e 0x1c0438387130796) (w 0x126613b80aa8797 0xf2e38c83cb1495 0x3d40848a2d0e3d 0xf241e2808516a6)) (q (w 0x1a6c3838713079a 0x3ca2a8c119014e 0x11ec41884e302ea 0x1c0c2a886151122) (w 0xf2c38087070e26 0x138c11086f28aa3 0x29c2a888fd08f6 0x102402e45518796))) (q (q (w 0x15441dd84350bb3 0x12140794551814e 0x18545ac863580de 0x1d265f4871e8de7) (w 0xf1421980f5061a 0x30c37983c912ce 0xf2c2a8859d0e06 0x46434d87070e26)) (q (w 0x7a061c701014e 0x7e38387130c2a 0x20ec34d430d8186 0xfaa1e5c7010232) (w 0x1a6c34083650df6 0x154605384090232 0xe2c08486150109 0x1c4c1e5870d0aa2))))) (q (q (q (q (w 0x28b408c869b0e0e 0x13a1e5c7010e06 0x29c2ec87a7077a 0xf2c421830d0186) (w 0x344c38f430d8186 0x13c21a43cb861a 0x1c7c20e83cb0242 0x10ea061c0c3061a)) (q (w 0xc36459859b009e 0x1c0c05385d90d6d 0x7c18681210246 0x13c21a81190d36) (w 0x2c42027c30d0242 0x2e3429e870d09e2 0x84444880010bee 0x1a0404288d10e3e))) (q (q (w 0x259c1e2843301ea 0xa1c37983c90776 0x1a6c3838713009e 0x29c061822d0232) (w 0xc3409187030242 0x12d42e68716809f 0x65c000816d0e1a 0x2ac37081b10e3e)) (q (w 0xbec14388e10b5a 0x14bc2c7824b03da 0x42442e88d11122 0x1a6c38387130d7e) (w 0x29c061822d0232 0xc3409187030e32 0xe2c027801f0a6e 0x4844fb8681010a)))) (q (q (q (w 0x3d608c801f061a 0xf9c04d8d6b0479 0x10cc17d8891128a 0x1c1c38980f516a6) (w 0x7c18681210232 0x13c38c8a4b014e 0x21141dd8890803f 0x3d64b38c4c809f)) (q (w 0x9c208cc013197d 0x4643bb8a7b1126 0x52c3c1850b108a 0x14cc340852d0a4e) (w 0x1ddc07682708243 0x149c0a588450232 0x48e29986810a5a 0x1e2c3be82390191))) (q (q (w 0x14b426481210246 0x1cc2064c5330d02 0x69c3c580ed04d6 0x14b4264814b0246) (w 0x14cc34080130a62 0x32a2090c0c9057a 0x13240d3878b0342 0x9c435188928247)) (q (w 0x48409188450232 0x52c29680c9057a 0x4865408a788193 0x233a091cb890071) (w 0x2e8a0a5c0050022 0x148c38a41a185ea 0x1c644518713103e 0x102c2078365155a)))))) (q (q (q (q (q (w 0x1c7438387131126 0x202c033850884e3 0x3c2033c6fd0822 0xd944b587130e0e) (w 0x22c4581870281e3 0x8440548c31023a 0x1c7c19d8861017e 0x1c3c00f84070cf2)) (q (w 0x3c42f487090692 0xfac4b582d307e2 0xd9438387bd0be2 0x10440f087830a06) (w 0x3c6389844900ce 0x1014588824112d5 0xd941dd895f0676 0x1e0a08ec6e30822))) (q (q (w 0x1c4c033841109ea 0x1b0461980f08483 0x25ac56b8781103e 0x7841b287070a12) (w 0xc3638980670822 0x17f406d87f30749 0x1dcc3c083a30862 0xcec18680af01be)) (q (w 0xfc4389806706ca 0x1ec08243a58cca 0x103c30289570b26 0x47438783a50862) (w 0x1dcc34d87810746 0xd9438380df01b6 0x36e1f8871300ce 0x94237827101e1)))) (q (q (q (w 0x1c4c28487bd12aa 0xc3419d84070e1e 0x3c2138c3650cca 0x1b041438c330296) (w 0xd94284896b04e2 0x1c4c033841103c2 0x2bc06d40f18cca 0x2a9206dc24101e2)) (q (w 0x3c621783d30bee 0x52e14085010e05 0x1c7c52082310ad1 0x4143f985c10296) (w 0x254078870f0776 0x112417683a100f6 0x2c44184830f0e12 0x205406d82c7059a))) (q (q (w 0x19e43c083eb015e 0xd9448f869b155e 0x1104475832c81e3 0x17f44c68c5a8297) (w 0x4241a387f30e32 0x52c22483150e12 0x221440a80db00f6 0x1a6c55786790746)) (q (w 0x257c3878365123e 0x1e04383871301e2 0x8c64a0870881e3 0x3c41d0896105aa) (w 0x205417e891f0d36 0x3c61b283eb015e 0x2b5c1a3848f0e31 0x1fd418784a10e1e))))) (q (q (q (q (w 0xb8c17687090892 0x1c4c38383a112c2 0x1e0440a80db06ca 0x1c1c1c4814e8483) (w 0x1e044aa88150e26 0x961b28241004a 0x23ac588889b1149 0x1c3c01284490296)) (q (w 0x25404c83e9003e 0x22143c080f10482 0x961b280db000e 0xe0c16983090461) (w 0x10a427e82d505ea 0x194035869b0742 0xfc01286c101aa 0x20541f582fd015e))) (q (q (w 0x961b287130e0e 0x1c1c3898045149d 0x4e2078c709004a 0x142409b807b012e) (w 0x164c06d83e5062e 0x11438784310c0a 0xfc41d187070e26 0x4e644280f1004a)) (q (w 0x41c09b80d50d35 0x4e42b880af104a 0x164c06d86c7110a 0x11438784310c0a) (w 0xfc41d187070e26 0x24f2078c0f1004a 0xd942d9844916f6 0x3c4214878101b6)))) (q (q (q (w 0x101c42a8bcc8273 0x162c44b8b0b0e3e 0x19e425689bb0966 0x20e401e87010d36) (w 0x1943608c3301b2 0x1e0401283f107ca 0xea4384842900f6 0x3c409c80db0882)) (q (w 0xb542e840d986ca 0x4e4362870900f6 0x4dc04b869b05fa 0x3642b8831b01b6) (w 0x36607887810852 0x1a6c38c811115dd 0x190c2c989bb068e 0x1ec1f885571532))) (q (q (w 0x1c3c09c87090852 0x2b1c33c825b12ea 0x112417088930e3e 0x1c4c07886c501b6) (w 0x1c0a088c707004a 0x56c34d82850a72 0x13f40d281d90e3a 0x1c0412d81110a06)) (q (w 0x119c21483f106ca 0x25d43878ac70cf2 0x112417088930e3e 0x1c4c07886c501b6) (w 0x9606c8707004a 0x285c06dc2fd0ba1 0xa24266869b0d82 0x1e041b280d9004a))))))) (q (q (q (q (q (q (w 0x10a403d86c505aa 0x9609c870901e2 0x12ec07c812105a5 0x1c0a06cc4411526) (w 0x1c1c119812503fe 0x9408080850e26 0x1c3c380801f0cf2 0x2e3407140f18692)) (q (w 0x1a0207cc0610e32 0x1c1c29580e315ae 0x13ec43c41118e26 0x1c6450280f88243) (w 0x4845af80e30222 0x263a090c28701f3 0x17f432e871f14c6 0xe8c5af883b0fe6))) (q (q (w 0x1a6c08884fb0e1e 0x20b2090c1210e02 0x13ec3878b5f1652 0x13a4090870d0222) (w 0x3e607c828b01c6 0x20c44eb81fd00a9 0x3ca088c1cd0396 0x85c14941218b52)) (q (w 0x20ac4a98754824b 0x52e0cc81828273 0x53e46e83cd1935 0x53c3e685270e25) (w 0x66656687c2829f 0x53c3da8c7917e9 0x72e2988712829f 0x6620a7c283029d)))) (q (q (q (w 0x51c22984510396 0x10244404147829e 0x31c2a7414f90fe 0xfc07b41998ffe) (w 0x222404f4035806a 0x20ac390403f80d2 0x142c031409f8272 0x4e600b829481ef)) (q (w 0x742118c810609 0xfc1cb80690576 0x72e01f8399067e 0x72c19f801d00a5) (w 0x1bda029c03f0732 0x231401f80530732 0xfe01f839900a6 0x10ec21c897516d5))) (q (q (w 0xaec04e811b194e 0x25da029c14700d2 0x14a08dc03f072e 0x14e01f811b1112) (w 0x27208dc3e117e1 0xec640409d9112 0xe5c1cc833f05a2 0xfc03482bb0132)) (q (w 0x1b020e5c069013a 0x1a404c83991302 0x1a40e5809d007e 0x72e4698c6a813b) (w 0xdb20e6c2bb05a1 0x20ca0ecc2cd0612 0xdc409f813d0282 0x1a415d83150632))))) (q (q (q (q (w 0xfc04e80930122 0x1524421413f828e 0x844128810283ff 0x1c3c33c870107f2) (w 0x14cc4458bd503fe 0xa14144810d006a 0xdb4190837f06fa 0x1a04029807306e2)) (q (w 0x27404981d90236 0xd609f8069007e 0xc5c03485330d81 0x24c3408091006a) (w 0xcf201ac03f013a 0x224201fc03f022a 0xd401f405389ba 0xe6a01fc5db006b))) (q (q (w 0xdbc02e4069806a 0x246243885680e7 0xb4a049c14702ed 0x51c39f409d828e) (w 0x4360a3880c8207 0x224a08ac1470971 0x51c165411b828e 0x5de0a3895e827f)) (q (w 0x259a0ecc14713e9 0x51c30341ff828e 0x8ce0a3867c8463 0x27a2120c14715ad) (w 0x51c4c64271828e 0xb4e0a386ca8597 0x193a171c147158d 0x51c1e342f5828e)))) (q (q (q (w 0xc360a386d8860b 0x29b218dc14716b1 0x51c07d4321828e 0xcb60a3892881f7) (w 0x1422101c1470405 0x51c106433b828e 0xdbe0a385ec841b 0x1b5a1b8c14708f1)) (q (w 0x51c69e437d828e 0xe0e0a38d3e86ff 0x207a0f3c14703cd 0x51c4ba4397828e) (w 0xe960a385888733 0x7aa1e2c1471065 0x51c13d41eb828e 0xf1e0a3868c84f7))) (q (q (w 0x14721e4c1470b39 0x51c32043cb828e 0xf960a38aec87c3 0x188a1f4c1470b2d) (w 0x51c0d1440b828e 0x103e0a388508347 0x232a085c1470215 0x51c131441d828e)) (q (w 0x108e0a385be84c7 0x1572219c1470ddd 0x51c2af4451828e 0x260a3800888a7) (w 0x1b0a076c14701d9 0x51c06b446f828e 0x11e60a3874281af 0x1520e9c14703a5)))))) (q (q (q (q (q (w 0x51c4834055828e 0x123e0a3861a890f 0x24c213ac14704e9 0x51c19444a1828e) (w 0xd060a383408653 0x10b21c0c1470701 0x51c0df442d828e 0x10360a3840c837f)) (q (w 0x139a05fc147017d 0x51c15144b9828e 0x13160a384c48547 0x1392264c1470da9) (w 0x51c07a44dd828e 0x19e0a3806681eb 0x11208ec1470239 0x51c06c4045828e))) (q (q (w 0x4460a3811081b3 0x1c120a3c5330d01 0xa0439e82990412 0x42424f817f0e46) (w 0x203c49b857b0b82 0xad415885ab0b5e 0x826107870482ff 0x82446882070e09)) (q (w 0x22ea103c2810e7a 0x81c0d94209910a 0x5fe0bf88470e46 0x1dd432b83c319cd) (w 0x1ec04087570ece 0x42419b85310a4e 0x186430b85930bca 0xabc299875b0562)))) (q (q (q (w 0x7360e685b2840f 0x83e14380130e45 0x1c8c144817f0d41 0x5fe10780390026) (w 0x2d54157c2410399 0x110456a847889cb 0x2741c3842c89cf 0x11043268a930f06)) (q (w 0x13d61fb886e885b 0x149c2208b8d0ee9 0x83c0bf876b0a5a 0x83e286809c82ff) (w 0x5fe0bf85310ecd 0x1cf414484250d41 0xe5423587ae8a03 0x68c20784d90906))) (q (q (w 0x11ae13582690472 0x1b9a284c1610711 0xd2c3b745018a02 0xa04280434b82fe) (w 0x14766a0876a8a03 0x1d6c29cc3bb0399 0x140409c85330226 0x1d922a7c34b0eae)) (q (w 0x4042a745518882 0x5fc1a8876e8a9f 0x153e2a7876102ff 0x1d9422082070a39) (w 0x4e429685330eb6 0x1c8c37382b50562 0x1a841a587570a02 0x112c2f442078a9e))))) (q (q (q (q (w 0xac61b28315065a 0xad643a836b1279 0x19a1a5c9a712d5 0x27da225c441050e) (w 0xeec0e6850180ba 0x14b4299875b0a3b 0x14c43b385270eea 0x6fa2a7c17f0ec2)) (q (w 0x290c362828705c2 0x5fc3b083bb0a9e 0x14cc3b387750eb6 0x81c298852d0a4e) (w 0xa8a0bfc705055a 0x902103c6af09ce 0xa8e28581f9159e 0x2072156c3a309e9))) (q (q (w 0x23ac18e43838706 0x7dc12184551786 0x5cc27c848d0f6e 0x2ed400380050cb2) (w 0x1dea0fbc3890882 0x66c0c542438882 0x2f0c21c818909c2 0x1742f5809d061a)) (q (w 0x7dc121836d1176 0x2ed4005865902e6 0x58c00280070882 0x187404e41898712) (w 0x120442f850d0a82 0x5cc22081890052 0x6261c4800b0cb2 0x11e40c5c05d0869)))) (q (q (q (w 0x7244108bc31176 0x2e741c482870386 0xc720cdc1890882 0x90c1b641f7867e) (w 0x2f0c0fb800d0f6e 0xa1c0e181c90fbe 0x6242208b9d0712 0x2f5c11841898336)) (q (w 0x341b687b718f6 0xbdc170831d0d2e 0x1f7c2a5809d05ba 0xadc2208bc308f2) (w 0x11e421a419b8312 0x62415b8bc303ef 0x66e220819b0cca 0x19942ad805d0d2d))) (q (q (w 0x1dec04e431d886a 0x11e4220831d05ba 0xc760c482b70982 0x10d427ac39518ad) (w 0x180c31584d1058e 0x11040c482b7063a 0xb74185809c8a9f 0x14fc368455b856e)) (q (w 0x16343f986310b82 0x11d44ea829b0212 0xa2c0618cb50432 0x21341d1827d16e2) (w 0x115c125823b053a 0x24cc21c848d0a06 0x15a42ff8435033a 0x18ac268854f0d92))))))))) (q (q (q (q (q (q (q (q (w 0x180c35c80410ab6 0x62415b8441063a 0x1504177419d8336 0x13d427c823113ee) (w 0x10d40ce81890882 0x18ac26882c704fb 0x62415b84410ab6 0xa2e220877b0d72)) (q (w 0xadc04e832f04f9 0x9f6121828b0312 0x138c0b781b71599 0xb1c55082f70ea6) (w 0x12940ce81890882 0xe9a0b7c19b0516 0x10e408789d5010a 0x51428f89df079a))) (q (q (w 0x5440e2803902ca 0xbac197819d02f6 0x11041738697013a 0xadc0b7827d067a) (w 0x66c14584a50312 0x120c28f41b78486 0x7ac2484145828a 0x6dc34b846d028a)) (q (w 0x27413e8ad505ce 0xa2c0cf824302de 0x62415b819b033a 0x1f405941458882) (w 0x17415140b382fe 0x626402810682df 0x3820cdc30f0139 0x23ba070c3ed16da)))) (q (q (q (w 0x14341e8419d809a 0x122c3c787ae833f 0xa6448e8652836f 0x197430285c9136a) (w 0x21644a88176838b 0x271423c424386ca 0x9f622088ab0852 0x22ac04e8479176d)) (q (w 0x21bc1fb8c9e8517 0x1ae417e88af18a6 0xa760a2830d097a 0x3352177c5410051) (w 0xa7425d85690476 0xd9403982ef061a 0x19641d08bc306a6 0xe8c37884791176))) (q (q (w 0xbb45da83ab0bd6 0x22ac00280071556 0x57c1b740058882 0x11a442a8c551132) (w 0xb1c2fa8c5480e7 0xdbc23f8c1682bf 0x77c039883d02be 0xda43e5848d0742)) (q (w 0xc2c18984df0266 0xb1c5e184c10d72 0x18cc13e828b028a 0x1ce00284411156) (w 0x341b482c50461 0xd741ce415f8882 0x9f645584790516 0xa2e25e8145182d))))) (q (q (q (q (w 0x4cc02086b91676 0x2f0c00288ab02be 0x129a020c44104fa 0x248c18988bb0516) (w 0x1f220afc44104fa 0x77c0e181650286 0x1f2c0eb848d107a 0x1040af813306d2)) (q (w 0x9f45e180051156 0x1042020c0730882 0x22ac01e833b0106 0x1413e8bc30082) (w 0x14cc38c403d8882 0x1ce1e1866a8083 0x14c43b980250061 0xe22041c52f0a52))) (q (q (w 0x16002802305da 0x9b43a787290309 0x3322011c24b04ce 0x19ac38c80230156) (w 0x17404c86b5012a 0x8e176801d067e 0xafc32e837307b1 0x1eec2eb834307ee)) (q (w 0x332c19b89f705b2 0x1fcc45b88690bfa 0x1f9c393858b0b1e 0x1e1c02e82ff0046) (w 0x1ec00e8099067e 0x11643d6838b0f8e 0x143ee82ed0032 0x20bc437401982fe)))) (q (q (q (w 0xe8c3d6850b14b2 0x2aac15687e71996 0xbb400c83a106a6 0x143ee87ad05fe) (w 0x332a00ec33500ba 0x743dd80238776 0x1ad200ec0191556 0x35d43a7415f8512)) (q (w 0x332c1e182810cd6 0x1e1c45d804d0d6a 0x1c6400c8aab003a 0x1d3c6ba86b48033) (w 0x19ac5d48281006e 0x274200ec7190786 0x37c2e9404d85ce 0x339443a416581ba))) (q (q (w 0x13b427e41d79106 0x56c12d8a990a06 0x38419683f10fce 0x256c1d18241061e) (w 0x3400a81d7073a 0x1cd4036806b00ca 0x32c34787bb01ba 0x21d2035c0d50d6a)) (q (w 0x1ac3cd86890a56 0x1f54224808280d7 0x1c62041c00d000e 0x56e06a86b50102) (w 0x10c41f883a5199d 0x56c08287f30bfa 0xe8c04189c90f0e 0xe841ce895b05aa)))))) (q (q (q (q (q (w 0x32c0368065015e 0x10bc03580d50d6a 0x1eec4d28cca80d7 0x612035c06d00d6) (w 0xa0c041c74f0aa6 0x219c3f2415b8d6a 0x17044f6867f0f36 0x1b6c2dc88130af6)) (q (w 0x56c33582830e9e 0x1ad40368065015e 0x76c065868f01aa 0x56e38c80dd0e6a) (w 0x21d464682730469 0x1a3c39a86b5015e 0x32c06a80dd0aa6 0x1cc1ce41d78072))) (q (q (w 0x14ac672879b00d6 0x1ae0eb806d00ca 0x96c3f3884b1995 0xa0c01c8c8d0f52) (w 0x1cd435a852d10ea 0x32c0f2868f01ba 0x10a2039c71901aa 0x14cc665879b0786)) (q (w 0x56c38c80830cd6 0x194057807300d6 0x32c0f286b501ba 0x132418f406581aa) (w 0x19c2b8896b0882 0x14b4665879b06d6 0x19400687190a66 0x1ce296871880d7)))) (q (q (q (w 0x1322035c06b03c9 0x14cc3cd888f12d6 0x123422087191996 0x1c039856d06d6) (w 0x794032800d002a 0xe34347406580d6 0x25c01e406b8d6a 0x1cd436f87f680e7)) (q (w 0x25e047839c8107 0xa065c17f0301 0x5fc2b9400382fe 0x3760bf85d481ab) (w 0x2d120adc17f1521 0x5fc0aa418182fe 0x2c60bf80b082ab 0x21a0ebc17f0b95))) (q (q (w 0x5fc221408782fe 0x3be0bf80ee83b7 0x4ea0efc17f0899 0x5fc007413b82fe) (w 0x5fe0bf8392801f 0x732020c0410f35 0x643748787003a 0x1040f283d5085e)) (q (w 0x59419d4019850e 0xfac03d899c8083 0x1e041d183650676 0x294074843084cf) (w 0x16343f985810bfa 0x8540408185161e 0x2544b08b36814b 0x34434780a50cd6))))) (q (q (q (q (w 0xa043a78267015e 0x1c643c083a30f76 0x2cda074c15f06ca 0x5942e983ef062e) (w 0x1941b287bb01d2 0xb542e8878681d3 0x1141cc839b0bd2 0x1dc41f783eb05fa)) (q (w 0x1e020afc36501d2 0x3a40af81650046 0xe040f2415f80f6 0x247c2e9896b008a) (w 0x57c35a809901a6 0x3a403283650ee2 0xbb412184488133 0x10a41d0811d008a))) (q (q (w 0xd9407480990082 0x8c0c580418ee2 0x1f9c489868e8133 0x76407b831b0a06) (w 0x2640e689451996 0x1eb4140874f0ee2 0x332a011c0230082 0x1eec02087ad0032)) (q (w 0x23c401c40198046 0x6644480188047 0x73400c801d1995 0x2dd200cc28703ca) (w 0x643c38ccb0a02 0x40433d40198082 0x10615283e8803b 0xc204cc2dd0ded)))) (q (q (q (w 0x2641cc40d38a56 0x167c4488d210022 0xe64496856f0092 0x26618b80110b3e) (w 0x207418b8b5f0ae1 0x14c1f740e9862e 0x17dc4c74053862e 0x274387832f13b6)) (q (w 0x14c19c82dd0a66 0x3a434080990022 0xc5c1f783ed06f6 0x19c4484053904a) (w 0x3024678409996be 0x2db4029813700a6 0x4761b283ea81d3 0x9320afc7cb00cd))) (q (q (w 0x26ba0b2c4bd0c4a 0x3bc32e424d8222 0x20d40bc83ac84cf 0x9f622087b684e7) (w 0x11ca143ca6b08a9 0x4dc09982b70386 0x70c59681928387 0x64e09982b9026e)) (q (w 0x70e11a88710c79 0x4cc15b813711bd 0x1dda099cc6b0326 0x14bc2918863098e) (w 0x64e2e782bb0582 0xbc20a7c14f121d 0x49211ac8810826 0x5fa092c93510a6))))))) (q (q (q (q (q (q (w 0x1bc0794087810e 0x1812145c7190ad6 0xed4075429d83b6 0xe2c2d0857481d7) (w 0x110456642ad8586 0xafe170809c8577 0xb0609b81350c7d 0x272161c3dd0481)) (q (w 0x7e2162c8ab12b6 0x143427e42d98786 0xfc4a242ed86ba 0xbbe0478358807f) (w 0x17fa178c1410581 0x20c42da42f78982 0x35941e18227039a 0xc1a186c7d30cda))) (q (q (w 0x4da001c0030bba 0xcac2ff408f811e 0xfc4594881d1462 0x4243f985fd0862) (w 0x18401b86b30102 0x73415783a30eca 0xc3433487170eda 0x300c33687d30506)) (q (w 0x74c1648396860f 0xc1c6b2430d8482 0x20d4240811a861f 0x9843fe431783f2) (w 0xc761b088488637 0x1ee2107c30b041d 0x106c32e4307860e 0x35606a85a2863f)))) (q (q (q (w 0x12c2196c8090f45 0xd6600a82b90266 0x4b6096812b035d 0x1c0433c83f90761) (w 0xc42998bd50e1e 0xd86299870e835f 0x3c604680f10e11 0xd0425083bd024d)) (q (w 0xdae4218707003e 0xdac4568be9193d 0x46465f80c70202 0xd021b5c75f01c6) (w 0xdac6294341877a 0x23401e803086d7 0xe0c168436f80f6 0xe06081843485a3))) (q (q (w 0x2e921b5c36b110d 0x1a9c4ee43838262 0xcfc0e08b34871b 0x210c0e682e709ce) (w 0xdac4108101051a 0x19d404741c181c6 0x1d942f18353137a 0x1bdc19f88a505fa)) (q (w 0x7340808993103a 0x14845fd408f85ce 0x33921b5c1c10fde 0xe4e0e08521104e) (w 0x1c42d08b1d00c1 0x148405c81cd05ce 0x1c61b581c10726 0xbe617c81c11995))))) (q (q (q (q (w 0x7321b5c4b30a95 0xd44665404d809a 0x262c1494393915e 0x1fcc64f832b0b82) (w 0x20ec51a881d1a8e 0xe4c44f81770432 0x7344e882bd0882 0x314c4218cbf13b6)) (q (w 0x1c617c80710382 0x22b20e0c5250061 0x1e4c3f7407180e2 0x3bc00742f98a42) (w 0xd0c10d8577001f 0x36611a80d881df 0x3643ce842d1085 0x36617c80710202))) (q (q (w 0x11e40e08633072d 0x11040808235138a 0x1a64118439380e2 0xe4c0e0844106ca) (w 0x36417c80710d9a 0x706033884281b3 0x1de206cc0d9115d 0x305c3ac8071085a)) (q (w 0x2e206cc2f901b2 0x2e606c8071167e 0x7a428382b51249 0x14c05c84410fbe) (w 0x1c406c8335062a 0x1a5405a81248173 0x225c5a4873b0e3e 0x101c04f82970b86)))) (q (q (q (w 0x1c7206cc3f10812 0x3640dc41258a5a 0x2e603880b9024a 0x110420389c503ed) (w 0x2e422081c081b3 0x43205cc8ad00e2 0x184c48241259652 0x11c417e8151093e)) (q (w 0x54616e847d167a 0x6e63f881190e39 0x2d405281250cdd 0x2960e683a30eee) (w 0xf0430285c90da1 0x1ddc1f882e30862 0x29442141258746 0x8242fd40a58e3a))) (q (q (w 0x70602984130df2 0x47405782370209 0x7043f68253024a 0x7341b289bd00f6) (w 0x294349871d1086 0x38c39c87bf0372 0x4dc20840a580e2 0x149c0124105826a)) (q (w 0x8d43ce41259086 0x70601288428373 0x144421141e98232 0x92c12885670cf2) (w 0x2724444813683ef 0x38c09280a48413 0xe5a052c8ad00e2 0x1162018405008a)))))) (q (q (q (q (q (w 0x1dfc03880e303d1 0x1141bf88148463 0x6e44218237839a 0x294038810101c6) (w 0x12cc43240718462 0x8c61678254814b 0x1cca12ac01f0e1d 0xb6c1be4297955a)) (q (w 0xad622486331a52 0x1c3438b83df0e11 0xa5e25d8296859f 0x4d4288823d06f9) (w 0x90a09ac48d09f2 0xbc001423d880e 0xe0458337064a 0x1c32017c0711089))) (q (q (w 0x250c04e40718c8a 0xfdc4d94243821a 0xcf4185811485f3 0x9344798830822b) (w 0x26bc2fb84bd0482 0x14ac0188561093a 0x6f40ea424d805e 0xc9624e89af11b6)) (q (w 0xbc12680611776 0x27c4548686849b 0x12fc1f2437d91c6 0x24c23c862b13be) (w 0x11ec0218441107a 0x10cc004437f8ac2 0x298c19281750342 0x20d42b0849d135e)))) (q (q (q (w 0x12e2004c47b0f5e 0x27c1ff406f80de 0xa6407f85c311c6 0x183c2a3821103f6) (w 0xdf401c409f8a1e 0x9fc02a807909de 0x6ac24e8129013e 0xb342fb84b30666)) (q (w 0x11ec004837f11f6 0x151a03cc06f0746 0xa3204fc50f0446 0x1e404f805509de) (w 0x11ec080849d17ee 0x1e6126802f0012 0x76a07fc5170139 0x305a094c5b1025a))) (q (q (w 0x5fc218407980f2 0x5fe02e82d8825b 0x138c25e8485037d 0x9040fc41a189c2) (w 0x1e464b41fb85ee 0x8ca126c079141e 0x2ba2119c0d7077e 0xb4c18b427f877e)) (q (w 0x2c442fb4235846a 0xb241df839685b3 0x268c08342f7858e 0x142c1698582864b) (w 0xea42a2433386ca 0xdf61b2850b05a6 0x1845dd81bd135d 0x6f623d828d10aa))))) (q (q (q (q (w 0x140c052c0a51875 0x275c08882530422 0x44607c871f1062 0x4040de828d0a5a) (w 0x26a0decbe3005e 0x544558d3b0786 0x111404c43938016 0x2f820dec24d037a)) (q (w 0x4da0dec1bd0a5a 0x27941c3870b0e36 0xe1e1ad80e5073a 0x161c1d2c4810139) (w 0xb640e94387870e 0xb6617b83651042 0x140c581820500d5 0x1bac0d283f1081a))) (q (q (w 0x1b1403d813708ce 0x11041b284290f02 0x8d43f3825300ca 0x25ac057818480cb) (w 0xf0c120866b00d7 0xd943f3825300ca 0x1961a38101046a 0x8144b5857d1ac1)) (q (w 0x155443283970c86 0x119c0d285030a1a 0x94c1b284290d8a 0x904035865a830b) (w 0x94c4e181850786 0xb644cc80650f1a 0x9403382350882 0x934410810106ca)))) (q (q (q (w 0x20b2032c02f037a 0x19603280310a66 0x1dfa035c0251121 0x32244f841a58232) (w 0x81638687010e2e 0xb660718145034a 0xb6407181a50381 0xfec27683fc834b)) (q (w 0x40c08b41c194aa 0x70416cc71f054a 0x1c1c27d839d06a6 0xc405386790e1a) (w 0xb620e0c7010a56 0x21cc45b889714ae 0x70403d84150b16 0x19e429580310d7a))) (q (q (w 0x13ec383870d0e02 0x7060d2852d014e 0x70429985010061 0x7040a28205034a) (w 0xd94521830c8383 0x5ec1b58554840b 0x3c40148a3b0a06 0x2d46ac825b0882)) (q (w 0x299c2c5889710e6 0x125a078c7010cf2 0xca43ed83cd0a86 0x14cc06180f10e3e) (w 0x53c01c82050062 0x7040d281010506 0x155a078c52d0187 0x9e412d84ed112a)))))))) (q (q (q (q (q (q (q (w 0x287438f80a70cf2 0x162c44b852b0062 0x1c0433c80b5020e 0x30c07880a70e12) (w 0x4c60b80c3834a 0x2ac0d3893881e3 0x2fca0a7c50b03a2 0xc2078c0f10186)) (q (w 0x9dc10641a58a66 0x30c078883e8383 0xcdc08d8abc8187 0xafa078c2d505c2) (w 0x46e1ce839f06b6 0xe0a0b0c16107c9 0x20ec32941d1826e 0xc40e683c30f8a))) (q (q (w 0xaaa106c08d0102 0x9be113826f023e 0x14b407c81cd01a5 0x74213cc0c304ef) (w 0xbf401c894716d2 0xd4c1b485e31912 0xf44de870d0e2e 0x1ec42182e7004a)) (q (w 0x1c0438382790186 0xa0c2a8808e857f 0xa444f8408f885e 0x23c45782d10e2e) (w 0xafc42180250e1a 0x1c0438382790186 0x95612a8678811f 0xdc421f80af0649)))) (q (q (q (w 0xf3c12583090fbe 0x1bd415581910816 0x9bc08f81430906 0xa0c02987010e0e) (w 0x30c13c808f044e 0x38418483c6823f 0x26c455483f10e3e 0x19e41c780530e0e)) (q (w 0x1c3c44f8d6e8287 0x299c3f985fd0286 0x30c056811f0cf2 0x21411380310e02) (w 0x2b613c808f0202 0xe4438f81c1035d 0x2b438684ff0e1e 0x4040188085044e))) (q (q (w 0x23c380870704f2 0xeec5aa8a82815b 0x30c05681cd055e 0x263a056c08f0e0e) (w 0x47e0478033135e 0x38418a843f0841 0x1c3c1e482fb0732 0x14c1418039023e)) (q (w 0x23c38380c30202 0xfc424c40e1815a 0xe441d881af0e3e 0x1c340188701085e) (w 0x1c7c2478328823f 0x51433c8717017a 0x225c08f870f0792 0x1ffc2c58873116e))))) (q (q (q (q (w 0x1c1c13c80e10e1a 0x2f6056808f0e02 0x14d43f985fd0259 0xeec386870f0ffe) (w 0xe2c0e680250746 0x23c29b80ad017a 0x30c22c87110e02 0x267408e408f84f2)) (q (w 0x7341d180530412 0x22bc1b289bd00f6 0x210c03380ad846e 0x9e406181010372) (w 0x3862938c1c817b 0xbf424f82831215 0x1bfc2c5881d126e 0x38445784dd077a))) (q (q (w 0x13421e84411aca 0x149c62981190eee 0x210c0e6808f0202 0x1360618279017a) (w 0xd2a05ec533011d 0xf0c45d89bd0cea 0xc40e682af06ca 0x30c0808821017a)) (q (w 0x23a05ec04d04f2 0xc0404340e1834a 0x31c1a988b70be6 0xc1c331864b0b16) (w 0x20410687c5137a 0x23c13c807b06de 0x7341e183bb017a 0x21e06180e1009a)))) (q (q (q (w 0x1ecc4d681d70c11 0x742063c7a50f5a 0xd4c33a82b300b2 0x19741f981990f9e) (w 0xbf401d8307018e 0xfc440e8b1d029e 0x1fcc49b85fd0862 0x116404381090b16)) (q (w 0xe8c1c580bd04f2 0x2d5419181cd0776 0x1341c982af067e 0x30c07082e70202) (w 0x27f410589048077 0x16618382830072 0x162043c2830aa1 0x162c2c788730b5a))) (q (q (w 0xeec01d87a31076 0x21c04780bd039a 0x30c13c804d01c2 0xfc40a7873a8077) (w 0x1fcc2fe84310cba 0x1cac3968653109e 0xe8c1dd83c30076 0x13405e80e1039a)) (q (w 0xee0618279011e 0x13601a8b8b0919 0x35c24384cf1035 0xc5459f8b3d08a6) (w 0x1840e740598ac2 0x23e2b084e4810f 0x4e205ec30f0f71 0x31e54180c38076)))))) (q (q (q (q (q (w 0x30c04c84b70e19 0xec22480bd0506 0x211401981a08133 0x30c5af87070067) (w 0x224404c803b018e 0xec0a640998076 0x26604c80bd8e02 0xb6c08680690485)) (q (w 0x9940184069813a 0x264046829b0c72 0x35e01d8b5e818f 0xec06b80c300d5) (w 0x46627f884481c3 0x269445b882902d1 0x2114027858b04ea 0x19e408c80851076))) (q (q (w 0x31c383801f0e1a 0x2f404c810100f6 0x31e070803b01ae 0x140c12d83fb0aad) (w 0xfc13a806302d2 0x2114448804f112e 0x1c3433c84150b16 0x31c0618707003e)) (q (w 0x26401d80d701c2 0x13c0c54063817a 0x38406b80bd9122 0x18e04c803b00c6) (w 0x35c01d80c30065 0x224403183350e5e 0x441ac40338076 0xec05e40638016)))) (q (q (q (w 0x35c01980e10132 0x18e15e80628067 0xec04c8139003d 0xfec2dd89f0818f) (w 0x361c13a867902d2 0x79414a87d3009e 0x2645af88450272 0x31c00e80330076)) (q (w 0x96c0b4401d81c2 0x150c42287a9054a 0xe406187010cf2 0x74019803b0506) (w 0x4e4383401d818e 0x2e0400ec03b003a 0xd9c04b4033850a 0x26622e81b28077))) (q (q (w 0x30e29980510ae9 0x31e3be82e50b49 0xcc00e80130d39 0x127402a4033850a) (w 0x21c23d822101af 0x38611e8b26810f 0x466142801d14bd 0xe208fc01d0225)) (q (w 0x6b40ea412d82c6 0x5360d6828c8287 0xe20a7c1c70071 0x12c01c41638392) (w 0x64625580388097 0x1aba0ccc1ad143d 0x6b457341a1835a 0x6be0d68b9c834b))))) (q (q (q (q (w 0x22620d9cc350071 0x1f8c01c41b9835a 0x71e4c280388383 0xe20e4c1ad1719) (w 0x6b437b418d831a 0x7560d68764839f 0x24820d4c1ad0351 0xaa401c41d7835a)) (q (w 0x826147803883cb 0x1542105c5070071 0x112c01c420d835a 0x81e0d682068443) (w 0x9fa113c1ad0575 0x44401c41ad835a 0x120407f85488073 0xcc00e84ae81ff))) (q (q (w 0x47c29c888c8067 0xa1400e80330232 0x1a9400e8c5c8067 0xd52019c01d0066) (w 0xca088c285003a 0x24540434033850a 0x47c08880330272 0x59c00ec01d095e)) (q (w 0x21e00e80568067 0x4460fd837d00b9 0x3a208cc01d0299 0x3a618a896f14b6) (w 0x9040df80690c69 0x3ae410801d01d6 0x138208fc2e9027d 0x4fe25e830b038e)))) (q (q (q (w 0xe72091c4bf0245 0xd6c2588925124e 0xcd402983150412 0xbf4259857e838f) (w 0x10720fdc4b10952 0x1b7462883030592 0x6ec07e420982ca 0xcd4397853b0216)) (q (w 0x42e28a869c81fb 0x7409c80b90225 0xf403981a88173 0x512039c441000a) (w 0x3fc2a640d981b2 0x1d444ef40ff860a 0x9041c341a98906 0x8de1fb8b088377))) (q (q (w 0x20c4571822300a9 0x5b202ac561060a 0xd8c42442438966 0xa4107885e84b7) (w 0x7ac0c8809c841f 0x2574026803d04b6 0x3a40e0820b031a 0x51a026c44115b2)) (q (w 0x20843ed804d041a 0x64609c852d0172 0x4e42968221028d 0x64400e805700f2) (w 0x4e4296849318b2 0x1e4212808680f3 0x14b42498c590322 0x1cc0a340798272))))))) (w 0x1cc28a807880e7 0x1ce09c852d00f2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7084261361771176714298),(1,454634856302950227096738079994153219055634),(2,1058472920454586482),(4,9335174030110903238770),(7,123323420671525002857250841),(9,16173719607),(11,15435522103),(12,1080982120619196528),(14,1581242),(15,15100780598),(16,8670956108524597166144),(17,118211392626734),(18,120410952581174),(19,136904701403248),(20,1121530463406276722),(23,136352328269855),(24,14362820694),(25,131956429242432),(26,14161666199),(27,8523418197380618772594),(28,5111783787106088611704763912208430),(29,986407080079597715),(30,1058472920454709362),(31,1013428677844263113),(32,76473745654659724246352066),(33,1121525515335147634),(34,69823768112993932739625074),(35,1008925627905581208),(37,113809051181102),(38,5111783786804005253249327455682606),(39,15436882137),(40,119307682406455),(41,14698537099),(42,9187564043224837619865),(43,1080987069697228864),(44,623997044324491785664011559027),(46,995415378846400626),(48,15705333875),(49,1925315),(50,571996005596667457995060813855),(51,1017933926738903154),(52,7933054828629255012505),(53,126458534969398),(55,1121528813870317682),(56,539779640266583290725448204319),(57,1080993118219092023),(58,9335020892325443477618),(59,121510196109427),(65,4868318102953192130084776423186457),(66,117658348617751),(68,8855450586803382140958),(71,1121528813870309583),(72,9187564034427402395801),(73,1085496717980836020),(75,972895731106128019),(76,166033303068719),(78,116561924391106),(79,1121523862712033394),(82,5050916748230161388527877007835192),(83,123705595158582),(85,1139547609687883890),(86,5030609578618385016248144520691743),(88,15089589791726120427526),(89,15089589791725851959306),(92,136355213951031),(93,69823841890960828628459634),(94,1035951623984758898),(95,1121520015965175968),(97,107213054500919),(99,9335174021861546033266),(100,139104395567159),(101,264949393471234821048244518918),(102,562985689629827094),(103,176477723418653),(105,14362820723),(106,1328580582980009990),(107,1121528813870022824),(108,9335110974218159276146),(109,914274159763382294),(110,224307083640908),(112,5132031531063873395069833306456178),(113,2031731),(114,75264635322574959376261330),(115,9335174030106943537182),(116,9298240006267967594703),(117,75264524570041927159201906),(118,8523391177432659148914),(119,479138343840596640478417246265181223534617),(120,6774951275103083049049934821277775),(121,9187523502581048737944),(122,123709622419650),(123,76473745650164371560136818),(124,14563565622),(125,98968060395688),(126,41377110011421326634401488062211686446),(127,76473745609617679786115225),(129,1139534415615557826),(130,66196621597631243743182962),(133,102258474074142),(134,977399330331181209),(136,626472924181679090534192791666),(137,16643448862),(138,8670983142771040370830),(139,1121528263376298190),(140,12483543087),(141,69823546729544850326700182),(142,990912328974418034),(143,968387733029593223),(144,626472924403049035414726246552),(145,132506923147310),(146,136354139676786),(148,1950113618595274783),(150,127004801294382),(151,8634058098081557733406),(152,873790146729820294),(153,94018043199622),(154,2821381867769768285201828584872763006733336690),(155,124804368777350),(156,15436562487),(157,36271464338121268625244184),(158,873791246241448070),(159,1085496716705767470),(160,873797843311214726),(161,864788446778294319),(162,1058472921126355058),(163,1753143),(165,10994750418568285085706),(166,105565599809583),(167,11476787246),(168,4888632705347529655972022144327722),(169,1040450275608043655),(170,255045873156951779398740230154),(171,7969961829223145652376),(173,7707625170669437038700102800842828),(174,10847144912192706764806),(175,1017933926738583666),(176,1040430481513177223),(177,11208351790),(178,1085496716705767610),(179,131956429291584),(180,16913318012),(182,7464223873909382567510261274869794),(183,626472924402985976223178965106),(187,1013429227600052418),(188,1139547609419292786),(191,76473745551076932749303922),(192,14942272545964605792262),(193,10994736881380184383498),(194,22747195276045388113647274306688867304702525005879),(196,35737886253082),(197,8302016736649750888562),(198,1058470171138678830),(199,10551947470167238500377),(201,69521536590523082264887430),(204,76473450461721297264574511),(205,8670956119523740680386),(206,118211392823431),(207,616568194535689516738900328562),(208,75264524660127114650861615),(209,9335173996571838972018),(210,9187564043226314375215),(211,1139547609687761010),(212,9187519004480456212649),(213,9298280541963685781725),(214,75264192600716640523984943),(215,1040455772025176111),(217,1085496717980573742),(219,5132066194593862289307869608345714),(220,8707921672960638025775),(221,5111783784083626957172435649577075),(222,554659404363947973620892442655),(223,75263565289806649399656562),(224,9187537021624724111406),(225,284754017687187867269845041178),(226,56220658985281950170415169),(227,581900130853583755767050788910),(228,1121528813870399535),(229,65289927291493455833940102),(230,127008090284239),(231,932353985121181743),(232,69823399115048315239088262),(233,616563962963247941515067539570),(234,1040455773166624815),(235,71032730763038616022237231),(236,75264635363109005894017224),(237,15975330763532491046943),(238,102816485367922),(239,1860211499386290207),(240,102816350888050),(241,102266662445202),(242,596749668300000180995028615214),(243,9335065932723790733506),(244,1117025213437395058),(247,8338910223695174844530),(248,65289927034732198289334346),(251,42041723972166515267553268678324084790),(252,1139547609688113266),(253,581900129045392941349270601788),(255,1121520016837673154),(256,9335174030110500823154),(257,9187460452737296728210),(258,75264155680203047049904242),(259,5050916749441116773382863933292591),(260,41377110011421326376097524836434657326),(262,8671010164368804298799),(263,616565172294882412767544148082),(265,73753072219680453824766066),(268,136352327991353),(271,4206308057702352912402),(274,562985691509022762),(275,8671014676761907445807),(279,132506923385005),(280,626472622171607639256303214706),(281,623997044324473765767675396211),(282,626472924034055598347272831090),(283,616566985867709923647195455547),(286,76473229073770265901023346),(287,616568190476937387328619896886),(288,1121515618656944322),(289,7464513553994379998260925821190178),(294,67707889606682459985420319),(295,4612167939325604323375),(298,6442893340),(299,1139547609620979900),(300,1139527816330846322),(301,1121520566324584562),(305,76473745587108476802629746),(307,1010265462141132823407605940249),(312,626472924366164548418442690754),(313,626472924366146531821647741042),(315,127007486066803),(317,9187564034978970435768),(318,8671010161618616205426),(323,1058456975187476648),(325,75263602129225207507632182),(331,76473708761182573487120594),(333,1013393482733314071),(334,13023851711738962788383),(335,1121514518809747640),(336,4612095886679771406365),(337,76473745654662473562210418),(339,76473745654660274002067534),(342,123709488128120),(343,9187518998432672481474),(344,76473229046746468576673906),(346,42041866001037499677332962344336638066),(352,623996740358795194363834056818),(353,76473745546573332316913778),(354,968390482211733654),(357,9335137998014409965762),(359,104580717454789893650038810),(361,76473745555581632492617842),(367,101709187899414),(369,995415927595483293),(374,1121514519010885746),(375,8486470661086244921458),(376,76171477094560799264915570),(377,8486466158039662133442),(378,1139547610023477408),(379,9187519000632232583282),(380,512550097742866670766921080854),(381,1121523315909451977),(386,1121515617918664857),(392,990912328303599755),(395,76473745609625927599800434),(397,562985689629827098),(398,1121520566727778418),(399,37782510941183409656160281),(400,1139532215182966941),(403,1080977173152276544),(404,76473745609629226134683762),(406,8265123232001669980187),(408,15436873934),(409,626472924402990479822806335602),(413,986406526230118514),(416,76473081499815475791732850),(418,99740549559798609098661898),(430,118211795902578),(432,15033172055),(434,120410953375858),(436,118211661160562),(438,981902380739747986),(444,65289927304984464110731294),(447,75264524660127114785833074),(448,1139534415280013506),(450,1884247),(452,1058472919313989746),(454,1053963823470993606),(457,136903627661470),(459,69823546729544850863652978),(460,1013431426891710658),(466,9187528014428355788994),(468,8597218685024632193230),(476,11807055754783800311873),(482,8043744285425212391538),(485,76473745654670719161221198),(491,37783175050993310567456799),(494,1139547608681250930),(496,76473229078270016700874946),(497,121510397894811),(499,7969961827575354515570),(506,1139547610694828146),(518,616563963184649408843139489906),(519,9335174016363585175666),(520,1017933926738837618),(523,3579082729848245248025),(527,11843296142911737389103),(528,25841342078998),(529,76473450376141908490027165),(530,35737819275295),(531,9298240005718076661856),(532,986407080079573106),(534,72846451641947976141127794),(537,8892375600152152965314),(539,15034073283),(544,129208120270962),(546,15436898419),(547,1035948325181448397),(548,15705358563),(551,14020088509750529499165),(552,75264524660127115255603394),(553,75264524660117768198791362),(560,1139547611097399374),(565,76473745609623726764548210),(567,626472923665098192828168077426),(571,27649384504),(572,8671010165468115255410),(580,1080947480969355321),(590,136905372786861),(610,76473745537560085748187317),(611,75264118786712700272099528),(614,8634062628076712550547),(615,76171514199764863649734771),(617,1135039063399170220),(620,1139547609016713330),(627,72846451641946876092629106),(628,1753203),(632,134705409843314),(633,134705409581170),(635,124808731189362),(640,9187491978484712587378),(642,9335133493865563725938),(644,8671010155020405497970),(645,139104933027954),(646,136905641074802),(649,1121515066619011186),(650,1302574),(652,9335174029561348718773),(654,9187519003930968907890),(655,1135043461982617780),(668,1121523315909517519),(669,136905372278830),(670,1121530463808970936),(673,1053944571010342955),(677,1062978720179241074),(688,136905372786883),(693,1121524407836917814),(694,7158178972145177116786),(700,508966138500620344),(706,76473561110659443088392348),(712,1121530462063755417),(714,75263934283230518485172380),(716,75264635291046463315312792),(722,1139547610090717298),(724,9335174030110903435433),(731,136349642924089),(734,1085496717980688557),(744,355825057190371350),(752,3383631),(759,68010046828697926813081626),(760,1017933926604423282),(761,414381199000330266),(763,136905372827879),(767,1139547610761887858),(768,3514721),(773,1531950),(776,4169450608248966889514),(790,9187564043226247241842),(791,1139539913039519931),(793,1139534964968824946),(795,1139539912234213546),(803,226516039565377),(812,1058473471284658290),(814,1585335794821455960),(818,124259646742642),(819,124259109585010),(822,15705227370),(826,118211594018951),(827,1121520566459342962),(832,1753174),(833,977349845126225949),(834,7895918115856058875935),(837,9187537021627811831922),(840,8265136759850902552728),(843,9003029041347177382002),(862,8523377665534265466995),(864,80273610948662),(868,1139544861915750605),(871,986399381619105906),(873,981886976972283931),(878,129207314800782),(882,15436316700),(885,1053963273782313099),(886,9298167939323516395550),(892,990912325082046578),(919,1597518),(921,1117025214578606280),(923,1017933926738862194),(932,9297451779564610248730),(934,9187564043225642999922),(942,75264524642109967430238414),(948,1121520564580032626),(958,1139547610090455154),(960,986407080079450226),(961,1099002568590942322),(962,8302021239695461113970),(964,9187464955233519591538),(965,1139547610761625714),(968,3948040130970779901981),(970,1139535512979595432),(971,1139534962686836850),(972,9335151504415446753448),(975,16644276252),(976,16913186940),(984,1121511768487010418),(994,981868287690530839),(997,1017931725836279922),(1000,1139534963089514610),(1001,15705358442),(1003,1139547609419415666),(1004,1117019159478525991),(1005,1139547610694869106),(1008,990912327095312498),(1012,126455918198952),(1013,136353267196001),(1017,3383583),(1020,1139528917520367730),(1021,614091105937023891002551746674),(1022,35738154688538),(1024,8043748803866770071667),(1025,136905372410025),(1027,194080446873656),(1031,3383599),(1032,4543735157975533664551676160458777),(1034,990912328974811250),(1035,131951999328286),(1036,35738154819626),(1038,127008023109834),(1040,13087752306),(1041,972895727683526770),(1046,13825220662),(1048,1121528813870317752),(1050,1139547610493419634),(1051,131956429242426),(1055,15034073142),(1057,2031830),(1058,2031846),(1063,157233854013465),(1066,139104396075240),(1068,71032509456158976296632434),(1069,21542199318),(1070,35738154688534),(1071,9187537018878160076914),(1077,626470506182407361891413753970),(1078,3383643),(1085,35737886384166),(1086,76171477238713925323776114),(1090,986406525491798130),(1091,16644685902),(1093,14362869824),(1094,14362591262),(1095,70730241089747271422132338),(1096,1884374),(1099,3416445),(1104,16644292638),(1106,1117015867454496920),(1107,127008761372879),(1108,436899747295928380),(1110,16644571200),(1111,16644833376),(1114,35738154819622),(1116,1121520014421336178),(1119,1585386374235431003),(1123,9298280541962477576307),(1128,35737886253078),(1131,25841073643542),(1136,3481969),(1148,139102986346675),(1151,226503757889592),(1156,175930249584669),(1160,175930249584699),(1179,3416427),(1186,1013428127551529110),(1188,131954280882240),(1191,25841342079002),(1198,76171182131329593450250374),(1205,120410617782426),(1206,1044962121035858055),(1207,129207314800775),(1212,986402131606552718),(1223,16106922038),(1234,1121520016703504534),(1236,1441220604597829661),(1239,136905372786864),(1240,1585320401323089943),(1246,1040449725517127830),(1251,711652314142883979),(1253,972895731106177177),(1254,37783211917454912755327005),(1257,75264524642054433703206972),(1258,1058472916629209118),(1259,1121530463808970968),(1260,1135020364117450849),(1262,1053962173465329862),(1264,1121530463137374361),(1267,13893189767),(1273,130307229155533),(1275,136904298954967),(1284,1058466873409683661),(1287,15436873824),(1297,123617277192009961460531234),(1301,4612167953620597465117),(1307,4612095881731566198806),(1313,1121520016971981005),(1324,1139544860908806301),(1327,126454440845342),(1329,1139547611097522381),(1331,157234122448925),(1341,1085494518957662409),(1345,16107962422),(1346,1053962174002225353),(1354,129206509101195),(1357,1085496716705767594),(1360,127008761258150),(1365,1040450275608019079),(1373,1135039612953878729),(1381,1139547611097555175),(1383,1139544862318362829),(1384,1135039612953886923),(1386,1085496717980852429),(1388,1121523315976560841),(1393,1121523315305160857),(1397,1139539913106481325),(1411,7784962898852928225354),(1412,75264524642054433703206971),(1422,129206509478086),(1424,1058459725509378102),(1428,1040451924875927757),(1431,118761685901447),(1437,129207784562827),(1440,981843547941068854),(1441,15435980854),(1455,1884275),(1456,98967590600758),(1461,981904030141407378),(1470,157236269932573),(1471,226505905635416),(1493,1058470171944542378),(1496,1044962121573064870),(1497,128107534688406),(1501,1121528813870399654),(1503,1040450824827379878),(1506,15771877406),(1509,292764765795901465),(1511,131956429406262),(1514,14631485530),(1516,1080987069696950302),(1518,15436333086),(1520,131955220553782),(1522,990912328102273181),(1523,810742502202261534),(1524,562985691508891674),(1525,123159128309824),(1528,995415378779332754),(1534,1139539913509134509),(1543,15436726350),(1558,1135028616763613340),(1560,7969961829221736317074),(1561,1058466323049701515),(1577,16644784218),(1602,463901001343295510),(1611,15436726369),(1615,16913465468),(1627,1085496717511073962),(1634,626472924513693461712236642456),(1637,16644964464),(1638,15436283928),(1645,932353985121140783),(1652,1058470170803527819),(1654,1053955570086527073),(1667,15237573604870793191453),(1686,856725236946700783730016108570),(1700,9298240006267967611085),(1704,16107814966),(1706,114852565058373786924490781),(1710,76171514199766512648683714),(1714,16644915306),(1716,8486367051900562825238),(1722,35737819144217),(1727,15436611648),(1731,15436824666)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577747 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1cc0a28205028d 0x14b409c80b91042 0x96c0eb809c80e7 0x134c0dc400d801a) (w 0x78c1b68149059a 0x134006827d03de 0x11043ed80e915b2 0x11e4037400d9042)) (q (w 0x208403980430126 0x4e405c852d0882 0x1361e1803a8087 0x1462039c3bb0701) (w 0x10c3be80c703ea 0x71439540798a5a 0xde01b81d4810f 0x1a04049c2050a39))) (q (q (w 0x1ce409c85330173 0x1c9429688370a4e 0x7401781128293 0x6e61e181cc8323) (w 0x7445d883690425 0x8c19f804b02c6 0x1a0411a824d05ce 0x142c00e80330a66)) (q (w 0x112429685151042 0x8e0c8804300f2 0x8c3558515102d 0x4040a640238a2a) (w 0x51a025c023003a 0x14b400e814d006e 0x8c0c880790892 0xc5c02e40238086)))) (q (q (q (w 0x14cc028868103f2 0x524025802317b2 0x1e4224852d1042 0x20a011c0430322) (w 0x6e4157866b1652 0xd443f386b500ca 0x145429986810726 0x644011801d0272)) (q (w 0xcb4408404b8066 0x6e415786611652 0x1d8c0c88149003a 0x2042028c0230f82) (w 0x904330896b015e 0x19c1b281850786 0x5c3558051049a 0x1f041b086810a2a))) (q (q (w 0x740258763084e 0x10c01181490a5a 0x1aea025c0330322 0x6e401b86711aea) (w 0x8c29689d900a3 0x12c01981390322 0x1eaa02ec5330d02 0x19a43598b29031e)) (q (w 0x1db40dc8037055e 0x93c2e087f319da 0x14cc340805d1222 0xcc0c881490a5a) (w 0x17609c80430096 0x1743f3824f0fb9 0x12c01980230292 0x93c3e0405d8086))))) (q (q (q (q (w 0x10c025805d0f72 0x8e01980230292 0x2282019c3bb0651 0x12e00e802f0a2a) (w 0x5c34082ad0125 0x14b402585370a66 0x12e08c80230292 0x5c08980c30171)) (q (w 0x14b402581010a66 0x27200bc0230292 0x23c0a3402385ba 0x64400b869d00ca) (w 0x1454396801d0e42 0x1314237404b8272 0x7cc0fa88f907ba 0x5ba02ec77d018e))) (q (q (w 0x1e604780678666 0x72403085330d02 0x10c392804b0272 0x5c0098191002e) (w 0x135401380788097 0x7fc02a812080f3 0x4e4013847b14c6 0x32426a801d0096)) (q (w 0x2b3a025c191002e 0x357202ac2c70866 0x4c3904083888e 0x42a049c017003a) (w 0x1a04396808f00ca 0x4e400e85330026 0x2e604980170322 0x5d427889cb0455)))) (q (q (q (w 0x26bc41889d70e9a 0x90405d80868187 0x1a7406183a30786 0x1cec396808f00ca) (w 0x7429980130d02 0x18404984d5004e 0x12c00b80b90392 0x4e02181910272)) (q (w 0x12c0d589f7028d 0x5c09c81910086 0x4b44b640138026 0x4dc0988bba802f) (w 0x2aec17186f90087 0x5c26a802700a6 0x4c34d401788f6 0x2a0a013c01d005e))) (q (q (w 0x145434d404b8026 0x24e01a8272810f 0x3dc03d8a370e3d 0xeec01f81150e1a) (w 0x53c25640b9804a 0x6fc05c830b13e6 0x14a4448804f007e 0x1c0400e8703005e)) (q (w 0x4c02587150e0e 0x1d2205cc013010e 0x112401780b500ba 0x2d7c00f86790e0e) (w 0x2e400e87030e02 0x4c04380130096 0xbd42ca83288173 0xbc05a82770e92)))))) (q (q (q (q (q (w 0x19e438380b90d36 0x74381804b003e 0x2d628a80130e02 0x1b0205cc1270875) (w 0x1ec400839d06be 0x3e40e3870d05f2 0x70c0bd81fa8177 0x1c34369835707ee)) (q (w 0x94c05d80310dba 0x63438187010e3e 0x3e4463809d088a 0x4c38383350796) (w 0x2d400e802f027e 0xf5c59084b08177 0x94c22280bb029e 0xcd409f83cb0e3e))) (q (q (w 0x1c1c05a869b005e 0x1c3c00e87030e02 0x82403840bb8026 0x1c0c38780bb01d6) (w 0x4fc1e5871f0e02 0x7434d802f066a 0x1c60098707016a 0xa842c882fd05e5)) (q (w 0x30b421582230a36 0x6cc07e8b610e1a 0xf2c38f87010e06 0x19e421a853b066a) (w 0x1c1c0ff843b024e 0x7434d802f027e 0x4c038801f016a 0x22e40918b608177)))) (q (q (q (w 0x10ec09380bb088a 0x1c400f81ff0a76 0x7434d802f027e 0x14540098707016a) (w 0x70456c820e80e3 0x114c1e580390882 0x1c0c05a8335011e 0x4c3838701003a)) (q (w 0xbc043407180e2 0x4c00e80710177 0x30e0098b4280e3 0x1b4c2f880250105) (w 0x17438f8be9015e 0x1c0c05a802f0186 0x11243838701003a 0x4c04380710026))) (q (q (w 0x3e42308038810f 0x1c0c05a83350176 0x21c0098701003a 0x1a6c01780090073) (w 0x21c05a801d0026 0x100400b86788177 0x1c7c11b8b090e1a 0x1c0438180b50176)) (q (w 0xbc01c808700e2 0x5e00e80130d36 0x2b4421c83cd03c9 0x138c00481ab00de) (w 0x15ac00b870f003e 0x135400e869b005e 0x11640388013016a 0xa82004c039010e))))) (q (q (q (q (w 0x7c19e867905fa 0x2628a8008802f 0x148429280370061 0x1c7401388450012) (w 0x464004402f8026 0xde29c80d28063 0x6d422e845f0c21 0x1c60ad84308073)) (q (w 0x18841a68601112e 0x1c2043c4d70c4e 0x1c62fe863b069a 0x2d65b58bf103f1) (w 0x1a5c01a894503b1 0x142c28284490b4a 0xcd40b283ca8177 0x31e27381a08187))) (q (q (w 0x72a069cad10679 0xba07bca951046 0x30e00987070186 0x31c11b80590e19) (w 0x3aa02cc71f0e0e 0x1644488b5f02ca 0x1c0c01780090186 0x1660098701003a)) (q (w 0x7dc14984b3083d 0x14f421982110bfe 0x10f4224815108f6 0x118407c850b00ba) (w 0x74381802f066a 0x1c5c2a187070e02 0x1c7a02ec0090026 0x1642a1805d044a)))) (q (q (q (w 0x7438187010e1e 0x12e02580090026 0x166418819f0a79 0x3da021c5610085) (w 0x18c448804f033a 0x1765af804b0062 0x2244027803f03b1 0x1c0438c8717047e)) (q (w 0x12c009801d0e06 0x17602e802f16be 0x1b0438f8049002d 0x67441184610e1a) (w 0x1c04448804f004a 0xcd4009801d0e06 0x1740258031005e 0x12c01b801796be))) (q (q (w 0x150c40c4037805e 0x19e4006804984a2 0x743818701003e 0x5c29c80090026) (w 0x2601b802f0096 0x298c21c810f01a5 0x18b4037809d0866 0x1cbc23d8451006e)) (q (w 0x12c00b82fb0012 0x26018802f066a 0x1aa006c4810359 0xf340fc40178026) (w 0x240098d50805f 0xde10285008063 0x1c0400f80490cf1 0x126009801d0e06))))))) (q (q (q (q (q (q (w 0x12e009801d0e05 0x93438781bd00d5 0x12c0048013003a 0x224400b818a8097) (w 0x2400987150a52 0x740048bea802f 0xeec00b804a80bb 0x1a6c448804b004e)) (q (w 0xd0c00740178026 0x74032870e801f 0x5c02e80090026 0x1fcc10888fe8097) (w 0x3e41288a671062 0x1c0c380801f0cf2 0x12c0188013003a 0x49a02ec027002e))) (q (q (w 0xf34009801d003e 0x7fc2fb832f0872 0x174013803100de 0x39a00bc0170096) (w 0x5c34d4027893a 0x4c41f40178026 0x145400b404b8012 0x12c00980a680bb)) (q (w 0x7f457180d680c7 0x4c07c883113ae 0x29438f40658062 0x19407985a902ea) (w 0x20c44eb82110a06 0x1c0407c867904a2 0x11ec009801d0e06 0x2d7c03180e30062)))) (q (q (q (w 0x740f48030803b 0x514024851480c7 0x211400e801700c6 0x81c44840638096) (w 0x7401285150092 0xc403180170096 0x51405e40178026 0x5c025801d0012)) (q (w 0x24024805c8013 0x2d42d240098096 0x4c3838008802f 0x22009c22d0013) (w 0x774004401d8502 0x12613480088063 0x22025c1870011 0x37c004405d8ada))) (q (q (w 0x196068800880c7 0x22035c2490011 0x4c0c140a584da 0x2d63058008814f) (w 0x2205ec2890011 0x91c00440c3848a 0x34e11c800881a3 0x2206bc23b0011)) (q (w 0x9ac00440df83c2 0x3ae317800881cf 0x22079c6cf0011 0x1da400440f795d6) (w 0x406619800881fb 0x22085c7b10011 0x1f84004410f8fa2 0x45618880088227))))) (q (q (q (q (w 0x2208ccbe50011 0x1334004412199d2 0x600980008247 0x22093c7950011) (w 0x16f4004412d97fa 0x4e63cc80088263 0x2209fc7cb0011 0x4c0a5414994b2)) (q (w 0x52e23580088027 0xb02004c0190011 0xd940af873710fa 0x147c33286ea8033) (w 0x1cdc3c183650032 0x19e4484871e8033 0x131a0a6c703003e 0x10a20a7c365053e))) (q (q (w 0x54603d80850776 0x53c05f80a902ad 0x290c1b2833b0822 0xfdc5bf40a98776) (w 0x1e840008bd4817f 0xd1419b40018d02 0x77c1cf85df05aa 0x6242e0807b005a)) (q (w 0x2420afc29911a2 0x5ec03540918452 0x59600e870282c7 0xb540788b41066d) (w 0x72407140f1873e 0x2d40308b5f02df 0x1b0408a827082eb 0x1b403b80af059e)))) (q (q (q (w 0x2aac1ce80f106a6 0x34384871701f2 0x17e42f380b500c2 0x12cc081856880db) (w 0x7b41a3816d0e1e 0x234442e817d0496 0x18a4036807b0842 0x1c4435f845903b6)) (q (w 0x2d4030800d0a42 0x1c24071852b0d02 0x360b287170e32 0x5d400688a709d1) (w 0x14b434d806116be 0x153412b83a4801b 0x234442e82110496 0x1b6075811b00f6))) (q (q (w 0x1af41a380730e1d 0x7438180f900da 0x1c62036c70909d2 0x1a6c006806d1596) (w 0x13a2006cb5f0a5a 0x3e4006806d839a 0x360718b5f0a5a 0x5ac0ae805b01a9)) (q (w 0x41c0af802d0036 0x1fcc40c88b510ba 0x53433c85c104c2 0xf541a3870f003e) (w 0x4a42f3871f0d7e 0x19e200dc7030e22 0xb600f814d019e 0x6c38683470e1e)))))) (q (q (q (q (q (w 0x7407c852b0d02 0x2d438484590e32 0x28240dd401b8926 0x1a0411981a5099e) (w 0x3e405a852b01c6 0x225c227870280e7 0x17cc2c584eb003a 0x19e405b83fb16fa)) (q (w 0x1cc386883f003e 0x354200dc71f0036 0x2d400d806102de 0x34296869b16be) (w 0x2d7c29680f900da 0x6e0248518801b 0x7c42f083a3017d 0xa024c2ff066e))) (q (q (w 0x2d2001c05b05ae 0x2f4006405b8392 0x8441258cc4801b 0x2f6428588d110ba) (w 0x4440428057001a 0x1aa030c00d0fb6 0xc408584a307c6 0x7e4093822b0aca)) (q (w 0xfd428587d702f2 0x18402382ca80d7 0x343ed811100d6 0x18436481fe80c3) (w 0x142c3ed811100d6 0x4fc04d4061801a 0x2114035c441007a 0x2112036c061001a)))) (q (q (q (w 0x34030806d000a 0x1aa030c0611086 0x3406c406b800a 0x2384121854a80db) (w 0x4ac0bd819703da 0x235c210885d0b1e 0x2d422c800d0212 0x196c10a870880e7)) (q (w 0x1a14039848880ef 0x1ac04289d500ae 0x1d740d04057801a 0x110405a853700ae) (w 0x1ac421800d00d6 0x12040cd4057801a 0x1ce0d4822710be 0x51422080b5063a))) (q (q (w 0x1ac02b8843001a 0x77c0074057801a 0x192410a869a80d7 0x19540408d688137) (w 0x1aa057c69f0e06 0xa6409485c10c0a 0x333404086bf0e22 0x2d44688169141e)) (q (w 0x56443d406b981e 0x2d4035869b0d62 0xb140688cb680d7 0x217205fc3650676) (w 0x10c400780a31446 0x361c09483f70c0a 0x87435f8711004a 0x5a45078ccd042a))))) (q (q (q (q (w 0x1dc04d800d016a 0x18402b80af00d6 0x3e02b8891016a 0x1a7c381829b1ad1) (w 0x26a433c406b816a 0x1702067c71f003e 0xd4c068c6791a0e 0x269400f80cf1b0e)) (q (w 0x234403d829b02a2 0x3442281691122 0x15c007806b00c2 0xd4c4e640d5978a) (w 0x7c28183a90cf2 0x8542a4854d1b0e 0x2244666804f029e 0x34108806102d2))) (q (q (w 0x15c03580d50b6e 0x1ac06a809b001e 0xc9a007c00f00ae 0x222c00688ad00ce) (w 0x20543a2404f8e8e 0x6ac1d18ad10cba 0x222c193806f08f6 0x340278755115a)) (q (w 0x1fcc2fe800f0e8e 0x1954381869f109e 0x1c3a027c0b5015e 0x241a386611aea) (w 0x2f2a02bc00d00ce 0x18632d870900ee 0x6dc2cc813904c5 0x864468406b8a16)))) (q (q (q (w 0x10945f088ae8137 0x18603080b500ae 0x940928d750cdd 0xe6a057c00d00ce) (w 0x108c1708a7b09e2 0x96406ac14910d6 0x314c3c8879f014a 0x359444380af01da)) (q (w 0x340308067115e 0x1a04299883e80c3 0x186027800f00c2 0x2be05a8425179d) (w 0x1c3430288bf0515 0x1c7c38780250252 0x3422c84250e22 0x197206cc4d5016a))) (q (q (w 0x1c7438683af100e 0x327c2128651004a 0x2bc06c8219115e 0x271a057c0b5001a) (w 0x36619d888f0246 0x2be03080af009d 0x17f410e817d01dd 0x4243f988d10842)) (q (w 0x1c4438486510e1e 0x1e8433685330d7e 0x1840578681010a 0x18602780b5001e) (w 0x13c4228057181d 0x118c46b405780c2 0x2c1c1d040af8ba2 0x1240f882d50746)))))))) (q (q (q (q (q (q (q (w 0xfdc17f80af00f6 0x35d401287151b0e 0x1f4c0b48a0f199a 0x15c607800d016a) (w 0x2244030804f001e 0x19c5ec404980c2 0x1a0c3394057801a 0x364031806506f2)) (q (w 0x17c10f406186ca 0x4bc32e8d2d07b2 0xd0c03086a90dda 0x17042e3886d0c02) (w 0x228402b86bb0532 0x1a94356800f001a 0x13c34d82150d56 0x12444680490c92))) (q (q (w 0xeec194874a8093 0x3438188ad0a62 0xa6c468404f8092 0x2d202bc70900ee) (w 0xeec323405f884a 0x2dc5be85ef0fe6 0x9400f870d0cf2 0x186006805f0e2e)) (q (w 0x1846078033110d 0x124007800d009e 0x14c401b874a8067 0xde0068703115a) (w 0x7c3868a2b0cf1 0x17c38b871f004a 0xcc01b8057001a 0xee2007c049001e)))) (q (q (q (w 0x3419480f50832 0x4243f985c1029a 0xe1444588430a66 0x1240078681010a) (w 0x1ac4102818a801f 0x228444685310776 0x124007869b001a 0x7fc0fc400f817a)) (q (w 0x342858201159e 0x34022811c8067 0xe5458e8202806f 0x83401a836904e6) (w 0x11600682b1016a 0x136406982c302ad 0x283a022c00d008a 0x24106804986a2))) (q (q (w 0x13e00780b5001a 0x3405a820d1afd 0x5dc01f809c80af 0x2d40d8817b0c6e) (w 0x1fe41d98156807f 0x1704407803f06ba 0x86402780570532 0xfe006800f008a)) (q (w 0xfc00687db1121 0x2a840b081ae808b 0x199c09683e105ba 0x3405a84410f2e) (w 0x3ec1758508809f 0x43c59d812d00ba 0x13e0068441009e 0xfe01f80451085))))) (q (q (q (q (w 0x1043c580d71535 0x2eca020c00d0976 0x1ccc42a8297006a 0x224402780410976) (w 0xfe007804f007e 0x34157814b07b9 0x44c44281d08083 0xfc44ee81cf067e)) (q (w 0x22bc2e386010862 0x2d445288ad0532 0x8640e683a305ce 0x22b2022c00d001e) (w 0x1ec08487f308ee 0x158c27883a11142 0x5dc0f3881d0656 0xb9c0208219008a))) (q (q (w 0x2d400781d5039a 0x1b92020c00d007e 0x1161f883f90292 0x92c05583210b09) (w 0x283c6c380451152 0x9cc1d183bf1afe 0x16943c180350176 0x1124319800f0a16)) (q (w 0x2114006803f0082 0xe541c640358082 0xa9c15185a505a6 0x172022c00d066a) (w 0xd9420881350cea 0x4fc02282b500a6 0x3401a80410892 0x9c201ac03f001e)))) (q (q (q (w 0x5e45df80470d22 0x3c035822b02e2 0x2232020c00d0036 0xf74125888b10ba) (w 0x214020832903fe 0x210c01f800d006a 0x10601a8891006a 0x14f410888d11115)) (q (w 0x214013800d0a16 0x210a023c041006a 0x11e023804f806a 0x3f403588030455) (w 0x10401a800d0066 0x13c01f80470892 0x1d1418f8754806b 0x1a7c32a87030e8e))) (q (q (w 0x10614e865c807f 0x1984331864b0cbe 0x14e405a80511aea 0xe8c00682af1652) (w 0x10438f4047839a 0x1afc388870d0e1e 0x2ca429c80b5008e 0x11e0e683a3055e)) (q (w 0x1a6c37684170d55 0xe8c01f80470c92 0x14e415781cd1652 0x3a201fc035001e) (w 0x51c54140478882 0x33433c404f807e 0x2234299801f0e3e 0x1a0401a804f1116)))))) (q (q (q (q (q (w 0x16201fc03f010a 0x31c55d808f05be 0x10a027c00d016a 0xe64568811313ce) (w 0x2d40638abb08f6 0x2232028c053001a 0x2144458051009e 0x3c01f8035011e)) (q (w 0x3c01f808f0002 0x25bc4ae403f806a 0x14c006831501e6 0x25e2027c00f006a) (w 0x17412082e9110a 0xd9409f84111862 0x2244028c053001a 0xfc007804f0892))) (q (q (w 0x50409e8286809f 0xc5411780f312de 0x20a02bc00d00a6 0x15c224831d00a2) (w 0xd4007800d009e 0xfc6bf404f807e 0x15e6ba8ccc80a3 0x288c302834d04cd)) (q (w 0x95202cc85d03b6 0x87442e805904c2 0x15c35f871111a2 0x2d40b48ccd1b0e) (w 0x169c00981b080c3 0x3140c0880f09ae 0x21ec0c485c108ba 0x7c05c40678532)))) (q (q (q (w 0x28c32e870f0776 0x1814314806700d7 0x1afc388871503b6 0x5a4666807f0102) (w 0x13c01a80610f8a 0x14400680090926 0x1865e280b5007e 0x53410e80590e1d)) (q (w 0x1afc05a885b0532 0x117443d40598e22 0xa642e288e109ae 0x116c26b4067896a) (w 0x203c49b861f0936 0x86c06580390b56 0x1fc03e8067043a 0x35d4388871500b2))) (q (q (w 0x5a46668d87096a 0x1845ee80b50fa6 0x3402888910012 0xe6027803f006a) (w 0xd7417683b502ad 0x9ec1f38c3080b3 0x5ec54d8241013a 0x2d446884210422)) (q (w 0x1562030c00d00b2 0x4c05383f704be 0x203c00f81b10e1e 0x6042e086790b4e) (w 0x62414c80c5016e 0x1c4409486430d7e 0x1814030807f00d6 0x5a405a84930252))))) (q (q (q (q (w 0x15c3888d87199a 0xe40288035009e 0x1c3a009c00f007e 0x17040a6806184ce) (w 0x21743f9821d1446 0x1c4435f810911a2 0x19e400f806080cf 0x1afc06280b70166)) (q (w 0x87406540618e22 0x1ff40c4894f03da 0x19c03f807d00c2 0x357419181db0c0a) (w 0x1afc38880130e2e 0x5a46668d8700ae 0xe40278035016a 0x3401f805900a2))) (q (q (w 0xfc448803f17ba 0x8a01cc8ad0027 0x2d402e81af0cce 0x5cc07d4023801a) (w 0x7bc32c83890062 0x1e011800705d6 0x3442180ad03a9 0x26c01c4023816a)) (q (w 0x7c06840318026 0xd741e9829b019e 0x1ec4de8a8506a6 0x7340118c530062) (w 0x2d44218c9f041a 0xe40098219006a 0x4c450800f001a 0x3e05e8013108a)))) (q (q (q (w 0xbdc1b2896b03a5 0x740074013801a 0x10b46a48396801f 0xc7400783c310b2) (w 0x1ca011c00d0882 0xc740118207008e 0x3422080b50fb6 0x14080805c8047)) (q (w 0x3422083650822 0xd601180319086 0x103c09384c30f15 0x3c006851302f2) (w 0x13408081048073 0x34007878906ca 0x211401a803f9122 0x1f6446b4035806a))) (q (q (w 0x2fa023c8d1042e 0x1fec3c08095076e 0x341b282ef0202 0xc4c42f404f801e) (w 0x4fc571809d12ba 0x3c1e1868b000a 0x1434000800d0882 0xd422087db0052)) (q (w 0xf0c4484029801a 0x3c00683f50072 0x12400440518052 0x1440008029001a) (w 0x8343f54009806a 0x2d442188af1996 0x244228009001a 0x2d4063837e8013))))))) (q (q (q (q (q (q (w 0x241988029801a 0x1741764049806a 0x12b408f80690632 0x3c02584bf1536) (w 0x24428987e9001a 0x3402488910786 0xd40048029001e 0xb5406d81208053)) (q (w 0x4fc03d81af0ff6 0x210c443803d000a 0x11040148009016a 0x2cec0034005801a) (w 0x4c400281d515aa 0xd400680b50882 0x228401488450012 0x8c0a240058052))) (q (q (w 0x1401f8007801a 0x3401c83f48013 0x140038d7e8047 0xc6a014c05f000f) (w 0x1c7c00f8679016e 0x8c00380290e1a 0x1400783cd0012 0x1d2c0468c84800f)) (q (w 0x1382004c0b50e06 0x2d425d82310286 0x11c05a4023801a 0x38421a4029811a) (w 0xd60368407001a 0x8c01a80291aa1 0x1a0407b806d0012 0x14006823d080e)))) (q (q (q (w 0x1c0184009800e 0x1a040468d688047 0x1c3a08949009e 0x1b7405a87030046) (w 0xbc2010c00d0042 0xef41b2803b0202 0xc6007800d0f0a 0x21743fe85e70005)) (q (w 0x1c2433c826103b6 0x1c4438f801f0e2a 0xf5405a80290d7e 0x4cc09b8baa8007) (w 0xc5402980f312de 0x8401886810006 0x124c00680090046 0x2112001c007000a))) (q (q (w 0x140068003028a 0xda404b4003800e 0x2f12002c00d001e 0x6e444540038006) (w 0xc12003c00f064e 0xc5c285800980aa 0x8623d800f001a 0x13400980630085)) (q (w 0x222c006800f0f12 0x103408e4007800e 0x1d1a009c065001a 0xc12003cd7f000e) (w 0x13dc06189d712d6 0x8e006800f09e6 0x274a003c05f000d 0x58a014c40104c2))))) (q (q (q (q (w 0x2d442e84210496 0xfc456881188063 0x76c30280311362 0x1c7c014867900ca) (w 0x16c23d80230042 0x1c0c38886bf131e 0x340128681016a 0x1c38780251122)) (q (w 0x51a003c003001a 0x274332837b01ca 0xcbc18288350902 0x68c0d380e70f16) (w 0x3c00d850b13c2 0x6e41934021801a 0x1c3a38001001e 0xc05a8021084a))) (q (q (w 0x3244f083c48043 0x11ec04f850b00f2 0x2011c00f001a 0xf0c03740258372) (w 0x8c000800d001e 0x5fa010c0070042 0x37c00b83c30126 0x3c006877d0b4a)) (q (w 0x2d42128d7e8047 0x11d42bc40218042 0xc1407f88350422 0x39c3c583dd0966) (w 0x6c28589e10346 0x6e38c800d001e 0xc600081b90e11 0x3c38c801b068e)))) (q (q (q (w 0x20d200dc0030e06 0x3c006850b0012 0x241a480308013 0x26007801b08f6) (w 0x21c038880f0131 0x8c38f83f7096a 0x1c4429b800d0e32 0x6e38a80b50e1a)) (q (w 0x37c00b804502fd 0xc007800d0efa 0x12540aa8464802f 0xf6c1ec825d0182) (w 0x56c1ba83730aae 0x190c23a865d0276 0xb542fc86050c1a 0x336c0ed84db0056))) (q (q (w 0x2cbc19184cb0d82 0x2d840ca8c9700d2 0xf0c00280910cee 0x1c7c1fb8891070a) (w 0x1c5407e801b002e 0x1c5c38680090892 0x1afc38887030e1e 0x28405a80070042)) (q (w 0x3429b8003001e 0x2f640dc888c800f 0x2232004c007001e 0x9435240138026) (w 0xa433980130692 0x3c00480270d76 0x297c00386ab0d3e 0x59a003c0070d36)))))) (q (q (q (q (q (w 0x2654180b5084a 0x4e0e681990219 0x2d200bc0071159 0x34076800f0026) (w 0x5e02f80168027 0x1c38e800d0249 0x1d406a401b802e 0x1c243c88679014a)) (q (w 0x3400780ed0026 0x210c38680030e2e 0x1c00b870f0036 0xe8c02040098012) (w 0x1c4435f882d039a 0x1c7c42180b50e1a 0x6c00b87030e1e 0x1c42280070012))) (q (q (w 0xca2003c0071142 0x26007800d079a 0x4e007800d005d 0xd0200bc0630151) (w 0x210c003800f001a 0x8a004c0070012 0x21140198013080e 0x1c00180090892)) (q (w 0xd3c1bb80dc8013 0x12d46aa80b10aaa 0x21743fe87190116 0x76c130849d0c86) (w 0x1c5c33c871f16c2 0x14cc35f8711003e 0x2d410286811116 0x3445c80090006)))) (q (q (q (w 0x1c00783cd15c6 0x340dc85008027 0x40098007001e 0x4da000c0090026) (w 0x54c002803700c6 0x3c00683bd0032 0x2400380031086 0x734006818b0002)) (q (w 0x210c003800f077a 0x166bf80018002 0x1044034801700b9 0xc740078a430f12) (w 0x11240038891001a 0xb2001c0030002 0x140018d87084a 0x2d40008009000e))) (q (q (w 0x45a000c001108a 0x127444680890372 0x22e41e68ae317ce 0x228452f800f001a) (w 0x2f400380010d36 0xe15e8001803a 0x2002c00b0001 0x440004007856e)) (q (w 0x2e00a80008013 0x2006c2b90001 0x6bc0c9400f886e 0x1c0028003001e) (w 0x2d4004800b0002 0x400383388003 0x1a 0x0))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h59 h91 h95 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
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
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577747 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1334 82),Z2345,Z3762⟩,⟨Z518,(R u127 (R u95 Z1583 95) 127),Z2681,Z3949⟩,⟨Z724,Z1872,(R (R Z2964 u123 123) u125 125),(R Z4034 u91 91)⟩,⟨Z1039,(R u98 Z2154 98),Z3434,Z4107⟩⟩,⟨⟨(R u65 Z127 65),Z1433,Z2375,Z3827⟩,⟨Z565,(R u95 Z1638 95),Z2732,Z3967⟩,⟨Z816,Z1903,(R u63 (R u59 Z3019 59) 63),Z4050⟩,⟨(R u82 Z1113 82),(R (R Z2222 u111 111) u123 123),Z3500,Z4123⟩⟩,⟨⟨(R u65 Z239 65),Z1479,Z2525,Z3878⟩,⟨Z631,(R u98 Z1730 98),Z2787,(R Z3984 u91 91)⟩,⟨(R u82 Z903 82),(R (R Z2010 u111 111) u119 119),Z3111,Z4067⟩,⟨(R u95 Z1163 95),Z2258,Z3614,Z4140⟩⟩,⟨⟨(R u65 Z437 65),Z1516,Z2610,Z3931⟩,⟨Z665,Z1780,(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4017 u91 91)⟩,⟨Z953,Z2096,Z3223,Z4085⟩,⟨Z1280,Z2307,Z3680,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u59 Z1351 59),Z2359,Z3773⟩,⟨Z529,(R u127 (R u95 Z1595 95) 127),Z2692,Z3954⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),Z1880,Z2989,(R Z4038 u91 91)⟩,⟨Z1059,Z2166,Z3460,Z4111⟩⟩,⟨⟨(R Z139 u68 68),Z1440,Z2379,Z3832⟩,⟨Z597,Z1649,(R (R Z2748 u119 119) u125 125),Z3971⟩,⟨(R Z828 u72 72),(R u98 Z1936 98),(R u63 (R u59 Z3029 59) 63),Z4054⟩,⟨(R u82 Z1121 82),Z2230,Z3536,Z4127⟩⟩,⟨⟨Z341,(R Z1498 u125 125),(R u34 (R u18 Z2551 18) 34),Z3919⟩,⟨Z637,(R u98 Z1736 98),Z2794,Z3994⟩,⟨(R u82 Z910 82),(R u40 (R u8 Z2020 8) 40),(R (R Z3120 u123 123) u128 128),Z4072⟩,⟨(R u95 Z1172 95),Z2266,Z3619,Z4146⟩⟩,⟨⟨(R u65 Z447 65),Z1533,Z2630,Z3935⟩,⟨Z690,Z1790,(R u59 Z2914 59),Z4021⟩,⟨Z970,Z2106,(R (R Z3227 u125 125) u128 128),Z4092⟩,⟨(R Z1287 u91 91),(R (R Z2323 u111 111) u125 125),Z3697,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1394,Z2364,Z3801⟩,⟨Z543,(R (R (R Z1627 u16 16) u24 24) u31 31),Z2699,Z3958⟩,⟨(R u95 Z762 95),Z1887,Z2997,(R Z4042 u91 91)⟩,⟨Z1070,(R u59 Z2186 59),Z3465,Z4115⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1469 u31 31) u61 61),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3860⟩,⟨Z619,(R u34 (R u1 Z1666 1) 34),(R (R Z2752 u119 119) u125 125),Z3975⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1949 98),(R u63 (R u59 Z3036 59) 63),Z4059⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R Z2247 u36 36),Z3543,Z4131⟩⟩,⟨⟨Z346,Z1503,(R u98 (R u82 Z2577 82) 98),(R Z3923 u91 91)⟩,⟨Z654,(R u98 Z1742 98),Z2804,Z4000⟩,⟨Z917,(R u40 (R u8 Z2031 8) 40),Z3194,Z4076⟩,⟨Z1223,Z2271,Z3635,Z4152⟩⟩,⟨⟨Z459,Z1539,(R (R Z2645 u119 119) u123 123),Z3939⟩,⟨Z713,Z1795,Z2946,Z4025⟩,⟨(R u82 Z998 82),Z2116,Z3321,Z4096⟩,⟨(R u18 Z1306 18),Z2329,Z3733,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨Z88,Z1404,Z2369,Z3809⟩,⟨Z556,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R Z2721 u55 55) u61 61),Z3963⟩,⟨Z807,Z1894,Z3004,(R Z4046 u91 91)⟩,⟨(R u18 Z1083 18),Z2211,Z3491,Z4119⟩⟩,⟨⟨(R u65 Z232 65),(R u95 Z1474 95),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3868⟩,⟨Z624,(R u98 (R u65 Z1692 65) 98),Z2776,Z3979⟩,⟨(R u18 Z894 18),(R (R (R Z2005 u104 104) u111 111) u119 119),(R u59 Z3074 59),Z4063⟩,⟨(R u95 Z1157 95),Z2254,Z3595,Z4136⟩⟩,⟨⟨Z406,Z1509,Z2594,Z3927⟩,⟨Z659,(R Z1770 u36 36),Z2898,Z4010⟩,⟨Z935,Z2088,(R (R Z3201 u61 61) u64 64),Z4080⟩,⟨Z1235,(R (R Z2297 u47 47) u61 61),Z3651,Z4156⟩⟩,⟨⟨(R Z509 u66 66),Z1545,(R Z2671 u36 36),(R Z3944 u91 91)⟩,⟨Z720,(R u98 Z1839 98),(R (R Z2959 u123 123) u125 125),Z4030⟩,⟨(R u82 Z1011 82),(R u98 Z2145 98),Z3335,Z4103⟩,⟨(R u82 Z1325 82),Z2333,Z3741,(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1337,Z2356,Z3763⟩,⟨Z519,(R u127 (R u95 Z1588 95) 127),Z2682,Z3950⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),Z1874,Z2965,(R Z4035 u91 91)⟩,⟨Z1048,(R u98 Z2157 98),Z3452,Z4108⟩⟩,⟨⟨(R u65 Z128 65),Z1436,Z2376,Z3829⟩,⟨Z575,(R u95 Z1640 95),Z2733,Z3968⟩,⟨Z819,Z1905,(R u63 (R u59 Z3023 59) 63),Z4051⟩,⟨(R u82 Z1114 82),Z2223,Z3505,Z4124⟩⟩,⟨⟨Z281,(R u95 Z1484 95),Z2537,Z3879⟩,⟨Z632,(R u98 Z1731 98),Z2788,Z3988⟩,⟨(R u82 Z906 82),(R u40 Z2013 40),Z3112,Z4068⟩,⟨(R u95 Z1166 95),Z2259,Z3615,Z4142⟩⟩,⟨⟨(R u65 Z440 65),Z1526,(R u59 Z2614 59),Z3932⟩,⟨Z666,Z1781,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4018⟩,⟨Z962,Z2100,(R (R Z3224 u125 125) u128 128),Z4086⟩,⟨(R Z1282 u91 91),Z2309,Z3684,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u59 Z1356 59),Z2361,Z3774⟩,⟨Z530,(R u127 (R u95 Z1599 95) 127),Z2693,Z3955⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),Z1881,Z2992,(R Z4039 u91 91)⟩,⟨Z1064,Z2170,Z3462,Z4112⟩⟩,⟨⟨Z194,(R Z1441 u91 91),Z2380,Z3848⟩,⟨(R Z613 u68 68),(R Z1658 u128 128),(R Z2749 u119 119),Z3972⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1937 98),(R u63 (R u59 Z3030 59) 63),Z4055⟩,⟨Z1126,Z2233,Z3538,Z4128⟩⟩,⟨⟨Z342,Z1500,(R u34 (R u18 Z2557 18) 34),Z3920⟩,⟨Z651,(R u98 Z1737 98),Z2795,Z3995⟩,⟨(R u82 Z912 82),(R u40 (R u8 Z2021 8) 40),(R Z3121 u123 123),Z4073⟩,⟨Z1212,Z2267,Z3620,Z4148⟩⟩,⟨⟨(R u65 Z449 65),Z1535,(R (R Z2641 u119 119) u123 123),Z3936⟩,⟨(R Z694 u16 16),Z1791,(R u59 Z2915 59),Z4022⟩,⟨(R u18 Z972 18),Z2109,(R Z3229 u128 128),Z4093⟩,⟨(R u18 Z1297 18),(R (R Z2325 u111 111) u125 125),Z3724,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1399,Z2365,Z3803⟩,⟨Z545,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2700,Z3959⟩,⟨(R u95 Z764 95),Z1888,Z2998,(R Z4043 u91 91)⟩,⟨Z1075,(R Z2192 u47 47),Z3467,Z4116⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1470 u31 31) u61 61),Z2474,Z3861⟩,⟨Z620,(R u34 (R u1 Z1668 1) 34),Z2753,Z3976⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1950 98),(R u63 (R u59 Z3037 59) 63),Z4060⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2250,Z3589,Z4132⟩⟩,⟨⟨(R Z347 u72 72),Z1504,(R u98 (R u82 Z2583 82) 98),Z3924⟩,⟨Z656,(R u98 (R Z1745 u66 66) 98),Z2805,Z4004⟩,⟨Z922,Z2064,(R (R Z3198 u61 61) u64 64),Z4077⟩,⟨Z1226,Z2275,Z3639,Z4153⟩⟩,⟨⟨Z497,Z1540,(R (R Z2646 u119 119) u123 123),Z3940⟩,⟨Z716,Z1796,Z2947,Z4027⟩,⟨(R u82 Z1000 82),(R u34 Z2119 34),Z3325,Z4098⟩,⟨(R u82 Z1316 82),Z2330,Z3735,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1406,Z2370,Z3816⟩,⟨(R Z559 u91 91),(R u95 Z1634 95),(R (R Z2722 u55 55) u61 61),(R Z3964 u91 91)⟩,⟨Z810,Z1898,Z3007,(R Z4047 u91 91)⟩,⟨(R u82 Z1103 82),(R (R Z2217 u111 111) u123 123),Z3493,Z4120⟩⟩,⟨⟨(R u65 Z233 65),(R u95 Z1475 95),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3873⟩,⟨Z626,(R u98 (R u65 Z1694 65) 98),Z2781,Z3980⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2006 u104 104) u111 111),(R u59 Z3075 59),Z4064⟩,⟨Z1158,Z2255,Z3596,Z4137⟩⟩,⟨⟨(R u1 Z417 1),Z1510,(R u59 Z2596 59),Z3928⟩,⟨Z660,Z1777,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4012⟩,⟨Z936,Z2091,Z3220,Z4081⟩,⟨Z1248,(R (R Z2299 u47 47) u61 61),Z3661,Z4157⟩⟩,⟨⟨Z512,Z1546,Z2678,Z3945⟩,⟨Z721,(R (R Z1850 u68 68) u104 104),(R (R Z2960 u123 123) u125 125),Z4031⟩,⟨Z1023,(R u98 Z2148 98),Z3337,Z4104⟩,⟨(R u82 Z1328 82),Z2339,Z3756,(R u82 Z1328 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u59 Z1345 59),Z2357,Z3764⟩,⟨Z522,(R u127 (R u95 Z1589 95) 127),Z2690,Z3951⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1875,Z2966,(R Z4036 u91 91)⟩,⟨Z1053,(R u98 Z2158 98),Z3456,Z4109⟩⟩,⟨⟨(R u65 Z129 65),Z1438,Z2377,Z3830⟩,⟨(R Z588 u16 16),Z1643,Z2736,Z3969⟩,⟨Z822,(R u40 (R u34 Z1906 34) 40),(R u63 (R u59 Z3024 59) 63),Z4052⟩,⟨(R u82 Z1115 82),Z2224,Z3521,Z4125⟩⟩,⟨⟨Z282,(R u95 Z1485 95),Z2538,Z3881⟩,⟨Z633,(R u98 Z1732 98),Z2789,Z3992⟩,⟨(R u82 Z907 82),(R u40 Z2014 40),(R (R Z3118 u123 123) u128 128),Z4069⟩,⟨Z1167,Z2261,Z3617,Z4144⟩⟩,⟨⟨(R u65 Z443 65),Z1528,(R Z2617 u55 55),Z3933⟩,⟨Z670,Z1782,(R (R Z2911 u104 104) u128 128),Z4019⟩,⟨(R Z964 u91 91),Z2102,(R (R Z3225 u125 125) u128 128),Z4090⟩,⟨(R Z1283 u91 91),Z2311,Z3686,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u59 Z1357 59),Z2362,Z3792⟩,⟨Z531,(R u95 (R Z1600 u91 91) 95),Z2696,Z3956⟩,⟨(R u95 Z756 95),Z1882,Z2994,(R Z4040 u91 91)⟩,⟨Z1065,(R u59 Z2173 59),Z3463,Z4113⟩⟩,⟨⟨(R u1 Z211 1),Z1447,Z2381,Z3850⟩,⟨Z614,Z1659,(R (R Z2750 u119 119) u125 125),Z3973⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1938 98),(R u63 (R u59 Z3031 59) 63),Z4056⟩,⟨Z1129,Z2236,Z3540,Z4129⟩⟩,⟨⟨Z344,Z1501,(R u34 (R u18 Z2560 18) 34),Z3921⟩,⟨Z652,(R u98 Z1739 98),Z2799,Z3996⟩,⟨(R u82 Z914 82),(R u40 Z2025 40),(R (R Z3122 u123 123) u128 128),Z4074⟩,⟨Z1215,Z2268,Z3632,Z4150⟩⟩,⟨⟨(R u65 Z450 65),Z1536,(R (R Z2642 u119 119) u123 123),Z3937⟩,⟨(R (R Z695 u6 6) u16 16),Z1792,(R u59 Z2916 59),Z4023⟩,⟨(R u18 Z985 18),Z2112,Z3317,Z4094⟩,⟨(R u18 Z1299 18),(R (R Z2326 u111 111) u125 125),Z3726,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1400,Z2367,Z3806⟩,⟨Z547,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2706,Z3960⟩,⟨(R u95 Z767 95),Z1892,Z3001,(R Z4044 u91 91)⟩,⟨Z1076,Z2198,Z3488,Z4117⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1471 u31 31) u61 61),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3864⟩,⟨Z621,(R u34 (R u1 Z1669 1) 34),Z2755,Z3977⟩,⟨(R u82 (R u65 Z864 65) 82),Z1958,(R u59 Z3042 59),Z4061⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2252,Z3591,Z4134⟩⟩,⟨⟨(R Z349 u72 72),Z1506,(R u98 (R u82 Z2586 82) 98),Z3925⟩,⟨Z657,Z1746,Z2859,Z4006⟩,⟨Z924,Z2070,(R (R Z3199 u61 61) u64 64),Z4078⟩,⟨(R Z1229 u72 72),Z2276,Z3641,Z4154⟩⟩,⟨⟨Z498,Z1541,Z2647,Z3942⟩,⟨Z718,(R u98 Z1827 98),Z2948,Z4028⟩,⟨(R u82 Z1007 82),(R u34 Z2131 34),Z3327,Z4099⟩,⟨(R u82 Z1319 82),Z2331,Z3738,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1411,Z2371,Z3823⟩,⟨(R Z562 u91 91),(R u95 Z1635 95),(R (R Z2724 u55 55) u61 61),Z3965⟩,⟨Z813,Z1900,Z3016,(R Z4048 u91 91)⟩,⟨(R u82 Z1107 82),(R (R Z2219 u111 111) u123 123),Z3495,Z4121⟩⟩,⟨⟨(R u65 Z237 65),(R u95 Z1476 95),Z2488,Z3874⟩,⟨Z628,(R u98 (R u65 Z1695 65) 98),Z2782,Z3982⟩,⟨(R u82 Z901 82),(R (R (R Z2008 u104 104) u111 111) u119 119),(R u59 Z3081 59),Z4065⟩,⟨(R u95 Z1160 95),Z2256,Z3602,Z4138⟩⟩,⟨⟨(R u1 Z420 1),Z1513,(R u59 Z2603 59),Z3929⟩,⟨Z663,Z1778,(R (R Z2907 u119 119) u128 128),Z4014⟩,⟨Z941,Z2093,Z3221,Z4082⟩,⟨Z1268,(R (R Z2300 u47 47) u61 61),Z3665,Z4158⟩⟩,⟨⟨Z513,Z1547,Z2679,Z3946⟩,⟨Z722,Z1852,(R (R Z2961 u123 123) u125 125),Z4032⟩,⟨Z1027,(R u98 Z2151 98),Z3339,Z4105⟩,⟨(R u82 Z1329 82),Z2341,Z3758,(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u59 Z1350 59),Z2358,Z3765⟩,⟨Z524,(R u127 (R u95 Z1594 95) 127),Z2691,Z3952⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),Z1877,Z2978,(R Z4037 u91 91)⟩,⟨Z1058,(R u98 Z2160 98),Z3458,Z4110⟩⟩,⟨⟨(R u65 Z130 65),Z1439,Z2378,Z3831⟩,⟨Z594,Z1644,(R (R Z2747 u119 119) u125 125),Z3970⟩,⟨(R Z824 u72 72),(R u40 (R u34 Z1917 34) 40),(R u63 (R u59 Z3025 59) 63),Z4053⟩,⟨(R u82 Z1120 82),Z2229,Z3524,Z4126⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u95 Z1487 95),Z2539,Z3918⟩,⟨Z634,(R u98 Z1735 98),Z2793,Z3993⟩,⟨(R u82 Z909 82),(R u40 Z2019 40),(R (R Z3119 u123 123) u128 128),Z4070⟩,⟨(R u95 Z1169 95),Z2265,Z3618,Z4145⟩⟩,⟨⟨(R u65 Z446 65),Z1530,Z2623,Z3934⟩,⟨Z671,Z1789,Z2912,Z4020⟩,⟨(R Z965 u91 91),Z2103,(R (R Z3226 u125 125) u128 128),Z4091⟩,⟨Z1286,Z2320,Z3688,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u59 Z1361 59),Z2363,Z3800⟩,⟨Z542,Z1606,Z2697,Z3957⟩,⟨(R u95 Z758 95),Z1886,Z2995,(R Z4041 u91 91)⟩,⟨Z1069,(R u59 Z2180 59),Z3464,Z4114⟩⟩,⟨⟨(R u1 Z212 1),Z1453,Z2435,Z3854⟩,⟨Z618,(R u34 (R u1 Z1663 1) 34),(R Z2751 u125 125),Z3974⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1948 98),(R u63 (R u59 Z3035 59) 63),Z4058⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2242,Z3542,Z4130⟩⟩,⟨⟨Z345,Z1502,(R u34 (R u18 Z2561 18) 34),Z3922⟩,⟨Z653,(R u98 Z1740 98),Z2802,Z3998⟩,⟨(R u82 (R Z916 u66 66) 82),(R u40 (R u8 Z2027 8) 40),Z3177,Z4075⟩,⟨Z1217,Z2269,Z3633,Z4151⟩⟩,⟨⟨(R u65 Z452 65),Z1538,(R Z2644 u123 123),Z3938⟩,⟨Z701,Z1794,Z2922,Z4024⟩,⟨(R u82 Z997 82),Z2115,Z3318,Z4095⟩,⟨(R u18 Z1303 18),(R (R Z2328 u111 111) u125 125),Z3730,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1401,Z2368,Z3808⟩,⟨Z551,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z2710,Z3962⟩,⟨(R Z772 u111 111),Z1893,Z3003,(R Z4045 u91 91)⟩,⟨(R u18 Z1081 18),Z2200,Z3489,Z4118⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1473 u31 31) u61 61),(R (R Z2484 u111 111) u128 128),Z3866⟩,⟨Z622,(R u98 (R u65 Z1689 65) 98),Z2761,Z3978⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z1984 u7 7) u47 47) u55 55),Z3071,Z4062⟩,⟨Z1156,Z2253,Z3594,Z4135⟩⟩,⟨⟨(R Z350 u72 72),Z1507,(R u98 (R u82 Z2587 82) 98),Z3926⟩,⟨Z658,Z1763,(R (R (R Z2881 u24 24) u55 55) u64 64),Z4008⟩,⟨Z934,Z2076,(R (R Z3200 u61 61) u64 64),Z4079⟩,⟨(R Z1231 u72 72),Z2281,Z3644,Z4155⟩⟩,⟨⟨Z504,Z1542,Z2665,Z3943⟩,⟨Z719,(R u98 Z1828 98),Z2958,Z4029⟩,⟨(R u82 Z1009 82),(R u34 Z2134 34),Z3328,Z4100⟩,⟨(R u82 Z1323 82),Z2332,Z3739,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1413,Z2374,Z3826⟩,⟨(R Z564 u91 91),(R u95 Z1637 95),(R (R Z2726 u55 55) u61 61),Z3966⟩,⟨Z815,Z1901,Z3017,(R Z4049 u91 91)⟩,⟨(R u82 Z1109 82),(R (R Z2221 u111 111) u123 123),Z3496,Z4122⟩⟩,⟨⟨(R u65 Z238 65),Z1478,Z2512,Z3875⟩,⟨Z630,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z2783,(R Z3983 u91 91)⟩,⟨(R u82 Z902 82),(R (R (R Z2009 u104 104) u111 111) u119 119),(R Z3097 u64 64),Z4066⟩,⟨Z1161,Z2257,Z3613,Z4139⟩⟩,⟨⟨(R u1 Z424 1),Z1515,(R u59 Z2609 59),Z3930⟩,⟨Z664,Z1779,(R (R Z2908 u104 104) u119 119),Z4016⟩,⟨Z950,Z2094,Z3222,Z4084⟩,⟨Z1271,(R (R Z2302 u47 47) u61 61),Z3670,Z4160⟩⟩,⟨⟨Z517,Z1548,Z2680,Z3948⟩,⟨Z723,Z1866,(R Z2962 u123 123),Z4033⟩,⟨Z1038,(R u98 Z2152 98),Z3341,Z4106⟩,⟨(R u82 Z1332 82),Z2343,Z3759,(R u82 Z1332 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
