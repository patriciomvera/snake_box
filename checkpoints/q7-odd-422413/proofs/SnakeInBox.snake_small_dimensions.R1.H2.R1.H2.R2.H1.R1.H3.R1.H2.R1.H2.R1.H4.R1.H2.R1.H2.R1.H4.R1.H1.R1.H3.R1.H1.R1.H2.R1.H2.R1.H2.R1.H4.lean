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
private def s2400950 : Store4 := (node (node (node (node (node (lf 90119) (lf 1859779) (lf 129758144512170) (lf 475166)) (node (lf 118207768879251) (lf 1695823) (lf 9150688575524852891828) (lf 1876026)) (node (lf 1876141) (lf 66526963769431) (lf 3211559) (lf 14630559834)) (node (lf 12416622771) (lf 8265136760400524181660) (lf 3244397) (lf 12416622771))) (node (node (lf 11208351879) (lf 12027736550504384708614) (lf 132507057873069) (lf 376867)) (node (lf 32437673631771) (lf 63228026216531) (lf 13872496542763149099064) (lf 15704342592)) (node (lf 11879653543) (lf 123709622493337) (lf 3375425) (lf 15435874405)) (node (lf 1368215) (lf 8634112179769926238370) (lf 3187075) (lf 1368215))) (node (node (lf 112710479093899) (lf 15638143177) (lf 16175136944) (lf 15436374118)) (node (lf 121506840682645) (lf 1744981) (lf 139104127525053) (lf 15704342595)) (node (lf 1417261) (lf 120410684874907) (lf 3342667) (lf 133056611369066)) (node (lf 1116994424494424216) (lf 128108608413863) (lf 113259898847256) (lf 1116994424494424216))) (node (node (lf 12013756563) (lf 129206509461643) (lf 133605831098546) (lf 827438)) (node (lf 352291) (lf 1761367) (lf 3277079) (lf 128656685744206)) (node (lf 20267261990) (lf 123709890977997) (lf 3408225) (lf 20267261990)) (node (lf 139100905906333) (lf 136905372803241) (lf 10469531676) (lf 139100905906333)))) (node (node (node (lf 1204359) (lf 1646787) (lf 68727060930667) (lf 13825064990)) (node (lf 14429642899) (lf 13893189774) (lf 991335) (lf 16241279034)) (node (lf 56628003282983) (lf 66526963769369) (lf 3457327) (lf 131956025983066)) (node (lf 12416622741) (lf 9298167940976408625308) (lf 3375473) (lf 12416622741))) (node (node (lf 13356032135) (lf 127008023060679) (lf 139104396091597) (lf 1335360)) (node (lf 32437673615379) (lf 118211795902611) (lf 136905574121688) (lf 16912449600)) (node (lf 15637815465) (lf 136904298930329) (lf 3506497) (lf 16108003440)) (node (lf 66524816023605) (lf 860261) (lf 3416479) (lf 66524816023605))) (node (node (lf 13825597574) (lf 58829979639883) (lf 64329148424243) (lf 16241680498)) (node (lf 8117414157133615939732) (lf 7852466261) (lf 139104060407996) (lf 16241279043)) (node (lf 11879686315) (lf 120960977551514) (lf 3490127) (lf 136355548954736)) (node (lf 1414162721943142426) (lf 127558852591782) (lf 10201374744) (lf 1414162721943142426))) (node (node (lf 15944596496403) (lf 8634058123378647646346) (lf 68727597867061) (lf 16107044910)) (node (lf 1400995) (lf 5839052823) (lf 3359007) (lf 138552290541646)) (node (lf 16107577512) (lf 121510733455517) (lf 3162467) (lf 16107577512)) (node (lf 175926223011896) (lf 9150634525732254580904) (lf 119857237147676) (lf 175926223011896)))) (node (node (node (lf 1335435) (lf 1745097) (lf 68727060930637) (lf 827422)) (node (lf 5973155865) (lf 7584096335) (lf 843863) (lf 1597504)) (node (lf 15503532199) (lf 119311441764505) (lf 3326259) (lf 15033213024)) (node (lf 12416606375) (lf 123709890961569) (lf 3309941) (lf 12416606375))) (node (node (lf 11476770955) (lf 118211393151111) (lf 9298226494919463764140) (lf 14362001443)) (node (lf 120407060603019) (lf 120410953375891) (lf 136904768684216) (lf 14362894422)) (node (lf 58827831877675) (lf 9150593986187708924056) (lf 3195205) (lf 16644874360)) (node (lf 11511308765289616048152) (lf 1908965) (lf 85772107743256) (lf 11511308765289616048152))) (node (node (lf 5570224147) (lf 120410416455883) (lf 134706483716307) (lf 475182)) (node (lf 157232243359766) (lf 16443416787) (lf 3260675) (lf 16912449603)) (node (lf 12685025453) (lf 53332555817037) (lf 3277145) (lf 138555109113976)) (node (lf 35738222026781) (lf 66528037642281) (lf 131951596797976) (lf 35738222026781))) (node (node (lf 954862087250813074) (lf 7315497035) (lf 136905641320629) (lf 524346)) (node (lf 10773348927599370633250) (lf 119311441649815) (lf 3490079) (lf 15369683030)) (node (lf 133602810945683) (lf 139103322218709) (lf 3211625) (lf 133602810945683)) (node (lf 1597507) (lf 1630362445917470794) (lf 128653330300956) (lf 1597507)))) (node (node (node (lf 873787397950750854) (lf 1876181) (lf 110016824868412175078228012) (lf 16107044894)) (node (lf 972865490711134356) (lf 794701) (lf 8121131097) (lf 15033172032)) (node (lf 1384489) (lf 136903762043081) (lf 3473723) (lf 131956428636256)) (node (lf 12416508055) (lf 15101264032) (lf 3309943) (lf 12416508055))) (node (node (lf 11476885643) (lf 8486430125394151096454) (lf 202317723697256) (lf 15033172003)) (node (lf 1279072875734867994) (lf 8043744303020015894674) (lf 1711436585662906428) (lf 15033983072)) (node (lf 90068884532266470469812234) (lf 1558296054712582170) (lf 3342661) (lf 133056342933606)) (node (lf 16711622825) (lf 6913024039) (lf 10201022488) (lf 16711622825))) (node (node (lf 10403094675) (lf 120410282221707) (lf 134156727894226) (lf 13825065006)) (node (lf 123705863938201) (lf 14564368533) (lf 3514795) (lf 123159127523406)) (node (lf 15906349229) (lf 68725987057749) (lf 3490139) (lf 15906349229)) (node (lf 68723839311925) (lf 132506789404841) (lf 10469228572) (lf 68723839311925))) (node (node (lf 17044108140551) (lf 13758980237) (lf 139104933028053) (lf 14362001466)) (node (lf 1417385) (lf 118761685827734) (lf 3227941) (lf 133055269191766)) (node (lf 3825639475) (lf 139103322218653) (lf 3441003) (lf 3825639475)) (node (lf 811075) (lf 130307900334283) (lf 138548935098396) (lf 811075))))) (node (node (node (node (lf 548871) (lf 630851) (lf 129758144315562) (lf 524318)) (node (lf 10268893319) (lf 183623744045126) (lf 9298262528114529304756) (lf 15435874362)) (node (lf 1876149) (lf 53332287348761) (lf 3244331) (lf 15369715802)) (node (lf 12685058227) (lf 9298167940976811344028) (lf 3309933) (lf 12685058227))) (node (node (lf 13355835527) (lf 118211393167559) (lf 139104127639757) (lf 1335342)) (node (lf 50029859676187) (lf 102158438002440724053245970) (lf 136905641238745) (lf 16107044928)) (node (lf 12416524455) (lf 136903762026649) (lf 3408193) (lf 15436914790)) (node (lf 101167016493206) (lf 8929260084949279064226) (lf 3219847) (lf 101167016493206))) (node (node (lf 112161729912970) (lf 127557845983430) (lf 1990771) (lf 15704809578)) (node (lf 121506840682637) (lf 5973385299) (lf 139104597410012) (lf 15705071722)) (node (lf 4094009387) (lf 120960977617098) (lf 3359055) (lf 136355146301546)) (node (lf 1414163272303001642) (lf 127008828350631) (lf 117657945423896) (lf 1414163272303001642))) (node (node (lf 14161240211) (lf 129207314768011) (lf 2007157) (lf 1876014)) (node (lf 417827) (lf 5973401683) (lf 3375389) (lf 131955220676686)) (node (lf 166029410254886) (lf 139103322218715) (lf 3490145) (lf 166029410254886)) (node (lf 103915929829532) (lf 132506789159081) (lf 13087506460) (lf 103915929829532)))) (node (node (node (lf 1335431) (lf 1679555) (lf 62129722712141) (lf 14362001438)) (node (lf 14429642887) (lf 13893157006) (lf 991319) (lf 16643981370)) (node (lf 56628003266567) (lf 12691900403601495457816) (lf 3506479) (lf 133055537627226)) (node (lf 16443187381) (lf 1843297) (lf 3457393) (lf 16443187381))) (node (node (lf 204807) (lf 118210990497927) (lf 139104396091565) (lf 1335363)) (node (lf 32437673615371) (lf 133605361361107) (lf 136905574121656) (lf 13825065027)) (node (lf 15637881001) (lf 136903761928345) (lf 3522881) (lf 16241279077)) (node (lf 35737953443865) (lf 893029) (lf 3506557) (lf 35737953443865))) (node (node (lf 1204243) (lf 99739700883462732043010058) (lf 7718330451) (lf 16643981347)) (node (lf 8117414157133615939724) (lf 7852499029) (lf 1139544861982818492) (lf 16241942642)) (node (lf 12684992683) (lf 120410617757850) (lf 3539279) (lf 138554572243056)) (node (lf 1548349) (lf 127008761233574) (lf 15369175064) (lf 1548349))) (node (node (lf 86321931657363) (lf 1679437) (lf 112434528969722038816768052) (lf 16241279022)) (node (lf 1466531) (lf 12617969311018801217558) (lf 3408159) (lf 119861129461846)) (node (lf 1466419) (lf 139103053766861) (lf 3309923) (lf 1466419)) (node (lf 175926223011896) (lf 9150666052578913616040) (lf 123155772080156) (lf 175926223011896)))) (node (node (node (lf 1597579) (lf 1876169) (lf 68727060930605) (lf 1875998)) (node (lf 119307280507029) (lf 794703) (lf 1684412238985478230) (lf 13825065024)) (node (lf 127004935774343) (lf 123709622509769) (lf 3211577) (lf 15369764960)) (node (lf 12416606359) (lf 15101296856) (lf 3342709) (lf 12416606359))) (node (node (lf 10403045515) (lf 127007486173319) (lf 9298240007367613317292) (lf 14362632278)) (node (lf 85772310036618) (lf 133605092909203) (lf 2072701) (lf 14630469699)) (node (lf 32438747488267) (lf 1794139) (lf 3227973) (lf 16913309820)) (node (lf 12416622745) (lf 1941733) (lf 10200793112) (lf 12416622745))) (node (node (lf 3422773267) (lf 129206509478091) (lf 134706483716275) (lf 524334)) (node (lf 157232243359766) (lf 14295916693) (lf 3326211) (lf 16913031292)) (node (lf 11879686285) (lf 68725987057755) (lf 3359067) (lf 11879686285)) (node (lf 68723839311931) (lf 13282196222757368004648) (lf 133051108442136) (lf 68723839311931))) (node (node (lf 954862087519248530) (lf 893005) (lf 139104664576213) (lf 548922)) (node (lf 1384611) (lf 118211661586583) (lf 3522847) (lf 126458199326806)) (node (lf 16308920467) (lf 123709890928797) (lf 3342697) (lf 16308920467)) (node (lf 581699) (lf 1630362445917470762) (lf 131951865233436) (lf 581699)))) (node (node (node (lf 1105927) (lf 1026937276964864194) (lf 110016824881924623227781164) (lf 16241279006)) (node (lf 972878684850667668) (lf 925793) (lf 8121131065) (lf 827456)) (node (lf 3825541159) (lf 119311441666201) (lf 3506491) (lf 133055940280416)) (node (lf 1466535) (lf 1859683) (lf 3342711) (lf 1466535))) (node (node (lf 13624369291) (lf 8486466154191170060422) (lf 16175169768) (lf 15033720928)) (node (lf 88521223397525) (lf 8929188018558074372242) (lf 1711436585126035516) (lf 1876163)) (node (lf 129204227498123) (lf 1558295504352788506) (lf 3342663) (lf 136354877866086)) (node (lf 16711622809) (lf 6912794663) (lf 10201071640) (lf 16711622809))) (node (node (lf 10403111059) (lf 129206375243915) (lf 134156727894194) (lf 14362001454)) (node (lf 10805805208) (lf 16443482325) (lf 3547567) (lf 13825253454)) (node (lf 15906218125) (lf 68725987057741) (lf 3539291) (lf 15906218125)) (node (lf 68723839311917) (lf 136904835915977) (lf 10469359644) (lf 68723839311917))) (node (node (lf 47830836387863) (lf 15906611405) (lf 139104933028021) (lf 14630469690)) (node (lf 1482921) (lf 118211594469526) (lf 3309861) (lf 136353804124246)) (node (lf 7852171315) (lf 139103053717661) (lf 3457387) (lf 7852171315)) (node (lf 1630403) (lf 130307900334251) (lf 286750) (lf 1630403))))) (node (node (node (node (lf 9518817198302440800262) (lf 696387) (lf 129207784521898) (lf 548894)) (node (lf 118207768879239) (lf 13893189830) (lf 9298276040562678857908) (lf 15704342586)) (node (lf 1026919682631073954) (lf 66526963769429) (lf 3359023) (lf 126458467762266)) (node (lf 16443154611) (lf 9298167940976811278492) (lf 3342701) (lf 16443154611))) (node (node (lf 11208417415) (lf 127007486189767) (lf 139104127639725) (lf 475171)) (node (lf 50029725442067) (lf 120410953392339) (lf 136905641238713) (lf 16241279040)) (node (lf 15637749927) (lf 136904298930377) (lf 3440961) (lf 15705350250)) (node (lf 1515577) (lf 8929278099347788546210) (lf 3375485) (lf 1515577))) (node (node (lf 9597698182) (lf 1663051) (lf 7852679251) (lf 16107462768)) (node (lf 6936696433977169445004) (lf 7852433491) (lf 139104597409980) (lf 16107044931)) (node (lf 7315234859) (lf 990912328639266970) (lf 3408207) (lf 138554169589866)) (node (lf 1414163272303001626) (lf 127558852821190) (lf 119856968712216) (lf 1414163272303001626))) (node (node (lf 14161436819) (lf 8043708269824413548682) (lf 68727597867123) (lf 15435874350)) (node (lf 811043) (lf 5973401623) (lf 3391773) (lf 133054732320846)) (node (lf 11879678120) (lf 123709890977949) (lf 3514795) (lf 11879678120)) (node (lf 138551150149804) (lf 136904835670185) (lf 113260167282716) (lf 138551150149804)))) (node (node (node (lf 1597575) (lf 1745091) (lf 62129722712109) (lf 14630469662)) (node (lf 963853893275631750) (lf 6510207053) (lf 942183) (lf 16912449594)) (node (lf 10847144904496058220550) (lf 123709622509781) (lf 3522863) (lf 136354072559706)) (node (lf 16443220149) (lf 6510321753) (lf 3482023) (lf 16443220149))) (node (node (lf 1138699) (lf 127007083520135) (lf 9298240007368016167116) (lf 1597603)) (node (lf 50031738740763) (lf 133604958691475) (lf 136905573990584) (lf 13826023502)) (node (lf 1400875) (lf 8265118743802991411352) (lf 3547567) (lf 16242221170)) (node (lf 66524816023593) (lf 958565) (lf 3539325) (lf 66524816023593))) (node (node (lf 1812127763) (lf 99740291179273090748661770) (lf 7718199347) (lf 16644333688)) (node (lf 8117414155484147122316) (lf 14564368595) (lf 3162371) (lf 16643981379)) (node (lf 11611234445) (lf 1810525) (lf 3162451) (lf 136355683172466)) (node (lf 35738222026805) (lf 1908841) (lf 126454038577176) (lf 35738222026805))) (node (node (lf 99516071190675) (lf 630859) (lf 139104933028083) (lf 16643981358)) (node (lf 1859747) (lf 119311441748167) (lf 3440927) (lf 123159664394326)) (node (lf 11289920812058490978322) (lf 121510733389981) (lf 3342691) (lf 11289920812058490978322)) (node (lf 21475369020) (lf 1925227) (lf 15369207836) (lf 21475369020)))) (node (node (node (lf 1335443) (lf 1745101) (lf 68726792233005) (lf 15435874334)) (node (lf 119307817394327) (lf 925775) (lf 2039929) (lf 14362001472)) (node (lf 15503515783) (lf 136904298930391) (lf 3359035) (lf 126458870415456)) (node (lf 1515687) (lf 123709823844512) (lf 3252619) (lf 1515687))) (node (node (lf 11476787339) (lf 127008023044231) (lf 1974385) (lf 14630469667)) (node (lf 119857170497674) (lf 133605361344659) (lf 1711436585663037532) (lf 14631329882)) (node (lf 58827831894059) (lf 1558296054712647754) (lf 3260741) (lf 128658296356966)) (node (lf 16711622837) (lf 2007269) (lf 10200834072) (lf 16711622837))) (node (node (lf 5570453523) (lf 113813212455051) (lf 134706483585203) (lf 548910)) (node (lf 19193389082) (lf 14832836821) (lf 3350935) (lf 117661569302606)) (node (lf 15906250925) (lf 53332555816989) (lf 3391835) (lf 15906250925)) (node (lf 68723570860077) (lf 136905372803303) (lf 136349643374616) (lf 68723570860077))) (node (node (lf 1237015) (lf 14832738507) (lf 139104664576181) (lf 1597498)) (node (lf 1417379) (lf 118761685926086) (lf 3178789) (lf 128657222615126)) (node (lf 1089970077883973778) (lf 139103322218701) (lf 3359083) (lf 1089970077883973778)) (node (lf 614467) (lf 1630362445917274154) (lf 133051376877596) (lf 614467)))) (node (node (node (lf 2617434119) (lf 1630279) (lf 139104396091627) (lf 16643981342)) (node (lf 972878685320454294) (lf 1728595) (lf 8121032761) (lf 1876032)) (node (lf 7046766631) (lf 136903762043033) (lf 3522875) (lf 136354475212896)) (node (lf 1466519) (lf 106994141352965631956762658) (lf 3424633) (lf 1466519))) (node (node (lf 13624500363) (lf 14564270279) (lf 132506990739632) (lf 1876131)) (node (lf 103914654638235) (lf 8929206032956583854226) (lf 139104664527069) (lf 15435874371)) (node (lf 94569476931722) (lf 121510733439179) (lf 3162443) (lf 138553901154406)) (node (lf 136901614280857) (lf 128108608643271) (lf 10201096216) (lf 136901614280857))) (node (node (lf 12013723795) (lf 129207314800843) (lf 134156727763122) (lf 14630469678)) (node (lf 15033704600) (lf 16443416725) (lf 3383707) (lf 15369617486)) (node (lf 166029410254886) (lf 68725987057693) (lf 3318163) (lf 166029410254886)) (node (lf 68723839311901) (lf 136904835915945) (lf 10469457948) (lf 68723839311901))) (node (node (lf 10256777027746147745798) (lf 15906480269) (lf 136905641074869) (lf 15033172026)) (node (lf 1876137) (lf 1777753) (lf 3326245) (lf 138552827412566)) (node (lf 4094107701) (lf 139103053652125) (lf 3506539) (lf 4094107701)) (node (lf 1663171) (lf 130307900137643) (lf 1335326) (lf 1663171))))) (node (node (node (node (lf 1138823) (lf 1459221260487196738) (lf 1941613) (lf 1597470)) (node (lf 14429659287) (lf 113813011087502) (lf 991347) (lf 16107044922)) (node (lf 1368103) (lf 53332287332377) (lf 3408175) (lf 128657491050586)) (node (lf 12685090997) (lf 9298154428528259072156) (lf 3285391) (lf 12685090997))) (node (node (lf 13355901063) (lf 113812943986823) (lf 130307900154029) (lf 1335354)) (node (lf 50031738724379) (lf 133605092925651) (lf 136904835801273) (lf 16643981376)) (node (lf 12416589993) (lf 123709622395033) (lf 3473729) (lf 16107044965)) (node (lf 35737953542169) (lf 827491) (lf 3391869) (lf 35737953542169))) (node (node (lf 13825597578) (lf 50033081294923) (lf 7852679219) (lf 16241279011)) (node (lf 8117288054694580748428) (lf 5704933397) (lf 139104597278908) (lf 16107724912)) (node (lf 7315365933) (lf 120960977617050) (lf 3457359) (lf 133057014022256)) (node (lf 1414163272302936090) (lf 127558852821158) (lf 123155503644696) (lf 1414163272302936090))) (node (node (lf 7748434236364146507923) (lf 8634004080183119200394) (lf 68727597867093) (lf 15704342574)) (node (lf 1368227) (lf 5839151127) (lf 3522845) (lf 136353267253326)) (node (lf 16107577516) (lf 139103053766869) (lf 3539297) (lf 16107577516)) (node (lf 175926223011896) (lf 8855486620552901755048) (lf 117658213859356) (lf 175926223011896)))) (node (node (node (lf 1204363) (lf 1679561) (lf 68726792478797) (lf 15033171998)) (node (lf 1253401) (lf 7583948877) (lf 942167) (lf 548928)) (node (lf 11342766215) (lf 136903762043093) (lf 3162419) (lf 138553095848026)) (node (lf 1515699) (lf 193520556802136) (lf 3539313) (lf 1515699))) (node (node (lf 2885902347) (lf 127008023109831) (lf 8855504637150434525356) (lf 13825761358)) (node (lf 120407060603027) (lf 133605361377491) (lf 1121530463204868280) (lf 14362001475)) (node (lf 32438747504683) (lf 9150562459341049888920) (lf 3178821) (lf 16643981413)) (node (lf 66524816023577) (lf 1876195) (lf 3383707) (lf 66524816023577))) (node (node (lf 3422740499) (lf 99740291233316286277107722) (lf 63228563054643) (lf 16912769148)) (node (lf 8117414157133615890572) (lf 14832804051) (lf 3187075) (lf 16644595832)) (node (lf 15906218155) (lf 53332555817045) (lf 3424599) (lf 138554706460786)) (node (lf 35738222026797) (lf 66528037642343) (lf 128653061865496) (lf 35738222026797))) (node (node (lf 117108525703317) (lf 6241755211) (lf 136905641320661) (lf 16912449582)) (node (lf 434221) (lf 119311441748119) (lf 3473695) (lf 14362124374)) (node (lf 16308936883) (lf 139103053766813) (lf 3178857) (lf 16308936883)) (node (lf 21475369016) (lf 59930564976683) (lf 126454307012636) (lf 21475369016)))) (node (node (node (lf 1597587) (lf 1876173) (lf 110016382146554406048989228) (lf 15704342558)) (node (lf 828750302635278484) (lf 7584096333) (lf 8121131113) (lf 14630469696)) (node (lf 1035920284480454790) (lf 123709622509721) (lf 3391803) (lf 128657893703776)) (node (lf 1515671) (lf 15101296800) (lf 3277175) (lf 1515671))) (node (node (lf 13624270987) (lf 7896134315035445444742) (lf 7584194665) (lf 14631067738)) (node (lf 10478164998020038606868) (lf 8929206034056162730178) (lf 1711436585663037500) (lf 15033172035)) (node (lf 58827026554891) (lf 1558296054712647706) (lf 3293509) (lf 131956831289446)) (node (lf 12416524441) (lf 1892455) (lf 10200924184) (lf 12416524441))) (node (node (lf 10134659219) (lf 129207314784459) (lf 133605898215603) (lf 1597486)) (node (lf 19193389078) (lf 16443449557) (lf 3482023) (lf 119860592590926)) (node (lf 12684992653) (lf 68725718605853) (lf 3473755) (lf 12684992653)) (node (lf 68723570860061) (lf 132506789404873) (lf 138548666662936) (lf 68723570860061))) (node (node (lf 17044108140563) (lf 15906480331) (lf 134706483601589) (lf 13825065018)) (node (lf 1482915) (lf 118761685926038) (lf 3195173) (lf 131955757547606)) (node (lf 1482805) (lf 123709890863261) (lf 3391851) (lf 1482805)) (node (lf 680003) (lf 1630361895557480490) (lf 136349911810076) (lf 680003)))) (node (node (node (lf 10134610055) (lf 47834057990151) (lf 132507057873101) (lf 16912449566)) (node (lf 1269787) (lf 50033618231379) (lf 8120901689) (lf 15435874368)) (node (lf 7046897705) (lf 136904298930389) (lf 3350935) (lf 138553498501216)) (node (lf 12013854871) (lf 133606435250403) (lf 3449251) (lf 12013854871))) (node (node (lf 7453250302387237781643) (lf 15638012103) (lf 16175169712) (lf 15435874339)) (node (lf 121506840682651) (lf 8929206034056095482002) (lf 139104664527037) (lf 15436636262)) (node (lf 128654337392778) (lf 121510733373595) (lf 3244363) (lf 131957099724906)) (node (lf 136901614182553) (lf 128108608643239) (lf 13087473688) (lf 136901614182553))) (node (node (lf 14161207443) (lf 120410416439435) (lf 1099011914909499570) (lf 15033172014)) (node (lf 319523) (lf 9003002018649834406036) (lf 3162391) (lf 126457662455886)) (node (lf 20267261994) (lf 123709890978005) (lf 3375457) (lf 20267261994)) (node (lf 139100905971869) (lf 136905372803273) (lf 10469507100) (lf 139100905971869))) (node (node (lf 10268893331) (lf 1062970472097464460) (lf 9298276040563618513076) (lf 827450)) (node (lf 1482925) (lf 48934106603545) (lf 3162407) (lf 123159932829786)) (node (lf 7852236853) (lf 9298167940976811344076) (lf 3539307) (lf 7852236853)) (node (lf 1728707) (lf 129758144512202) (lf 376862) (lf 1728707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10623a9c2af05e9 0xa4437347558756 0x13a23abc7490e3a 0x1d6629084e98b5e) (w 0xd4144475b81a6 0x1d7e0a6827e8ebb 0x14823b0c3090b99 0x1d640f647638b5e)) (q (w 0x1c6418485d08ecb 0x2b406947678e92 0x1dae01a80448ed3 0x7bc295c4db0a55) (w 0x1cec3b087148edb 0x7bc26c85288ec3 0x167c2ce476f89e2 0xa2a3b8c5250b3b))) (q (q (w 0x2b433e4773803e 0x1dde1cf83c48eeb 0x14123bcc31b0435 0x2b4341477b8b5e) (w 0x13a42af477d8e0a 0x14562d785148eff 0x18623c0c29b0e6d 0x1d8c28247838536)) (q (w 0x1e1e12e83428f0b 0xa123c4c2f30509 0x4941f5478b845e 0x1e3e14d87168f1b) (w 0xa2a3c8c5af0b11 0xcc1444793806e 0x1e5e12f83490f2b 0x1602279c4db09e5)))) (q (q (q (w 0x106620c84f90b2a 0xffa2c0c29b0e39 0x1dec2c4479988a2 0x1e76010828a8f37) (w 0x141626e850502bd 0x1e7e284858d09dd 0x1a1a3d0c1d10be5 0x1a8a3d1c67d0536)) (q (w 0x122c37947a58536 0x124437d47a78912 0x3523d4c7a70e76 0x122c32d47ab815a) (w 0x57a3d7c66d0f5b 0x17fc30087b1826a 0x1c2c1cf87048f67 0x143a3dac4870912))) (q (q (w 0x3c40b684f50b42 0x1ede0e981e88a1f 0x10e23dcc18b0909 0x53c26243d187a2) (w 0x145429047bb8296 0x1efe20e843a8f7b 0x11723e0c31d0961 0x1d6406b47c388da)) (q (w 0xc9c1cc47c583da 0x1ac431980188f8f 0x158e2b285628f93 0x16342a347cb8a52) (w 0x15262b285488f9b 0x16a429147cf8a16 0x1f4e0f687d18b4e 0x157c3eac5af0aa5))))) (q (q (q (q (w 0x1f6626c851a8faf 0x13ac3edc5a90a2d 0x1f663ec85588fbb 0x18de35a86370031) (w 0x623efc7d50b49 0x623f0c64f0da6 0x62314c6910c52 0x6231dc63b0d72)) (q (w 0x14e2313c6750c4e 0x1f8e27e820709aa 0x1f961ba83710435 0x1f9e1b582510691) (w 0xe5a3bcc3110ef1 0x135c28447e986c6 0x1fae29381610a13 0xecc1da81e30989))) (q (q (w 0x2ca3f6c1010206 0x623f7c013002e 0xd0a31ec21b0c7a 0x7123f8c1fd03fe) (w 0xed426147f382d6 0x167c2a747f58766 0x1bf424587508a9f 0x143626d850c8b3f)) (q (w 0x169a3fbc36b0435 0x136427847f98b52 0x1bb4245871c89b3 0x1bc4319810489e3) (w 0x1fee29782068c67 0x1ff61d983b50989 0x193e399864f0209 0x1ffe33c848b0d15)))) (q (q (q (w 0x2006305848b0c39 0x135607884d509f9 0x116a27ec46d0959 0x7b2401c3af076a) (w 0xac417b48058f96 0x7ec0ff82fa900f 0x1a9c24386a49013 0x1a5424786a49017)) (q (w 0x203e0308018901b 0x116a20cc41901e1 0xe7c200481188da 0x20563f581ec9027) (w 0x15522a1c5af0a85 0x1f941c948178b52 0xa2a40cc4b107be 0x11b4254481b845e))) (q (q (w 0x207e3e684ee903b 0x208637b83d50de5 0x112411c3d90791 0xa2c1428825806e) (w 0x20a60fd823a904f 0xa140fe82750435 0x122c378482b872e 0x97c1a1482d8e62)) (q (w 0x74c0e885f8905f 0x1a0c0e885ee9063 0x17d40e886889067 0x176c0ee866e906b) (w 0x7ec10083ca906f 0x20ee3b780d69073 0x20f631186570031 0x18be356862f0031)))))) (q (q (q (q (q (w 0x20fe1d783b508b1 0x21060b0879f01ad 0x45a421c2a905ed 0x494220411781ce) (w 0x123437c48458242 0x2842f748478922 0x12aa424c6830c2a 0x162a425c3b1076a)) (q (w 0xc0433644d789ae 0xd5c37f458b8cb6 0x100a426c5eb0e3e 0x15d2427c14b02b2) (w 0x8cc14545af8b5e 0x75c09a81c690a3 0x1fae3f581ee90a7 0x15d23cdc79b0871))) (q (q (w 0x15d61f984390f22 0x5923c8c2310515 0x7f41424855824e 0x1f440f5485783f6) (w 0x216e2d785a490b3 0xa2a42ec3b30861 0x14840f5485f804e 0x218e2d084cc90c3)) (q (w 0x2196078800509ea 0x10ea433c13502c5 0x13640684869880e 0x21b629081ec90d7) (w 0x7b2437c1dd03d9 0x12438c15f0f0a 0xa22266c4cf099a 0x16a428344cf84be)))) (q (q (q (w 0x7b243ac51710e7 0x1f4c25c487783a6 0x21ee3de81ea90f3 0x19b23dec7bd038d) (w 0x147243ec68b026a 0x101c25d44db89b6 0x3b41d783a28a3b 0x21fe28a85a48747)) (q (w 0x220601c803b0809 0x1012441c2950e31 0x1b8a442c035006e 0x107420048878536) (w 0x222e20e84c29113 0xd0c3fbc3670fed 0x223e44386d8911b 0xa12448c79b02bd))) (q (q (w 0x16342bd48938446 0x130a28cc519112b 0xfd244bc4c9031a 0x14640e34899826a) (w 0x226e2d485768a33 0x15da44ec3d70875 0xb6c264457790e6 0x7f40ff834a90e7)) (q (w 0x14bc2d0854c913f 0x14f62d0853c8a9b 0x12ea450c25d0695 0xa1434948a38812) (w 0x88c186821a914b 0xbe2453c2fb05ee 0xe4a454c3130446 0x86c455c2cd059e))))) (q (q (q (q (w 0x22be14a86a2915b 0x582458c2af0695 0xd841a4479b8f36 0x22d6111821a9167) (w 0xd0a45bc3610435 0xd841a148b986be 0x22f60eb85de9177 0xbda45fc2d50435)) (q (w 0x4a41f448c1847a 0x86a1f4c43b087e 0xbea461c30d0626 0xb541a348c58462) (w 0xc9410d48c78436 0x70607c81c09193 0x19c2465c275068d 0xb3c10d48cd826a))) (q (q (w 0x12c40c58482919f 0xbb41c948d18952 0x23561af88b691a7 0x59e0b480f902cd) (w 0x15120b4c8c30725 0x12c228bc5170b52 0x4ac1f34545879a 0xa1a46bc4a9095a)) (q (w 0x14240af48d9803e 0x23760fd828491b7 0x12ea46fc3150731 0x14ba26ec4dd0b4a) (w 0x218e103800510c6 0x1c22079c0f30031 0xf3425548e1852a 0x1f8e3f180f091c7)))) (q (q (q (w 0xe82472c2d70985 0x8f411b43a1875e 0x2016402838e91cf 0xe0e1c182150709) (w 0x19a21c2c2af05ed 0x23ae32c88e9852a 0xd1c476c2db08b1 0x97414248ef8556)) (q (w 0x23ce181838e91e3 0x12a247ac363098d 0x12b247bc3e50632 0xbea47cc4a90256) (w 0x22c00c48c19182 0x1dfc1c748fb8112 0xd3447fc0d311fb 0xabc4588343013e))) (q (q (w 0x232e465834a9203 0x34a481c0610165 0x16a4275490580f6 0x7143ee80d4920f) (w 0xe7c22c490983a6 0x24363ee81c69217 0x130a487c31505ed 0x24461b188f502b2)) (q (w 0xd1c1a1803b04cd 0x24560ee81ea9227 0x154a218c27b0861 0xfc226ec33509ba) (w 0xf5422049178812 0x246e172838e9233 0x1da4483c9070aa9 0x86a48ec0ad0672))))))) (q (q (q (q (q (q (w 0x7ba190c3270642 0xc7c4644327835e 0x92405183389193 0x10ec0aa8430923f) (w 0x16342ab44318882 0x284069457b8af6 0x12a41de845e9243 0x12940ca83c69247)) (q (w 0x86c1528264924b 0x8bc17d492783fa 0x24ae1a983389253 0x24b61458021104d) (w 0xe3a3cac03b0f29 0x24be19b87d78fae 0x94c498c42307fd 0x41421083ea9267))) (q (q (w 0x197a49ac47708de 0xa4433449378526 0x24ee1ec83c69273 0x14e4103493d8222) (w 0x24fe14986588a73 0xe3a4a0c121022d 0x15862d385a90ac2 0x11cc3378353096a)) (q (w 0xd341c745a788c6 0x10cc089893a9287 0xa41e34113820a 0x3e449a83c51277) (w 0x116423b84730226 0xbda49ac215073e 0xc3c22e8945833a 0xe4c32f494788de)))) (q (q (q (w 0x252e24486649293 0x251e4a3894d8cda 0x7ac4a7c7d10975 0x74c328495183a6) (w 0xa124aac65312a7 0x251e32b89470476 0xc3c4abc4890cd9 0x19a24acc66505ea)) (q (w 0x1244332495b8536 0x257e248865a92bb 0x251c32b823912b2 0xb6c1c949478cca) (w 0x1dfc069495985ae 0x17413080188eff 0x258617a82f70472 0xfe422c84070b4d))) (q (q (w 0x16342a3828292c7 0xb5c4b189488a8f 0xfe422c865d05b6 0x162e2c589488b1b) (w 0x11bc16d82d70b1a 0xd1a2c6c3f908b2 0x25842c68263101e 0x116423082d705b6)) (q (w 0x251c1fc86570c46 0x251e14886588b1b 0xbda4b1c1d70bb5 0x19b418789658116) (w 0xa124b3c6650912 0x12b24b4c2890046 0x259c4af496b8376 0x23622c6c58d0cca))))) (q (q (q (q (w 0x252246cc8c50462 0x162c16d82d70b4e 0x169e0eb81c48b17 0x25124a4c95d0cb5) (w 0xe7c22c846105ae 0x101c32e858b0b1a 0x116423782db05ae 0x203a2c5c58d073e)) (q (w 0x162c47783430076 0x24d422c846105b6 0x198c311858d073e 0x8e417a458b8cae) (w 0x25a411d458d92ca 0x107c4ad423b850a 0x198c32b858b0436 0x24d601a813c901f))) (q (q (w 0xe4a4b3c31511ad 0x8ec4ab896d862a 0x197c47586650cae 0x9dc20f827b101e) (w 0x162c33186570436 0x25be14a8658901f 0x25c61ee8111078d 0x11840c28105090a)) (q (w 0x109c407839f08b2 0x188c2c5821b0846 0x197a2c5c6570cc6 0x257a407c6690536) (w 0x203c20f821b054e 0x19942c586570cc6 0x25d613d839292e7 0xa9c18a89778436)))) (q (q (q (w 0x25bc469828492f3 0x168429748d38cd2 0x25ba297c2070ad2 0x9dc13d88d30476) (w 0x19a44b9858b0cae 0x234e32b88ac8ad3 0x198c2b489730b16 0x25ee12284dc8ad3)) (q (w 0x25cc2b4841f1159 0x15a62c586570cc6 0x251a297c28f0a5d 0xa9c10d82770f16) (w 0x17fc056892e928f 0x25ce14e83530ca2 0x10141a480390279 0x86c13b827b084e))) (q (q (w 0x12b24bec39f0556 0x116c166897f831e 0x19bc211846d0436 0x188c4be865d12e6) (w 0xe7c2c586570cc6 0x48c25849738ad2 0x196a091c3dd078e 0x162c32b8663128e)) (q (w 0x109c08249478ad2 0x12b416884710436 0x6ec4c0c39f0246 0x188c4a383030b6e) (w 0x15a42c586570cc6 0x188c4be494785fa 0x15a42c586570cc6 0x19a44a3897292fb)))))) (q (q (q (q (q (w 0x3c09e8404928f 0x86c15c8277084e 0x260e0c7845a92e7 0x25cc16682d11302) (w 0x25f44a3865f12f2 0x162c32b86630c46 0x116a4a3c569073e 0x25e6238897382de)) (q (w 0x81a299c533040d 0x25f62c38535052e 0x8da3ebc7d70669 0x26061e283c70052) (w 0xf2a4c2c9350511 0x25da3c6c3c50f1a 0x195c33182a705da 0x256c32f87af0b16))) (q (q (w 0x15a4331839f0f1a 0xf542544947928e 0x9844c2840492ef 0xf2a4c2c39f0032) (w 0x26144c3c2330f3a 0x5bc0824985873e 0x26261cf898107b2 0x108432b86231309)) (q (w 0xa9c168845b1312 0x108420f821b055a 0x195c3318623128e 0x15a62b4839f0b16) (w 0x130a2c5c0ad0bfd 0x1d74201494788da 0x262648a8652930b 0xa24201803511f5)))) (q (q (q (w 0xc5417b858d04a6 0x15a4311895b0cbe 0x23ee33186570436 0x19444adc0ad0391) (w 0x2636129823a9317 0x195c475898f8436 0x22ea475c8fb0cc6 0x4941f348bb84ae)) (q (w 0x11c40b7845c91f7 0x264e0dd832c9323 0xcc24cac0ad0671 0x265e17a82fb010e) (w 0xd0a29bc537040d 0x614242499984ae 0x25324cdc45908c2 0x52449a48eb91d6))) (q (q (w 0x94c2018289087e 0x86c475893f126b 0x188c33186570ad2 0x267618a858c927f) (w 0x24d449f865f12be 0x86c33285690c46 0x24d647586630cae 0x23ac331856907d1)) (q (w 0x2b432848eb926a 0x24fe0a4843e926b 0x622a6c54d040d 0x163402e8961130a) (w 0x188c18782f712ca 0x15942ac49618cae 0x15a44b08948933f 0x23ae475846f08ba))))) (q (q (q (q (w 0x154a4b0c93f0805 0x23ac4a645538ec6 0x5ac096898a8ec7 0x29c32848eb8bfe) (w 0x1be03782de9317 0x163216fc3670985 0xf413249a1861a 0x26124d1c40107fe)) (q (w 0xdc4261498584c2 0x19ba4d3c473134b 0x26a61a683530986 0x130a4d5c16b0385) (w 0x52c09e49ad8fca 0x26c64ac8458935f 0x25b41c984a31301 0x94c264899b1367))) (q (q (w 0x198c4d8821b04ea 0xf44d784590cae 0x1d8c409839f07fe 0x1eba4d8c6230ad2) (w 0x23bc030801912ca 0xb5c23086570c46 0x195c132845908de 0x24aa4dac215007a)) (q (w 0x146c2b285590b16 0xbd22acc8eb0ca2 0x156432e4565845e 0x11cc33789b504ba) (w 0x91422c84611026 0x1d8c2b4839f07fe 0x12e22c5c9b10cbe 0x156433748eb90fe)))) (q (q (q (w 0x95c13a865d0992 0x26c432f858b0436 0x26bc12286570cc6 0xe7c23083ff007a) (w 0x188c2b487631026 0x162e1ea843a8ab3 0x16a4311c4eb01a9 0x198c46945558aaa)) (q (w 0x8041d147638ab2 0xe8607683a08747 0xae20bac0eb02e9 0xed424042b983fe) (w 0x120e1da84828903 0x8da1d2c0ed0749 0x7fc15e423783f6 0x4f6074813c857b))) (q (q (w 0xada132c1fd04c9 0x7fc15d42b783fe 0xafe0ff82be8577 0x11fa11cc1fb0471) (w 0xed43dc447f876a 0x12161da84848f73 0x9a209fc0e9027d 0xecc217426983fa)) (q (w 0x99e0fe8266885f 0xfaa1f3c3b107cd 0xecc21943eb8762 0x10b61d9842c8867) (w 0x26ba469c1fb11cd 0x7cc11048e781d6 0x93e0fa824e8443 0x92a126c1f50499)))))))) (q (q (q (q (q (q (q (w 0x38409c424b83ea 0xf4e1d483d28273 0x5b2235c3ad08d5 0xeac20d416d81c6) (w 0x105e1d584168837 0x432151c1f70545 0x3941ce410d81be 0x38e071850e873b)) (q (w 0x20aa287c809114d 0x212c40c482b841e 0x44e00581129033 0x12269c4d30009) (w 0x13d4078400589a2 0x13d627b80f089a3 0x3c227bc4f901e1 0x14c410340f189f6))) (q (q (w 0x81e29a820689f3 0x124a27dc5970925 0x166c24945318b32 0x13962d484e48927) (w 0x137a273c52d09cd 0x168427f44df8b42 0x13d62d184f489ff 0x13da27cc5a309f1)) (q (w 0x165429944f78b2a 0x162c380048a5b 0x14da103c587040d 0x147c28845338aba) (w 0x134e28f84d28a23 0x62073c0e70031 0x3b400c40f781ee 0x3a6074801881db)))) (q (q (q (w 0x62075c0eb0031 0x18ac00c40f581ea 0x14d62fe80188a3f 0x6229bc6410031) (w 0x191400c455d8c92 0x165632680188b0f 0x41200cc6430031 0x44082400b8016)) (q (w 0x5600a81048023 0xe72082c62d0209 0xe821cec3a703f2 0xebc1d243a78402) (w 0x3b610080ec874b 0x41228fc1f10a3d 0x181c29a41058d76 0x14de35f85368a6b))) (q (q (w 0x161a2aec6cb0ab9 0x1b3c2ca45878d8e 0x6636180188b2b 0x20aa2cbc2a51171) (w 0xecc0894599842e 0x12b40d289888227 0x156c29584890cda 0xddc2ed898b066e)) (q (w 0x255a2cdc393069a 0x19bc2cd8665062a 0x15a43318657135a 0x15643b18665053a) (w 0x9d44b6894c8b43 0x1d8c2b4845107fe 0xd441e45a38ab2 0x168c2d045a98512))))) (q (q (q (q (w 0x7b22d0c65d1292 0x1d7c09e45a38a56 0x100c1b083490072 0x1d8c2b485a104ae) (w 0x17f608a83ca8b43 0x19407582b9046a 0xbb42fe80e88c57 0x116c4d987af0566)) (q (w 0x85401e83930c56 0x22b412b827504a6 0x195c33185591026 0x16842b4839f07fe) (w 0x169e05385a68b43 0x168432b83a108b1 0x198c10d89590bfb 0x198c10d88ab0cae))) (q (q (w 0x2c075462b8cae 0x29c2ed462d8022 0x19061a68377066e 0x1f94337829d0b35) (w 0x195c33286630726 0x19422d459b8c56 0x166c18a86438572 0x195c1d0894d0bfa)) (q (w 0x168432e862b042a 0x17f613d843e8b37 0x2e2322c4291359 0xfa2273c5ad09ce) (w 0x169c32846498852 0x19bc32e85ad09b6 0xe84230816b08da 0x16842cd894d0cae)))) (q (q (q (w 0x12e40ee86528c9b 0xd341bb85db0c9a 0x2534236866f08c6 0x19361c9862b0b36) (w 0x193435dc31512bd 0x12e2326c94d0cca 0x1d7e1a6837712c6 0x1d7c2d287d50c81)) (q (w 0x19bc14e865d0ca2 0x18ac4a6846d0726 0x166e2cd864d08c6 0x19942cd86bb1299) (w 0x255c4b6895e8b37 0xd22320c3610cca 0x1904315464d84b2 0x2840e2459b8b36))) (q (q (w 0x94411d462b83a2 0x1aee06b85fe8c83 0x23b23afc07b01ad 0xb442304763859e) (w 0x151c2ab482b88b6 0xa0c40f80d48a8f 0xb844bf87ae914f 0x22b606a85fe9157)) (q (w 0xa1445cc03704d1 0x251432d48ed8516 0xb3c16d845d1156 0x23243d748ab85aa) (w 0x198c32b8393061a 0x195c331821b1156 0x11040aa885c9157 0x564217485d8876)))))) (q (q (q (q (q (w 0x25264d2842f898e 0xa224a6c1db09a9 0x1f7c19c4957848a 0x75c1ab80a70976) (w 0x258e1ab891e92b3 0xce441b85a30ab5 0xddc2ed898b0ca6 0xe4c12484b3069a)) (q (w 0x20de3e984ba8b47 0x168433385a31155 0x12b40c789228b47 0x12d43d784631247) (w 0x25fe33386690812 0x10ec1ea83bd1335 0x1fe419b829d12fe 0x17fc06a84eb102e))) (q (q (w 0x1e2c14285db1316 0xd3413d827506ee 0x12cc10a86630726 0x262649683c892ff) (w 0x166c2d1897f0cb1 0xae22d1c5a11156 0x121422e497f80be 0x26be0e98764934b)) (q (w 0x914124878b0cb1 0x148427480d49363 0x2b40e989b383d6 0x1da24dbc651136b) (w 0x1ec32881d30eca 0xca432985ff0b6e 0x26da4dcc65b0f5e 0x16dc32985ff035e)))) (q (q (q (w 0x26e418a83170cda 0x2c41e45a38b46 0x11724dbc011002a 0x26ee0b589b9853a) (w 0x24d44dec76501a5 0x17fc32981cb00f6 0x131c1c983290b6e 0xdd432d87af08da)) (q (w 0x26fe45585a30cde 0x13240e589351365 0x16dc3368653035e 0x22ac1ba8393062e) (w 0x26ce4df85a30cde 0x26cc13b878b12dd 0x19a44df88ab0b36 0x1dc425049b38bfe))) (q (q (w 0x118c0e583cd03d6 0x10a44d684c90876 0x16dc32981af1366 0x19b41c982fd062e) (w 0x19bc1ba86630cae 0x25b44df88ab0b46 0x168c3378375137e 0xf5421845a39156)) (q (w 0x10ec20388368ee3 0x5440b2483787aa 0x10ec21f84c907b2 0x22c41e49b38852) (w 0xef417d89bf8112 0x266c14a86690876 0x10dc1f849c18cc6 0x10de48184610736))))) (q (q (q (q (w 0xf3421b843b0cd1 0x14942d7859d0942 0x72c05e81eb0a42 0x27044d684c908c6) (w 0x96412882770cb2 0x232c1a181af048a 0x1ebc18b82af0b6e 0xe5c1c982fd0ca6)) (q (w 0x168433386630cae 0x19741b082150b36 0x10de33688ab0b46 0x1f8a250c95303d5) (w 0x12ec25b81310596 0x6ac32881d3038e 0x1fe429084a1034e 0x241427584e90fb6))) (q (q (w 0x27c31086550cc2 0x9444b744a18692 0x19a420485ff0942 0xd84337826b0cce) (w 0x9dc25085fe8a4b 0x14941ea843b080e 0x194c1c983290b6e 0x199c337836104d6)) (q (w 0x14961b0896c8943 0xe4c05e832901b5 0x9dc2638349072e 0x196c250894708da) (w 0x19741b084370a4a 0x22ac2cd85a10b46 0x128611a82fa886f 0x7aa2cdc7f90971)))) (q (q (q (w 0x1f7c19b459d8a56 0x168e243866c8b43 0x22ae21b86218cd6 0x1376204824909b9) (w 0x262c48a8553066d 0x176c33782a10ca6 0x65c17b42a1834a 0x12b4150865b0aa7)) (q (w 0xb3c1b882d5069a 0xd7c32e837305b6 0x19ac32b86630436 0xcda150c8ab086e) (w 0x168425c496f920e 0x27060eb80a70b43 0xdc00388290515 0x169c22483369387))) (q (q (w 0x1d640f549c58972 0xa861508392938f 0x11941ab81dd10f1 0x272e0a784329393) (w 0x1d417c49cd880a 0x105c2998582939f 0x274e01b883c93a3 0xd1c02d803b1079)) (q (w 0x275617b89650686 0xd043ca89691079 0xc9e29083268683 0x28406a49d789d2) (w 0x27061ab89c093b3 0x104620984110fc5 0x198c10d831f0541 0x169a150c8ab0cae))))))) (q (q (q (q (q (q (w 0xd5c226844511d6 0x11e421784c28827 0x91404f8348885f 0x113623c84c2888b) (w 0x27123f1c29d05ed 0xcda455c357014e 0x13224e2c0a306ae 0x63424049db831a)) (q (w 0x32c02c807093bb 0x8c17d4059819e 0x130c4ee84c893bf 0x278613a83fe93bb) (w 0x10ea4dbc663136d 0x11d40f089b707b2 0xd3421489a90992 0x194a4d4c3550bb6))) (q (q (w 0x13140e589e3900a 0x153415149e58852 0x153612483348547 0x279e1bd837d0435) (w 0xa741ff82450669 0x1ba4f4c559073e 0x2392037c473054e 0x158c1c748e585aa)) (q (w 0x12d24f6c57d13d7 0x17c15e49ef8812 0xf124f8c2f905ea 0x27d611489f387ae) (w 0x27d24fbc2290789 0x8fc21d49f9873e 0x27f64fc856893f7 0xffa4ffc39f1335)))) (q (q (q (w 0xa9c22c4a01873e 0x281608883c89407 0x1562501c4731405 0x198c32b821b0556) (w 0x2826057883c940f 0x282e20f825707fd 0x2752250c08b0941 0x13542b949d5855e)) (q (w 0x22c40588388941b 0x284611482f4941f 0xe3a509c5610971 0xf2250ac1eb0f96) (w 0x8a41eb88c10342 0x83c1088a0e942f 0x283e157855904c6 0xf2a50cc0b11161))) (q (q (w 0xe42024a1b845a 0x286a50ec2630692 0x287e41e8a1b822a 0x28861e5823f078d) (w 0xe3a511c1d11009 0x9d44d14a2586ba 0xbe2513c39f1402 0x27ec17a4a29846a)) (q (w 0x28b612087be9457 0x1312515c41d1456 0x20441e4a2f88a2 0x28bc4d14081810a) (w 0xd2403182ba810b 0xd8412b88bb145f 0x6b43db4a31842a 0x99400782b89467))))) (q (q (q (q (w 0x10440d681e8946b 0x12ec25c846908ce 0xf5c11482428823 0x119e18983988487) (w 0x28de108822913e1 0x10dc51cc3130725 0xa4c32f87af0c42 0x188423384369477)) (q (w 0x119e149865f0f5e 0x217251ec9f91295 0x252c51fc20f07ae 0x188421b866d147a) (w 0x23a4149865f0f5e 0x290621489dc947b 0x19b2521c3130f5d 0x25bc0694a458916))) (q (q (w 0x1d42ff80a3148f 0x8a417a82f9053a 0x291432d84890cca 0xd3431084370cda) (w 0xde42ed84670722 0x197c51d83630cba 0x86a233ca3d0526 0x272a310c36d06d2)) (q (w 0x272e1ff840504f6 0xbe251dc41d0b15 0x10a4261422b8456 0x8a418c82f8947b) (w 0xf1c0ca84b0948b 0x292e20f83fe9493 0x293618c830f0435 0x27da527c3db0789)))) (q (q (q (w 0x22c51449f787b6 0xf1411e898094a3 0xcac191821a94a7 0x295616d88d08647) (w 0x234252bc3d512ee 0x10ea52cc21107be 0x28bc1a14a5b883e 0x109442784c8945f)) (q (w 0x297e0cb82f894bb 0xd1a530c4230435 0xf545244a63815e 0x11ec0da84aa94cb) (w 0x29a6246866494cf 0x24da498c2571261 0x29644744a6b8726 0x197453583610542))) (q (q (w 0x29ae3318467126e 0x24dc53583630725 0x123c32d4a6b8cba 0x29ac537c31514db) (w 0x29ae3358467126e 0x26dc538c1270881 0x12b2539c43b0842 0x29de23e8a75836a)) (q (w 0x132253cc123136d 0x29f62128a7b83c2 0xf7453fc1b90961 0x10f409384b09503) (w 0xe4a541c41d07c2 0x123c3354a85869a 0x84410a82a0950f 0x9d41d183fe9513)))))) (q (q (q (q (q (w 0xa841c983d5083e 0x198c46888e9047e 0x196c544833313e2 0x29ac49b8467150e) (w 0xf9c07d84829517 0x8fc3f2896c951b 0x27c454586630cae 0x24dc5448a6b0666)) (q (w 0x29ae2338a870cb6 0x2a2c53587bf11d1 0x19941ea893894d7 0x19ac2338a87891a) (w 0x10b40aa84409517 0x2a3e21d8938885b 0x11f454089b7085a 0x23442548665042a))) (q (q (w 0x19ac2338663091a 0x10b6535865f1516 0x11f60ef81e1136d 0x19aa49ac9350bfd) (w 0x2a1e233865f150e 0x24e453cc42b14f1 0x29ac32b83a5151e 0x2a1c254847b0cbe)) (q (w 0x19ac534842d08ce 0x24e61ea88e8885b 0x2a24233866311a2 0x10b63358a69085a) (w 0x10ea49cc93908cd 0x23a4254847b14f2 0x29ac1d2842d1272 0x19ac53484670cae)))) (q (q (q (w 0x23a60e98804885b 0xd341aa8a7d0bb5 0x10b453789369273 0xbd2216c4670cd6) (w 0x29d2535c559047e 0x216425c4a6f88e2 0x694329895310b3 0x254e25484b108c6)) (q (w 0x1f5a53ac2b508c1 0x74c41b47d7853a 0x131c23e85da906f 0x131a53cc34d06aa) (w 0x1db42b34a8782b2 0x9ec13b83429517 0x2a461b58946951f 0x2932549ca8b071d))) (q (q (w 0x293454882af151e 0x12c42388a729523 0x10ac2624a958952 0x86c2148946952f) (w 0x116254cc2ab0fee 0xe7c4fb46438c86 0x29261cf8a489537 0x12c42388a7310b9)) (q (w 0xa5433483df0952 0x10b421b8325041e 0x156a539c467126e 0x17fc05183370eda) (w 0xde42ed81a50ca6 0x12b41c983630cba 0x10dc1928a7308da 0xa74233842d126e))))) (q (q (q (q (w 0xc9423684a914d6 0x24dc233842d086e 0xf6c332895f14e6 0x10dc192846d0952) (w 0x29cc49b8467085a 0x29ae1d089828edb 0xf6c25686570eda 0xc94539846d0952)) (q (w 0x119c2168937086e 0x10dc1928393069a 0x10b6233842d126e 0x8bc233c2530509) (w 0x196c3328a4d0edb 0x198c32b848f091a 0x24de21686590cd6 0xa12455c1d71155))) (q (q (w 0x1e2c3324a73848a 0x112c48b4a9d891a 0xf544d88669066a 0x157c33287d50b5e) (w 0x19bc335838f091a 0x24dc17e865d0cce 0x2a72225c66b14da 0x198c32b8a4d04a2)) (q (w 0x112c536842d0cb2 0xf12225c66b0cbe 0x196453489b1845e 0x24dc1d28a6d085a) (w 0x112e225866b0cae 0x24de142823d0475 0x130a54fc2cd0f0d 0x19943c5827504ee)))) (q (q (q (w 0x10b432c8aa1891a 0x198c526866b0896 0xe92225c4a30cae 0x123433289b10eda) (w 0x195c3318a4d0cd6 0x10b432c844b0edb 0x22b2225c66b14da 0x9445174aa389e6)) (q (w 0xe941308284954b 0x26fc25681990796 0x8bc4f882f905a2 0x123432d86650aca) (w 0x6663358657091e 0xbe2553c14f0279 0x235a554c2310ee6 0x86a555c21108f2))) (q (q (w 0x14f41264aad85a2 0xccc0cc424d8ff6 0x14f6225842d0cb2 0x20f4557c25f0509) (w 0x15941178a510562 0x123c246865b0cca 0x2ac6335842d0cb2 0x2ace16d82d10f0d)) (q (w 0x112c29e8ab10cb9 0x10be217821a8897 0x86a29ec2151549 0xa2a226c7f7089a) (w 0x8bc3c58aa913a6 0x2a96310834893a7 0xbe235dc0750d75 0x159411789d300be))))))))) (q (q (q (q (q (q (q (q (w 0x86c21189dc93a7 0x84411189f09563 0x2ade3ae8404956b 0x112c2d14ab984c2) (w 0xb5454f444b8cd6 0x2aee1128284953f 0x16da55ec25d0f15 0xbf418482f90102)) (q (w 0x292e1298a4a957f 0xd241a0c0630681 0x24a2560c25d0f0e 0x86c41e82a50112) (w 0x904128825f0042 0x195c4e9878b0516 0xe02561c22f0cc6 0x5e40714ac58422))) (q (q (w 0x2b261118558958f 0x10e2565c2ad0435 0x16442354acd879a 0x94c50045918a66) (w 0x2a6c50185690436 0x2a6e1cf86630cae 0x17fa567c275117d 0x19644df825f1202)) (q (w 0xe22480c075085a 0x83c1088a0f1412 0x15643c388d90696 0x281a4dfc2af04ba) (w 0xe7c12e89311576 0x5fc1648590940f 0x282611f828482ff 0x283e159808905ed)))) (q (q (q (w 0x12d2568c46f08b1 0xbd20bfc4bb02fe 0x297c32d4ac99592 0x199446b8491047e) (w 0x297e25484ad0cc6 0x15a432182cf128d 0xe7c54d8a071216 0x10ea503c46d07b6)) (q (w 0xf543c58a9b84ee 0x197c4aa89e295a7 0x11444d849558cde 0x278e1ea89770aca) (w 0xbdc256819308bd 0x217256ac2a708de 0x1eaa56bc21b07be 0x2aa42d44ad991fa))) (q (q (w 0x2b2415985690806 0x19941ea89528b53 0x29224a9c66f0922 0x83c4c64a4987aa) (w 0x2b6e1558458931b 0x16a24a9c9530cb5 0x2a5441e83df04c2 0x16a656482b31552)) (q (w 0x5fc02a83ef0391 0xcdc19c82c30546 0x13ac3ed88170ff2 0x19742ff80ad0f56) (w 0x1e5412a826b1162 0x2b5441e865115ae 0x19543308663141e 0x195c1d082e10886))))) (q (q (q (q (w 0x19b42d4866713c6 0x196417e8aa90cde 0x19b417e8953085a 0x1946407844b12aa) (w 0x198c32b89e51499 0x239410d466185fa 0x194a4a9c41d145a 0x16dc0d288f31516)) (q (w 0x23ce1ef832b0956 0xf544aaca710955 0x10ac0c183a1136e 0x2394263845d08b2) (w 0x254c10d82d5059a 0xbf4331865713ca 0x198432d88f308da 0x16a4535466188da))) (q (q (w 0x12b421686590cae 0x1562472c46d12ee 0x1162479c88b059e 0x23cc1d082691532) (w 0x279411d821b1386 0x239423686630cae 0x11b425483df12ee 0x8ee21686590cc2)) (q (w 0x239621f81510989 0x86c0c08429136e 0x16a41d08a0308b6 0x23e425686630cae) (w 0x11b425483df12ee 0x26dc21588e48303 0x196c18185b7037a 0x12b447c823b0302)))) (q (q (q (w 0x19b4328846d0cc2 0x1964407844b0cbe 0x22e41454181885a 0x24a211dc22f0f16) (w 0x944040865d0fae 0xbf43c5824504aa 0x83c10a83311296 0x125421686590cbe)) (q (w 0x27a432e40818302 0x16a64df89fd13f2 0x8ec15786bb1251 0x13cc3ea894b0b52) (w 0x2041c785670abe 0x1964407844b0cbe 0x1ebc17e8181085a 0x252a040c181092a))) (q (q (w 0x10b432c85a993a6 0x88c3a988ec8ca3 0x1f5e54d885c8cc3 0x60404086510f59) (w 0x197449a88ac8103 0x13cc35d82fb055e 0xdc55f838f0ace 0x10b432c828b050a)) (q (w 0xe84501821a8ca3 0x8bc1f485690852 0x196433186570ca2 0x15a63d68495085a) (w 0x23044a982af11d9 0x159c27986bb05f2 0xa1401b8abf071e 0x198c32b82230516)))))) (q (q (q (q (q (w 0x10b432c8569041e 0x11d40b8845c8ad3 0x211401089b7107a 0xf5c21d83c90856) (w 0x12542b487ae82e3 0x197c40781810102 0x9d446740818896 0x112e0b5845a8303)) (q (w 0x15a64d88ac30795 0x92c1f84651845e 0x1aee1a68ac087e3 0x197c04083530cba) (w 0x19923d6c42d0cb2 0x1eb41d2848d0ca2 0x197421686590cae 0x19ac32f808106a6))) (q (q (w 0x19463358a6d0cde 0x10b432c86bb0101 0x8c43b988c48d77 0xd1c057883d0f5b) (w 0x176c1a682af105e 0x1944216865906ba 0x20433783530cba 0x1aec32e48ad8cbe)) (q (w 0x197c040866f06a6 0xad450f821a9173 0xd1c477825f04a2 0x233e33186570692) (w 0x2c405789871079 0x4541e448cf919e 0x86c41e83db044e 0x97c12882ab056a)))) (q (q (q (w 0x198c32b8349068e 0x23ce551857e91cb 0x23cc48b824512d1 0x27c05880af107a) (w 0x1994467839b11ca 0x176c1a687af0922 0x19bc1a9865d06ba 0x10b432c865f0102)) (q (w 0x19a4456865b0ca2 0x298a333c8b90cce 0x8cc1e44669856a 0x2c441e88b9822a) (w 0x1ebc33383d511ca 0xd742ed8669115a 0x197c33783530cba 0x10b432c8081069a))) (q (q (w 0x1e741e446518ca2 0x20f410d823307ae 0xd1c12f82510556 0x199e33186570692) (w 0x22b432d865112b9 0x29342518aa08ca3 0x121c33681990eda 0x66633586630cae)) (q (w 0x1592337c2cd0579 0x1db611782f900be 0x24a2456c1210791 0x4f2467c06300b6) (w 0x24e41ff840104c2 0x66432d48e5883a 0x66621686590ca2 0x23ce1e282410f19))))) (q (q (q (q (w 0x66249ac2151481 0x15a20ccc66b091e 0x195c11786bb074a 0x66621686590332) (w 0x29b22b4c225149d 0x19ac534866b0332 0x15641f187be8333 0x222c264845108fa)) (q (w 0x176c1a688e5083a 0x66432e880f06aa 0x196432f80810ca2 0x6e425543e3885a) (w 0x11b453c847d87ba 0x26a411d45598f5e 0x10b432c8559101e 0x19440cc80810cbe))) (q (q (w 0xa122acc3e30cba 0x23e410d82ed04ee 0x251c53c845911ee 0x196c3368a0308da) (w 0x198c32b84910912 0x156433283a1069a 0x66421686590cae 0xf8c32f80810ca2)) (q (w 0x1dcc41e43e38cba 0x15661178929119e 0xcc4111890105f5 0x1de42ac83a11406) (w 0x20bc1a3878704a2 0xabc17e8a910686 0x197c331865713aa 0x19440cc8081069a)))) (q (q (q (w 0x1566216865907c6 0x9443f383410685 0x8cc08a88228cbf 0x60c41e89b70d77) (w 0x20bc1a3845d00c2 0xad41a086668ee7 0x130c263842b0ee6 0x97c22881708683)) (q (w 0xf5c142828b078a 0x195c32f821b044a 0x203c1a084730cc6 0xf8c3288081069a) (w 0x2060cc842d0cb2 0x204332855912bd 0x5c6113828a8103 0x123c32d83150b45))) (q (q (w 0x275c06b41998102 0x19b432d807b0683 0x19ac21b83250626 0xf8e2db80810332) (w 0x10dc2acc3251485 0x17fa328c66b0b47 0xe5c06c865307c6 0x1eba1f1c0810726)) (q (w 0xddc1cc88c91186 0x195c331808107c6 0x123c55a865a8cbf 0x2aa441346678886) (w 0xf6c4c447738446 0x12443d78665044a 0x197c1c887730cb6 0x2041f183770542))))))) (q (q (q (q (q (q (w 0x2a721f1c42d0cb2 0xe4c1f1838704ea 0x10b432c8a890332 0x1f640e3465f8102) (w 0x197e32f8a6c8ee7 0x88c142833d05e9 0xd84150842d0cb2 0xe4c53682a18102)) (q (w 0x197e040865f0332 0x2a241c385590725 0x19ac21b820f07c6 0x19421f1c0810cbe) (w 0xf8a2acc0810cbe 0x2042ac83930542 0x12c40ca83c88543 0x19940cac3db044a))) (q (q (w 0xf8e32d84910f5e 0x197c33584370542 0x20421686590ab2 0x156611182f48543) (w 0x1f945584651855e 0x6660cc866a8cbf 0x23b2332c23d11d9 0x203e107823d145a)) (q (w 0x6641c986670fc9 0x198c21686590cd6 0x199e04082a10cae 0x297a411c0810b46) (w 0x199c23684a9140e 0xa8421686591046 0x19b42d487ae907b 0x10b432c8823107a)))) (q (q (q (w 0x23b411183e28b53 0x199c21b820f0b52 0x20421686591046 0x83c4a9866487c7) (w 0xce42aa85fe8b53 0x8fc14282451316 0x176c1a6865d0f7e 0xf8c2d4839306f2)) (q (w 0x195c3318667086e 0xa84040842d0cb2 0xe8425e86428bb7 0x23b4111822513f6) (w 0xf8c2d483930bb6 0x2a243338437041e 0x195c331842d0cb2 0xe4a1d0c0810542))) (q (q (w 0xa841d083630332 0xd8c1c985a30102 0x20604082a10742 0x13120ccc47b0959) (w 0xb6c10d42a184f6 0xe5c19287e48743 0x9ec21d43e38732 0x128c21d442d8436)) (q (w 0xcda21bc4290986 0xe7c3c645a3814e 0x9402f80e68b53 0x176e1a988e8804b) (w 0x7b232bc3551445 0xe7c202465983a2 0x198e0eb84ba8cbb 0x2852332c94f10ed))))) (q (q (q (q (w 0x57a333c309035e 0x1d9406a47af8f0a 0x2a405584d29047 0x74c3de8876907b) (w 0xddc1b9821a919f 0x1162480c39311cb 0xe7c49cc2d7059a 0x257616682b89297)) (q (w 0x22da4afc3bd0875 0x18c1a148b785aa 0x77c26349898692 0x262e52d88c883bf) (w 0x13224bfc2cd12fd 0x27324d4c15102aa 0x86a4dbca01073e 0xe7c4a58a530482))) (q (q (w 0x3240ab8042937f 0x28c06a4043818e 0x1f9c112821a9387 0x21ae435851a939b) (w 0x274e30c829b0c1d 0xd1a4eac0450511 0x295425449d78fee 0x234454688d693c7)) (q (w 0xbd401282f891a3 0x146628c83f693cb 0x7b24f4ca4d0951 0x17407547bd8f7a) (w 0x281e11e823893fb 0xac450fc2fb05ee 0x1c6414a86d8945b 0x290e15784609483)))) (q (q (q (w 0x231a527c14310c9 0xb3417c48c79196 0xffa52ac231118a 0xfd252fc405154e) (w 0x9041e44a638aee 0xbdc46088c694d3 0x29b611783ca94d7 0x219253cc2290435)) (q (w 0xe02084c10b0212 0x42e26384c504f6 0x21960ba81850955 0xebc1d889b10e45) (w 0x2a2e3c2815c9513 0xbe2546c24507ed 0x281a54ac241047e 0x281e17d82f70046))) (q (q (w 0xbec17b8229118d 0x8a417c4a999012 0x2a7614d867c9537 0x275a15dc2cf0575) (w 0xf1a550c21b0556 0x8945344aa387aa 0x2afe11287e49563 0x20a2560c27504d1)) (q (w 0x8f44144ac3847e 0x29403480b69593 0x2961ef843a80d3 0x2b5620082770809) (w 0x1a4a56ec2950ced 0x1a6256fc6990522 0xa443514ae18522 0x22ce12b88b295c7)))))) (q (q (q (q (q (w 0x2b9638a82910e6d 0x19dc30480a10bc9 0x186405085f295cf 0x10842004ae98d0e) (w 0x2bb6148860e95d7 0x1d441d4aef8c12 0x2b7e56f86a295e3 0x2bce351829b0d31)) (q (w 0xe4c1cc80bf070d 0x2bd614886d4817f 0x190a57bc9150bb1 0xffc1a48433042a) (w 0x2be601e80391396 0x1cb4008800b0ab9 0x44005862695f7 0xa543434afd8d02))) (q (q (w 0x2c06149867695ff 0x182257ec01515f9 0x4429a4b03852a 0x184c00a86130016) (w 0x2c1e5818618960b 0x2c00880150c51 0xa4c34c4b098d3a 0x1a6414986929617)) (q (w 0x2c3e5108236961b 0xf1a588c39f0795 0xb3c15c4b13873e 0x12064398480962b) (w 0x19f2439ca870985 0xa6c3944a879602 0x2c6614986e8962f 0x1d2258dc2930dc9)))) (q (q (q (w 0x2c7e3738b1d852a 0x11fa590c2930cf9 0xa4c443447f8902 0x221e14d85f28903) (w 0x2c8e1a983550bf1 0x2c9636b82910e11 0x177256ecadd0d0d 0xe72593c67d06aa)) (q (w 0x287a594c4d50ada 0xa4c38b4b2b8566 0xcd410e8546965b 0x2cbe58c871e8a8f) (w 0x223c598c4811105 0xaa6154821a9667 0x170259ac2930dad 0x1b9a59bc3090522))) (q (q (w 0x2cde59b8b398526 0x1d9a59dc35d0e1d 0x2cec2f44767966e 0xa6c3a44b239646) (w 0x2cee23684c4966f 0x1bfa4dcc4631371 0xa5436b4b3d966a 0xa4c3564b3f8e12)) (q (w 0x83c10883869683 0x2136591884c9687 0x185a591cb43072d 0x53c5824b458812) (w 0x12b412088fa968f 0x2c41a44b498956 0x21e43014b4b84c6 0x2d360dd880090f3))))) (q (q (q (q (w 0x2d3e49c87630725 0xe8a1e7c3cf0871 0x4845824b5188a6 0x2d4e21d84410856) (w 0x276e20e89db1115 0x2ca21ec3d50879 0x2a4c3014b558076 0x12a425582fd034a)) (q (w 0x29c2549c34d08f6 0xa4c3044a7187c2 0x12ac25e843a96af 0x29fa5acc3e114e2) (w 0x11ec2544b5b87c2 0x148c27280b896bb 0x17640e880a703d6 0xd343fb89e70c1a))) (q (q (w 0x6940c38603098e 0xf7c23d86130c0e 0x2d8620e84c496bf 0x11ec5ae8b5f0959) (w 0x2d763008b5b160a 0x184c30386451191 0x2d7e248860a8c8b 0x184c2618429149a)) (q (w 0xf5430a84a30c0e 0x176432b860296c7 0x2d8c3fb89e70c1a 0xf7c25186450c1e) (w 0xbf430086130c0e 0x2a4c307464596ba 0x181c30984291192 0x2d6458246578876)))) (q (q (q (w 0x195e3228b5d0cae 0xf1c52688470c29 0x11b41d2843716a6 0x184c30387bf12aa) (w 0x195c3228b5d160a 0x131c0c384aa92ab 0x191432b895508f6 0x195e124860c8c8b)) (q (w 0x8e24aac2490671 0x8e615e89f10012 0x63c2568a4d12b9 0xfe413b845b00ca) (w 0x260e1cf89829527 0xfaa5a9c36b0985 0x4ae253812b0482 0x4d40f4c7af03d1))) (q (q (w 0x141609a850496b3 0x2bba1f9c13507e5 0xe401a88b30512 0xae412b8403027a) (w 0x3e40d182ef00be 0xb341f38b490436 0x129c22d845d073e 0x186430986070946)) (q (w 0x116c1cf88d695df 0x74c1a6887896bb 0x9fa43cc6010c06 0xf9c07c813d0062) (w 0x2bb2018ca010806 0xc412986090726 0x86c43c80318c32 0x118c236846f0c3e)))))))) (q (q (q (q (q (q (q (w 0x184c3038aef16ba 0x2bbe1a9860c90f3 0x2d76120823d0eed 0x2d8e23881111609) (w 0x14d25b2c39f08b2 0x2be6032845515f2 0x2d9457c8b6308b5 0x108c213839f15aa)) (q (w 0x252c10d82531402 0x116a5b1c6070c26 0xf1a57cc45915f2 0x108c57c84a316c6) (w 0x86c52582531402 0xe7c30986071296 0x2be61128233045e 0x11c45b1c1231609))) (q (q (w 0xe7c55c4b67873e 0x2d9c22d80650a6a 0x2be6119839f15f2 0x280429a82531595) (w 0x181c57c814f0276 0x2b2e11282330c26 0x98410d82ad0a69 0x181c565840515aa)) (q (w 0x894119839f0c26 0x2c141ee83c69597 0x28042138af996ca 0x11bc238821b04a6) (w 0x184c3038acb08b2 0x2c12213c225073e 0x10144db814f127a 0x1762565c39f1402)))) (q (q (q (w 0x25640ad8159019a 0x2d9630f84070866 0x109e11784271001 0x5cc29a82351001) (w 0x2415c4b67807a 0xacc29a4b69846e 0x95c5b44b6b846a 0xad429a4b6d8436)) (q (w 0x2db4107822d1346 0x2d9c230882b16d6 0x184c30383fd007a 0x14d24d1c427073e) (w 0x28d651a82b504c6 0x91414187cf02c1 0x87451081070bfe 0x1f3e1cf84270c12))) (q (q (w 0x18402e8a99046d 0x2bac1f54a998012 0x8d4089898101f2 0x11dc2398a990a6a) (w 0x109c13182ab08b2 0x1f3c10d882b0802 0x181c30989a315aa 0x2d943004113873e)) (q (w 0x1d8c2008b0515d6 0x181c3098ad50436 0x24f42194a99873e 0x11dc16e8a9901f2) (w 0x8dc1538a0308b2 0x183413280070076 0x2b543e7821b0226 0x181c12289a30802))))) (q (q (q (q (w 0x44e213839f0c26 0x280c22c84771595 0xb761cf8215054e 0xbb430c897515d9) (w 0x86c20f84231336 0x181c003823705ba 0x280421386090c26 0x266a3e7c39f0226)) (q (w 0x181c5b582dd14c2 0x44c500839f0c26 0x1862089c7cf1002 0x110430c42dd852a) (w 0x8a440047cf852a 0x53c5b141138226 0x8b451a8a01080a 0x109c1cf820f047a))) (q (q (w 0x268e089847108de 0x2b5450083dd168d 0x268c10d8b6d1302 0xe7c309860716d6) (w 0x44c238846f084e 0x28040a78af89347 0x14d2530c113073e 0xf1c0148a9982e6)) (q (w 0x2b2c25180309597 0x298413a82770b16 0x184c303821b15aa 0x1184089847108de) (w 0x8b454c4031873e 0xe7c4d184610062 0x297c4a58b6c8063 0x116422d818f095a)))) (q (q (q (w 0x19429a822d073e 0xc422c845b16d6 0x109c1cf86130c0e 0x2a4c22c40318226) (w 0x101413186130c0e 0x44c018813b0802 0x644258422d873e 0x86c11e83db1442)) (q (w 0x4ec56a822d08de 0x181c0b78971160a 0xe7c08980310c26 0x2c1409087ce845b) (w 0x28d23e7c609029e 0x101456a821b0452 0x1c21386130c0e 0x8b441584610062))) (q (q (w 0x109c3e749a3873e 0xf741e3803d1402 0xc44d1813b160a 0x44c116845b08e2) (w 0xf5c10d4031873e 0x83c4db4113883e 0x11c423a811307d6 0x2c140b7845b1056)) (q (w 0x181c01e813b1402 0xe7c1e581250c26 0x2a9c09dc0310eee 0x109e07f813c845b) (w 0xf5443c47cf8276 0xb4422a848507b6 0xc43bb87cf045a 0x1f3e08a8534845b)))))) (q (q (q (q (q (w 0x8b422d487980ca 0xf2c259813b10f2 0x1f3a116c031073e 0x200243cc3cb02e6) (w 0x8b430f846d0566 0x4ec43c846108b6 0x4ec3e78031073e 0x4ee018839f0796)) (q (w 0x1e6a116c47512e5 0xf2c0838777079a 0x4ec20084070062 0x17fe30c85ff073e) (w 0x44c582816f1055 0x184c30385ff15d6 0xc43bb83cb024a 0xc61cf813b0802))) (q (q (w 0x2d209dc3db0435 0x68417c45ff8076 0x279c0f084ca8343 0x115403281748f37) (w 0x2ce438e4455830a 0x170418186d48f9f 0xbd411f858c90f3 0x174c181871a92e7)) (q (w 0x24e415389449347 0xc430d4a359056 0x1224243861514c3 0xbd411f84b09527) (w 0x13e4001810c9533 0xf4c2b7857109fe 0xa22001c3a9023a 0x108c264411d84f2)))) (q (q (q (w 0x15be2af838e89f3 0xe5a2b8c8fd01ad 0x1d404e48fd86ca 0x22de18988b6954f) (w 0x2b2e10782150659 0x921d2c2010749 0xbbc4bf402583fe 0x23ee1d888fa92ff)) (q (w 0x602567c1fd159d 0x11cc16f418183fe 0x18b600a862c85bf 0x2962037c31100dd) (w 0xecc08943118426 0x296618c8a988227 0x244a2ccc2150b31 0x20fc4cd4a998fe2))) (q (q (w 0xa8e0fb82a29337 0x1642555c2191555 0x7d41264591875a 0x27360fd89cc849b) (w 0x1e6a576c84b1691 0x83c320479b8202 0x42606f81088c83 0x231a535c80914d5)) (q (w 0x1c02448c7913e 0xf41324047808e 0x18b2024c3ff0802 0xdec037462d820a) (w 0x2ad618c8ab480df 0x212209c1d70825 0x1a0457e408583fe 0x20ac242845a95f3))))) (q (q (q (q (w 0x277e00f89de95fb 0x2d1e00380090165 0x21625a4c4910d05 0x24ec11b4b6383ba) (w 0xa2211bc777073e 0x9244ac493b84ba 0x2d9e1d9804896cb 0x2dae1e38a2107d5)) (q (w 0x19325b6c2950dbd 0x19360098aa10fee 0x10041ff803d0279 0xf40a4813c9543) (w 0xf4a5b7c8131402 0x6342554a0d941a 0x100456a8432831b 0x4400a859496e3))) (q (q (w 0xf2a5b9c7310016 0x9241fb4b0f961e 0x10ec13e885c96eb 0x117e23b845e96ef) (w 0x12e25bcc42b087d 0x183a5bdc9c50fbe 0x107421f4b5796ae 0x15ee2bd83f696fb)) (q (w 0x2dfe215847f152d 0x1b925c0c3771185 0x3b25c1c747052a 0xebc0058011002a) (w 0x2e1e00a80e6970b 0xe4a241c2d10905 0xb6c4684b899192 0x282650483e691a3)))) (q (q (q (w 0x116246ec8dd126d 0xabc4b24937855e 0x2e36149860e9717 0xbec404823d117d) (w 0x21c2d948bf85ee 0xcdc4dc84b8971f 0x2e4601886169373 0x6e45c24b938c36)) (q (w 0xf44584b95836a 0x2c0744b978072 0x2c3174b99802a 0x2e6e36e80150022) (w 0x17a25cec5090f61 0x3543d58b9f8142 0x4d453187b09743 0xec41d9843a94c7))) (q (q (w 0x4d405085f09747 0x13ac3ed81c3038a 0x11b42554ba59742 0x1b6412486fe974f) (w 0x2e7e0568b9e9753 0x17625d5c2491239 0x19e25d6c0a7015a 0x2ebe2dc860100f6)) (q (w 0x2ec60af879f0f55 0x4400a800b0a6d 0x5457d4bb38e46 0x2ed612283f495f7) (w 0x29aa5dbc1351761 0x9043a94bb9855e 0x97c4b94bbb847e 0x11741de805d01d6))))))) (q (q (q (q (q (q (w 0xb6c3b18b8b0ea6 0x22c45dd821b159e 0xd1c465889f1772 0xde41c94b8b855e) (w 0x2efe44e89e6977b 0x13ba5e0c26f0499 0x241c4e248db91b6 0x2f162b4821a9787)) (q (w 0x5b423585110b25 0xec4254416d82f6 0x253c3db446b876a 0x164e20483f28a23) (w 0x8040ff820d1335 0x7741ab8b7a929f 0x70607f81c096f7 0x2d623b9c7730671))) (q (q (w 0x2daa5e3c1cd0352 0x4f40ae80f9020e 0x2804409803d025a 0x13a43d54bc9873e) (w 0x156c27987aa9797 0x2f3e14d86ec979b 0x14ca5e8c25d0da9 0x6bc0f54bd386b2)) (q (w 0x25360ec894c97ab 0x14e25ebc52110ed 0x112a5ecc35b06b2 0xd6c5e9444b88c6) (w 0x11942348b2897a7 0x11a61488bd088cb 0x1bda594c7b10de9 0x4b44384bcf979e)))) (q (q (q (w 0x121c1cf86f897a3 0x179a5edc6fb0f52 0xd4c1ae86eb0cd2 0x9744c44bdd869a) (w 0x88629d822097bf 0x233a29dc2a30669 0x97c0124be1813e 0x16ac24f89ea97c7)) (q (w 0x28522d5c4b910b2 0x12662d5849b0932 0x16bc0e3844507ed 0xf5425544458a2a) (w 0xf6c552895c8b57 0x1ac437884ab095a 0x285619484ac93d7 0x208637b88210881))) (q (q (w 0x100a5f2c0d9072d 0x2fa620f8be784a6 0x100c1a684070a21 0x107c12b84028a23) (w 0x2fb6203858a97d7 0x2fbe0e98bcb10d9 0x2fc6230882b0571 0x2fce25d83ef0671)) (q (w 0x168614e84630b41 0x26e25fac2c30545 0x71a4dcc7f9102e 0x7b434a486b90d6) (w 0xb1e16382a297ef 0x247a5fcc1d11045 0x1d6c0f3491f920e 0x1d6e1bc8be483cf))))) (q (q (q (q (w 0x27c05683490dd5 0x34604f80d097f7 0x2ff605081d103cd 0x2ffe0c18185098d) (w 0x1102068c0d1068d 0x11b42634c0187be 0x301625e84a89807 0x16ac2318bed096d)) (q (w 0x297a603c6f30dee 0xe4a55bc25d156e 0x9ec10d4c0994ae 0x303628285209817) (w 0xd84607c8c90731 0x303e1bb8c0e9823 0x2dbc21f4c13872e 0x27b41f94c15883a))) (q (q (w 0xe6c1cf82fd0dea 0xdbc1ed86430952 0x101c1a6837b13ce 0x1bc42368b3b1806) (w 0x27b637986ed0d62 0x131a566c4071599 0xde42f34c1788e6 0x30660e581d11806)) (q (w 0x306e1a980ad1371 0x98c10d8a1b0f91 0x27c5fd88ef04ae 0x1ac43788bdb01aa) (w 0x1be250dc7a90cf2 0x286c5944c1d890e 0x7b429084e90ef6 0xd4c375834d0cb6)))) (q (q (q (w 0x1bec305849917ba 0x1bf4376867903a6 0x1be424386fa9653 0x306a594cb2917bb) (w 0x145460dc0ad0fe6 0x265260fc5210a46 0x6e43194c218492 0x11bc56d4c23836a)) (q (w 0x5240aa840295b7 0x309e60681ec984b 0x14445fd4c2983a6 0x13a40f480d5025a) (w 0x7a60e981ed0a42 0x10140d184571141 0x4b403a809f034a 0x35c06a81e9020e))) (q (q (w 0x1bd412e816110e2 0x13a43bd86eb1852 0x74c0f68521183e 0x1bb430586790dfa) (w 0x9140f445118cb6 0x4241dd81a70506 0x1427084fb00fa 0x3540b080a9003a)) (q (w 0x4bc274877b0a86 0x21c43e285210266 0x18c437786af03da 0x182c32d85110daa) (w 0x74c59484950886 0x1bd2002c6790dfa 0x74c32d8005184e 0x70a002c6790dfa)))))) (q (q (q (q (q (w 0x5ec4e88109826a 0x9cc164859101de 0x14543fc84bb0972 0x7b42ed85210a46) (w 0x2b1a099c35303a6 0x13860e381c300a6 0x1f1227dc0750ed1 0xd3441b451180ea)) (q (w 0x179c57580cb0746 0x37406a809f0142 0x308c0a4815102a6 0x182c0028b290376) (w 0x74c0f6852109d2 0x32e34a86790dfa 0x1fe4065848d180d 0x1bf40e981ed0a46))) (q (q (w 0x1437c8b290cf2 0x2082065c6f70d2a 0x1459480cb108e 0x6940f440cb8d2a) (w 0x1bf45f786eb08d2 0x7a6376865b0cf2 0x179c032845513d5 0x28408381a31142)) (q (w 0x3540b08075013e 0x1dec2748b2901ae 0x11a400288470de6 0x1bac0e981ed0a42) (w 0x19e437686fd17de 0x1bb406581e915ea 0x1630586950cb6 0x1bd2065c24517f5)))) (q (q (q (w 0x1bf433c80051852 0x1f22002c6950cb6 0x9044f341e980fe 0x11a627e8ba71806) (w 0x11ec1f382410959 0x5445bf482194ce 0x59421f49eb8c66 0x1420e80fb01fe)) (q (w 0x2bd61cf822c958f 0x30544f583d90f7d 0x143d48ac716fa 0x72c43849eb979e) (w 0x2ca633c8135158f 0x158c0f7849f071d 0xfcc2bf857d0a56 0x13142638407069a))) (q (q (w 0x11d4116839b1652 0x21a41f94b298cf2 0x21a60f685210b5e 0xfcc1fb82710835) (w 0x16140af85071136 0xe6c43481cf09aa 0x4641ec8111078e 0x1bbc5e38b290c66)) (q (w 0x1bec25986ed0c62 0x46621a8679026a 0x14840d6851509c1 0x9c609a81ed16b2) (w 0x7442648bbf0bcd 0x50421582710396 0x1bc437784430232 0x307433c86fb0d62))))) (q (q (q (q (w 0x4663d486f50df6 0x2d64206849d0871 0x149c24384d704e2 0x250c264427183da) (w 0xfcc0f78407093e 0x1dec44d85630a42 0xe740af85070a16 0x110c09a84d50ada)) (q (w 0x6b460681ee881b 0x7340e781cb081a 0x1bec37b83b704e2 0x307437786310cf2) (w 0x27ac37a87a90232 0x1437686950df6 0x5445be41198cb6 0x201417e84fd1846))) (q (q (w 0x2cec4a381cb069a 0x5245bc4271883a 0x22241ff803d027a 0x9c620e82710746) (w 0x211c28a89ab1021 0x308a206c1ed0a42 0x1bc42368469152e 0x7442f388470d62)) (q (w 0x19e409a840d0396 0x1bcc13886f5074e 0x19e2206ca3b04e3 0x162a20dc6f5184e) (w 0x25c4319849d8856 0x7442f389ed074a 0x299c206841b0396 0x19e413883b707aa)))) (q (q (q (w 0x28430542718dda 0x2f3a206c5e70cf2 0x1a54002811904e2 0xcac25840058cb6) (w 0xe4a08cc1bb07b6 0x179c10d836516ba 0x35404f80a111de 0x13a45e586eb1416)) (q (w 0x1433c86b10de2 0x19e45eb860b073e 0x125c21c42718d2a 0x135c5e48407096e) (w 0x148c293877b0ff2 0x9c437b88770a42 0x1bec34a867903a6 0x74c43842718f52))) (q (q (w 0x4d434a86790657 0x19e413886f50837 0x1bec60e86fd0cb6 0x125e295887684e3) (w 0x32c141456d8b5a 0x58420683bb06ca 0x13a43bd854301aa 0x1a5433c88770a42)) (q (w 0x196c30586fd000a 0xd9420680d48197 0x1904206c8c90726 0x1b52434c6b10de2) (w 0x1eac37588690196 0x182c13880050de6 0x1bf443b852109d2 0x20f2065c6950cf2)))))))))) (w 0x1f1406a8161003a 0x18c435784430926 0x124e1db865b0cf2 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,4427691511731897073703),(2,15034138710),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053922586415644778),(18,116009685147786),(24,133606435250206),(33,66498447071048940483936394),(35,1687695),(36,8707921672962785788108),(44,544757697290793403921059741836),(52,85837127803408787347546131),(55,9335146994218279608473),(64,46),(66,5132051339918259620950751416254652),(82,136905372827849),(95,76170628652458287556034715),(101,138553901891670),(104,10552528522490501390358),(113,34458075442046894512341010),(115,873790146729820294),(116,873792345753075846),(117,873796743799586950),(118,124804368777350),(120,14905419600110310195234),(121,873791246241448070),(122,873793445264703622),(123,873797843311214726),(130,107214464712872),(132,11585037196439035723823),(133,76473561110659443088392348),(134,1324114368224616454),(137,72846525446946367144100034),(139,126455112851590),(140,136904701452441),(142,113813211955341),(145,1121523315976634537),(149,131957033476281),(153,170161124192878029081595782913235718987823),(156,10994736881380184383498),(157,75264229494205887253414082),(158,11544125578),(159,15704875146),(179,1966257),(180,8412728728488423030978),(182,4427745561524495081490),(184,113812943519879),(186,133052988022930),(191,63140865398124028221031242144504447042),(192,1026942225236975816),(198,1121523863249158325),(202,1121523315305472201),(204,1139547609419415733),(208,118761685827751),(224,136351858401432),(239,1139544860908757149),(243,2398346976348290105366),(244,7895895597313065795670),(259,1805998431794724930),(272,1837524728832122886),(277,972895730502123655),(278,139104530219189),(283,73450914556265487358607560),(284,4908912642396202648349303235002568),(285,8634116677871190270156),(289,1085494518286573769),(293,12175256455500821782538),(294,32040223946947669793529866),(295,12175328519691929477130),(306,981897982156300426),(307,1053955576194228362),(308,1053962173263995018),(312,138555109851222),(336,1139544860976062652),(337,34458075595187426402336786),(340,68916704768357243050016915),(347,1089990970954121427),(348,981902380739747986),(349,1089992620221554834),(350,1089990970819895442),(351,1089990970954113170),(355,34458075595186876176310290),(366,16106774558),(367,1139544312226996437),(392,9298280542513911234761),(400,8412728726838417309849),(401,9187505488733100589209),(403,226507516026905),(405,562985691509022762),(416,544971291120312342),(449,1135030266232520860),(450,1094495120471548054),(462,194621209362531),(464,9039931538342447481026),(465,16242229475),(466,16242262243),(467,15705358563),(487,1657391190910009447),(488,1657391190910009385),(489,1621361843598311464),(497,9335174022963675021472),(499,1080992019110232232),(500,9150670557827942875336),(501,1117024664621220008),(504,7343049349592778218679346689310730),(505,13355929156955920621615),(518,47524951733870719794371180283917156383),(520,517282369375258677201055587894100954152994),(521,4612203982417885093917),(523,13429734148749316948012),(524,2515288693821595256373964144181282),(525,7895769472330753335343),(531,12148105354),(534,72846340947973834312057026),(535,5132066196407620016681475903127746),(536,9298244509318241878237),(537,1135039063399170220),(539,9335174030110165246157),(542,1121528814205984944),(546,1022604971449958754996294475818),(549,133605830336563),(550,626472924218563573681246240962),(554,16443400371),(559,8966135550450710519986),(562,2535600817310809674953263623241762),(563,129206509478086),(564,626472924476817976968210743453),(565,16711983320),(574,136905574113449),(575,9150688575525389566132),(576,16107815009),(577,1135041812513841332),(578,1135043461982617780),(585,50184158211735901034384466661599576095),(587,238052656554043),(588,4612231007314788229180),(590,1139547611097522349),(592,127008023134343),(614,14351864145614343323654),(615,120410415939723),(616,14315123789751604543522),(617,15089733908562725388294),(618,15089887040847405711394),(619,3481969),(620,3514655),(621,3547451),(622,309519165923766794971811274812),(623,3186967),(624,6368958896100940945220405467365416),(626,3416349),(627,1715922039589806106),(628,3383583),(632,136354475982944),(633,3547423),(634,14499591230488700059682),(635,14647165183078376472610),(636,1139539913106628796),(637,1288112512663248927),(638,1139547611231617208),(639,3186983),(642,227056332267567),(644,3481903),(646,3547439),(647,68917073721256414755258518),(648,83017490464799),(650,3383611),(651,2744635),(652,32342381569829139229523994),(654,1711498158918041660),(655,80273610948675),(658,1121520016971981005),(661,3547457),(662,1787984033285242946),(663,13097697254072893694018),(664,1819520227806593110),(665,1824012830304206914),(666,80273610948638),(667,1035908187906162790),(668,1837523629186318402),(669,57491423260008244302139953962296098834),(670,8929215044004330725581),(673,3383631),(674,136903694680169),(675,7342218522535402266698),(676,3514703),(678,12765628834750780817487),(679,3449175),(681,118761685926073),(682,23287029786),(684,972895731106570441),(686,1089951383434608754),(688,209463475404888),(689,3514721),(690,1040450275608510671),(692,1121523315976560841),(694,209465354231867),(695,226505905635416),(696,436899747295649814),(698,4169450608248966889514),(699,2973999),(701,1562807901146923050),(704,136354475212913),(707,1080944184179867760),(709,136905372827879),(710,69521204589670402503540930),(712,36272091640008665385680948),(713,109412398870107956040917039),(714,1116972981198831736),(715,1013430327111753930),(716,1013423729370775712),(717,1878069771875614780),(718,238048629981240),(719,138555109851260),(720,74054491540395679445123098),(721,12765561280206010277917),(723,11585118278274758623261),(724,614091710584585833374241325254),(725,1121530463808970936),(727,3383659),(749,4612122917624928018491),(766,132505983885488),(767,119860391796882),(784,8412710713539151020189),(785,27917541402),(787,80273610948666),(788,80273610948672),(789,11584848044704326213661),(790,1026919683100868776),(791,927821796849270862),(793,963869287847886934),(795,981864992377716826),(797,1008886590141939808),(798,64080595611984007657504902),(800,8486488679886425268418),(801,9003105606939157643476),(802,1139547611097038878),(804,76473708761179824573751496),(806,76473524235186243129000075),(807,1135006073687965820),(808,8966104026902922125513),(811,981843547941068830),(812,175926223003677),(814,1094503917571096746),(815,5132063721132041249219137427275970),(816,73450877590710949338775753),(817,14020088505352482938909),(818,4612172457769041363003),(819,4464548965583463874585),(820,1094495670428213395),(823,1089990971155439762),(861,1085494517682217095),(937,1094495120471548102),(938,13429788191944845393964),(939,1117024664017289336),(940,2629919),(941,139103321694361),(942,113813010866315),(943,157236001497113),(944,9150621011629736509529),(945,133605831188693),(946,19260776508),(947,74962256262181965846552665),(948,1288079525166702614),(949,11476787334),(950,1040450275608486035),(951,19260776504),(952,76171514199766513923948765),(953,27808651491857247890653210),(954,1008859099196284955),(955,1094503917638443206),(956,8412692696941886718105),(957,3383599),(958,1035947767907999771),(959,194065882890262),(960,131956831207521),(961,16106922014),(962,2629935),(963,1058466873409683663),(964,968389932254576791),(965,127008023109834),(966,74962256293719262832951494),(967,128657893761130),(968,118211392684167),(969,113813078196363),(970,13892804747),(971,120960977592459),(972,9039999100585275711690),(973,76473561164692741804105885),(974,113812742398087),(975,2482463),(976,8855139778499468304443),(977,16107962426),(978,16106922048),(979,15436791929),(980,16644882646),(981,157236270161951),(982,118211594543239),(983,21542330410),(984,166033436925999),(985,20267753502),(986,1058470721632542810),(987,1441220604597854264),(988,1135043461982617785),(989,139104596893867),(990,292766965087682586),(991,139104396075240),(992,1121523864993988761),(993,1139547611231568050),(994,35738154688534),(995,123708548317337),(996,963850593868234838),(997,2892097),(998,3481935),(999,136354475917432),(1000,3121473),(1001,25569009724),(1002,3383643),(1003,1135039612953886923),(1004,2842939),(1005,3416379),(1006,2580767),(1007,3121499),(1008,1134987379708313724),(1009,118761685434451),(1010,9335079445721964413122),(1011,1139531116141191322),(1012,139103322202272),(1013,35737886384166),(1014,16980418716),(1015,13087506587),(1016,14765744323),(1017,1414228693312036890),(1018,16980418780),(1019,9335079443522806939842),(1020,3416445),(1021,1747451636638908482),(1022,16980418748),(1023,16644751418),(1024,16644751390),(1025,16309330098),(1026,436899747295928380),(1027,986407080079573139),(1028,14430003350),(1029,16644980800),(1030,16242098240),(1031,9335137988668561154249),(1032,1139547611231699122),(1033,1094504467595583658),(1034,35738154819622),(1035,3416411),(1036,76473745654665222408388792),(1037,127008023109774),(1038,1139547611231748312),(1039,2744607),(1040,76473745650164369412497576),(1041,35738154688538),(1042,13624270982),(1043,13893156998),(1044,1035945575462789254),(1045,133605831123122),(1046,16644874454),(1047,990912328639307915),(1048,1134992872366907451),(1049,1035913683047817277),(1050,1089956879381569597),(1051,75264524642054433703206971),(1052,15503745190),(1053,35737886253078),(1054,123615100291544634567647238),(1055,16309330130),(1056,25841073643542),(1057,972895731307430035),(1058,16174620839),(1059,16242098279),(1060,126454307012635),(1061,16711983288),(1062,1135030266030686301),(1063,129206173802669),(1064,127007485706375),(1065,94905289007684416478355482),(1066,12416589996),(1067,1695939),(1068,4612208486566060326968),(1069,3121515),(1070,1135039612953886924),(1071,113809588076679),(1072,226503757889592),(1073,247613398103490317664657686534),(1074,9187568547372878684306),(1075,1360145915297783846),(1077,2213875024314985824278),(1078,27649384508),(1079,175930249584669),(1080,35738154819626),(1081,139104597278893),(1082,2580783),(1083,175930249584699),(1084,7896134288640320413774),(1085,173177443942456),(1086,136347495784491),(1087,3121467),(1088,129207784136843),(1089,131956428505167),(1090,129207784038539),(1091,131951865110556),(1092,1139543212648317098),(1093,1139544862318485724),(1094,76472970792326687528386754),(1095,131956429406286),(1096,508966138500472874),(1097,118211393175753),(1098,3481963),(1099,139104060407989),(1100,13355929156954310008879),(1101,3416427),(1102,132506990731465),(1103,14698438810),(1104,1058466323049865370),(1105,14020088508102268911676),(1106,111063962599488),(1107,355825057190371354),(1108,1013428127551529110),(1109,940939013525403965817992208413),(1110,1044962120431968425),(1111,16106774592),(1112,1094495120404332698),(1113,1058469622188712090),(1114,68916704772862492213305538),(1115,68917073748282960992985282),(1116,127558852665479),(1117,1058469622188753101),(1118,702630265642000443),(1119,8412710711340798935190),(1120,118211594494102),(1121,8412728726839155589314),(1122,968389382498336903),(1123,8412701705241055789210),(1124,9187505493132019597506),(1125,120410617782426),(1126,58828167438379),(1127,562985691508981786),(1128,41875732793879927379801613684080050376),(1129,977398780709625990),(1130,8412728729038447247554),(1131,75264635363109006095352008),(1132,968389382498762887),(1133,19260629034),(1134,1035947225669820618),(1135,136904298913952),(1136,131956025802831),(1137,136905573728361),(1138,8412728729037172129949),(1139,103915862712458),(1140,4612122918174683832379),(1141,1418702609883824188),(1142,1053962173465329862),(1143,1094498968963555482),(1144,129207314800838),(1145,74962256293719262833090758),(1146,1139544861244612796),(1147,1121530462063894697),(1148,136905573990569),(1149,1080992019110232231),(1150,123709756276893),(1151,3579082729845963309078),(1152,8412728726288393060509),(1153,98416760938634),(1154,1288077324264357913),(1155,2842911),(1156,4611978784842115702810),(1157,1099011915513651410),(1158,1292566082363932698),(1159,1121520016703504534),(1160,1139544861244612781),(1161,70730278001252019864174786),(1162,1441220604597829661),(1163,13356005721448725102666),(1164,136905372786864),(1165,1585320401323089943),(1166,3394610777814538117142),(1167,86744375574962615928217629),(1168,1288061931101593622),(1169,75264635376620353927921863),(1170,1121531012893655225),(1171,564565645462391544464620978314),(1172,1040449725517127830),(1173,12765709902292852490266),(1174,13893157031),(1175,3579082731499056414746),(1176,1139539913509396685),(1177,1139539913509298381),(1178,9335169527061703000269),(1179,1099011914909573335),(1180,133605831155925),(1181,129207314800782),(1182,132506655146153),(1183,132506990256299),(1184,126455716831366),(1185,193528878342232),(1186,118761685926067),(1187,1139547611231781084),(1188,626471413208890032881827225804),(1189,1094503917571219669),(1190,123617277192009961460531234),(1191,138555110088899),(1192,4612172457769041354808),(1193,76473450479740094625972418),(1194,12765628834750780792858),(1195,13892698187),(1196,4612172457219889520669),(1197,11584965138294637936671),(1198,981904030141407378),(1199,1085497268072374471),(1200,1085497268340605101),(1201,104576695564619044209549341),(1202,118761685926023),(1203,616567892894588977933727752392),(1204,13893189767),(1205,136905573990553),(1206,136904298954967),(1207,1292583676697788442),(1208,136904701657257),(1209,70428415467721786926940354),(1210,130307229155533),(1211,1121530463808970968),(1212,136905506963637),(1213,61357597517900201402712124),(1214,14794797708855044898882),(1215,119861331779735),(1216,70126220951341723301773506),(1217,1099011915513651385),(1218,129758144356491),(1219,127008761307271),(1220,120960977551507),(1221,616566986015765833424005963970),(1222,8671005660219421860034),(1223,581901340111435754874072531138),(1224,136905506832565),(1225,75263897389754469116870841),(1226,12765561280205473407007),(1227,74961665925842512922607814),(1228,1058466873409683661),(1229,9298276039463033012434),(1230,616563661100750440629039333570),(1231,3514715),(1232,569520428081687583222958457026),(1233,8929233021562488823895),(1234,76171477315273469722001586),(1235,1139544312227045589),(1236,139102986313901),(1238,76473561164708137047490754),(1239,157788307726395),(1240,1044962122311327951),(1241,1139543212379832525),(1242,4612095881731566403615),(1243,76171292834334579537576138),(1244,1032515441575152628765896966170),(1245,134156726722611),(1246,292766963208503318),(1247,4929207435329698817189611755372738),(1248,4612208486017445355549),(1249,157236269932573),(1250,12765709898993713274909),(1251,157784281153592),(1252,4612231017210325770269),(1253,9298240006267967611082),(1254,626467483757186866425871523994),(1255,118761685827607),(1256,277331515939669829996165742636),(1257,16107962398),(1258,113813010595974),(1259,76472970792326687394119834),(1260,157234122448925),(1261,1139543212648267957),(1262,9335169527061367455956),(1263,118211594018951),(1264,1062978719844114637),(1265,76171514204269013838307544),(1266,7969961822627082592394),(1267,9335079443521531822237),(1268,75264635327079108692246722),(1271,14020088509751939129436),(1272,8929206035155875692742),(1273,1085494518957547718),(1274,1085494518957662409),(1275,1121523315976626377),(1276,8966203116541158547657),(1277,132506990485703),(1278,873796744135131270),(1279,623996742166823858302160109778),(1280,1094504467595583690),(1281,1139544311555875029),(1282,127558852591785),(1283,8486470663288824971407),(1284,8855486620551492485288),(1285,1085496717980950733),(1286,297137347494842329581366870050),(1287,133605160050835),(1288,1040450275608510665),(1289,4612208489316651565116),(1290,1121530462734844057),(1291,1085494518219423945),(1292,8966104026352293486731),(1293,47524931488602339672727212796469231647),(1294,1058470172011749515),(1295,8486470663288824971398),(1296,127008761258150),(1297,3579082729848245280797),(1298,1585335794821431325),(1299,601710194387062244390360170690),(1300,1040450275608019079),(1301,9335137998014275797193),(1302,69521315270132641979064454),(1303,8929215044004330766538),(1304,8929282601297611768013),(1305,11806479223652350386217),(1306,133605831139541),(1307,8929264583050610270409),(1308,123709823836361),(1310,1139544862318362829),(1311,1135039612953878729),(1312,131956429406304),(1313,1094498968963571890),(1314,1121523315238314134),(1315,3394610782210705539094),(1316,9187573055923731357912),(1317,1085496717980852429),(1318,9187505488733838868674),(1319,16616688737389691836617105506075492358),(1320,127008090284167),(1321,70126220951343373106135234),(1322,968391031765778567),(1323,623997044361412295409798979800),(1324,1121514518809747640),(1325,132506923630797),(1326,1139539913106604205),(1327,129207784521866),(1328,129208119345182),(1329,486447588594638895),(1330,1121528813870399704),(1331,139104932921525),(1332,1040450824424702118),(1333,8412701704141543784598),(1334,1040455773166624934),(1335,136905506881717),(1336,136905372410025),(1337,13893156939),(1338,1094498968963268755),(1339,136903694917813),(1340,69823878766432928203858114),(1341,1139540462862180509),(1342,1139539913106366621),(1343,136904768684201),(1344,136904701575337),(1345,9335174030111171870889),(1346,15101263965),(1347,15034073146),(1348,125908511481958),(1349,176474770718758),(1350,1630414672719790122),(1351,130306826453197),(1352,626472924476817990714052501698),(1353,15771574302),(1354,128107534688406),(1355,1139544862318100653),(1356,8634067138824709456076),(1357,1040450275608436886),(1358,15033311290),(1359,1058466323519676623),(1360,129758144512172),(1361,1121528813870399654),(1362,68916852301775236653883546),(1363,972878685320454167),(1364,118761685901447),(1365,9335174029561080512725),(1366,9039931532844889342146),(1367,120410416398475),(1368,1040450824827379878),(1369,1103511116020621519),(1370,9187568539678377894089),(1371,129207784661199),(1372,129207784562827),(1373,127007486197961),(1374,1058472920723677391),(1375,626467483757213892971438072002),(1376,1053963823470960778),(1377,1049465171377447046),(1378,8265136760399987286172),(1379,103908211286058),(1380,1035947225669755014),(1381,1008925627905581208),(1382,202326046220401),(1383,1026942225639629000),(1384,1121529913046376658),(1385,9187564043225576104141),(1386,129207784546474),(1387,623997044324487280414646960322),(1388,3579082731499056226335),(1389,1121529913046425813),(1390,16107814970),(1391,131956429406272),(1392,123152886259776),(1393,131947905540160),(1394,1080990369439334479),(1395,113260167282715),(1396,131951865233435),(1397,1085496717980573866),(1398,9187577558973266985127),(1399,981853444753825822),(1400,83017490432031),(1401,16107962432),(1402,1139544312159985845),(1403,11806618837439822102558),(1404,98967590600762),(1405,8929251051358054056050),(1406,9298276039463032750258),(1407,16106774586),(1408,13825220666),(1409,13825351710),(1410,98967590600734),(1411,16107814942),(1412,98967590600768),(1413,15033032768),(1414,15034073152),(1415,8523413693231168536710),(1416,1094503917571063974),(1417,1094503917638443174),(1418,995415378779332754),(1419,16108003425),(1420,138552290541665),(1421,133054732320865),(1422,136355548954703),(1423,136355549659256),(1424,15033032762),(1425,9298172442926029996188),(1426,1080983771161567322),(1427,1008892084679827514),(1429,73450730012249808406995078),(1430,128657893703759),(1431,138553499172988),(1432,131956429406287),(1433,16107962574),(1434,119860592648282),(1435,136355548954721),(1436,136353267253345),(1437,1139547611231781052),(1438,123159933730906),(1439,131956026753114),(1440,13826023521),(1441,1135028616763613340),(1442,1053911039865626654),(1443,10470252679),(1444,15435751482),(1445,1058466873409249419),(1446,117660160565278),(1447,133605831221461),(1448,134705611301043),(1449,1139544861982810317),(1450,111610900471954),(1451,15034073118),(1452,3947895998738931843119),(1453,136905372663977),(1454,1094503917571219657),(1455,14362140702),(1456,1139544862318485692),(1457,4612208486566060294173),(1458,37782916841612276182507549),(1459,8671001163217602461900),(1460,65894353330339971014918343),(1461,9150666051479267508390),(1462,126457662546022),(1463,1094504467595583665),(1464,9298240006267967209642),(1465,1116991675178483832),(1466,13355924648408021327914),(1467,1135039612953886861),(1468,139104395591853),(1469,37783211917454912755327005),(1470,139104396075184),(1471,76473708765689468830515373),(1472,68917073748281861346967709),(1473,133057014775922),(1474,124806650757288),(1475,564559297457987292910505246854),(1476,9187505493132220924098),(1477,8966167083895043580058),(1478,15033032734),(1479,118207633670168),(1480,133606165790750),(1481,127001244287006),(1482,136904432885932),(1483,1094495120404078731),(1484,68915929865476964667949194),(1485,927840490828922958),(1486,233653402034223),(1487,981870484633411611),(1488,1288149350664855583),(1489,1974501),(1490,579421830598381365356782805023),(1491,1139547611231748280),(1492,8265123242997524987979),(1493,32342160285471893740576790),(1494,85768014356507),(1495,117657945194519),(1496,409860004838195231),(1497,1035926881885814886),(1498,1630414672786972714),(1499,481935191867514911),(1500,8966144560948835467414),(1501,1094502817254269129),(1502,139103322177693),(1504,32040223987483365108965386),(1505,10588994098295986184221),(1506,616563963442935349424070164674),(1509,227055258525727),(1510,190771374809119),(1512,94012606742575),(1513,14942425704640249831490),(1514,1441218405574606873),(1515,226507784462395),(1516,15053106169082507141186),(1517,1117021915439611990),(1518,136355683942486),(1519,1058466873409659027),(1520,698126666081722410),(1521,8080624277619236724887),(1522,123709823361177),(1523,1062978718568915114),(1524,1085496716705767594),(1525,1085496717511073962),(1526,136905372786797),(1527,562999985562935327),(1528,8966135553199758000274),(1529,7708172341677700124820318760296474),(1530,34458075608699324796076050),(1531,175936222445628),(1532,292766413452714010),(1534,2398342472748662759446),(1535,139102986346675),(1536,136905372541104),(1537,1139547611231649980),(1538,9335174027911947329752),(1540,623997044361412295409799012568),(1541,8744783633163631526082),(1543,75264044999739702894657693),(1544,75264044999739704572657824),(1545,9187505493130475733149),(1547,1139544311153205436),(1548,5132066197313982276875049620709435),(1549,8458542304514273450104985848602655),(1552,104576031414278396255363103),(1553,1121513967375974486),(1554,129206173704365),(1555,481920898283561007),(1556,563008781655957551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400950,get4 s2400950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bac2498a310819 0x13a43bd80cb0f56 0x1bc430588770a42 0x1bf40e980050d62) (w 0x9c424a86950cf2 0x2e61ab80b88197 0x1bf433c841b0cb5 0x170a065c0cb0dea)) (q (w 0x7440d785e70eb6 0x182a138c1ed03de 0x1413885211796 0x19e434a86fb0196) (w 0x10363d5860a84e3 0x286c20dc17314e9 0x1bec2438bdb0df2 0x1484274800506c6))) (q (q (w 0x124e06582710dd6 0x124c282c5050de9 0x182c290865b0cf2 0x179c5f285c28927) (w 0x7b40f781d1035e 0x9c437583630926 0x1434a86790df6 0x103433c42718196)) (q (w 0x13f2206c6eb09d2 0x24442118c231192 0x1ac4378846d128e 0x28c45c4449386c6) (w 0xd8c35886f10926 0x101c5da8a2e8927 0xd8c47a84c908f2 0x196c24985048b87)))) (q (q (q (w 0x32c0028679081a 0x13e45c4440d84e2 0x72c0e885e706f2 0x19e435886f103da) (w 0x124e06580050d2a 0x10ac4648c231031 0x13e635886f10852 0x196c09a8bb10c15)) (q (w 0x124c37a86790dd6 0x1416138840d0a42 0x1bee206852117ed 0x57421c811b1419) (w 0x143437b81ef108e 0x13242bf840709f2 0x73c0e68c190b86 0x18c437786fb0396))) (q (q (w 0xd8c2c484950d2a 0x141432d8135000a 0x124c37a86790196 0x16138840d0a42) (w 0x71a065c2491131 0x9c609a87b110ea 0x1a4a206c35315b1 0x123c3a6449395c6)) (q (w 0xa6c3a544f98916 0x35c3cf81628a0b 0x18c64dc84ea8b87 0x24bc1c782e70efd) (w 0xb8c1728a468cb7 0xd4c25c42e38cb6 0x1bbe135821a8cb7 0x10f60ac81510879))))) (q (q (q (q (w 0x23fa37dc4f31385 0x904196477f8146 0x90625684ab05aa 0x2e62434c2910e7d) (w 0x12b243ac1050022 0x190a44cc47b037a 0x108c5f348f588da 0x2446039809a91ff)) (q (w 0x218a3bfc3550efd 0x1cb457d4863852e 0x27ae14887489357 0x24aa4f6c8af0d25) (w 0x2bbc30f492b8492 0x17cc05187089437 0x28c642a84b0945f 0xd5448fc91f1385))) (q (q (w 0x291e149871c9477 0x25be056896f0f55 0x1792171c0ad05c5 0x1d9253ac6d7014e) (w 0xf54258476583a2 0x8040fd83c495df 0x2ca60c2862c95f7 0x2e2600380090169)) (q (w 0x297a467c8cf0e95 0x1fc04b4b9983fa 0x2bc317409780d6 0x21f43a14bb58162) (w 0x2efe24386e490fb 0x2cea5e3c2350791 0x229a5e4c42503c2 0x3525e5c1f303ea)))) (q (q (q (w 0xa443434bcf91b6 0x2f7627c8bdc97b7 0x3b25f2c07f0a69 0x1cf25f3c3a7022a) (w 0x10243714bf786a6 0x2f6c33b4bfb8dc2 0x1bcc2478738980f 0x122430a46f3908e)) (q (w 0x542c34c0d8c3a 0x185a60ac0110016 0xd4c38347b38f66 0x55c0634c198e8a) (w 0x5445bc415783ca 0x8040098b9882a3 0x2e66214858a96f3 0x180a60ec4710955))) (q (q (w 0x2e742774c1f8f56 0x256e09a895a973b 0x1fea611c3550bbd 0x2b8435144df89be) (w 0x4d42bd899495c3 0x30ae0a488748af7 0x1bec2ad4c2d8252 0x18b400a8bf08df7)) (q (w 0x1a143d58616985f 0x30ce3168bf09863 0x30d634381350e7d 0x258a61bc7ab0c3d) (w 0x123439a4c398df6 0x1ba414a874a9877 0x30fe24586e6987b 0x1bfa618cc310e0d)))))) (q (q (q (q (q (w 0x19f43078c41976e 0x2edc3874c438e2e 0x545c28c32988b 0x4400586369867) (w 0x1ec2ea4637802a 0x1ca460a4c478916 0x18de3818636982b 0x662624c3090d15)) (q (w 0x53c5004199836a 0x31242dc4c4b8cba 0x313603d89209893 0x313e2f2835d0dd1) (w 0xe3a628c48b0c65 0x1b523b3c38b0ece 0x124438246d5987e 0x124439e4c3f8dd6))) (q (q (w 0x122c37546fd8dfa 0x122c2f346eb8e1a 0x122c3a44c538bee 0x2fec25d4c558dee) (w 0x97452f4c578dd2 0x316e00f885098b3 0xcb262ec62d1021 0x2e9c27e893907ca)) (q (w 0x317e20e8aa087cb 0x1212630cab30f71 0xf0c17d4ab39566 0x1a34056870e8787) (w 0x3196117892c98c7 0x1a2a633c8f305f1 0x3b2634c6830912 0x1ce2635c0890116)))) (q (q (q (w 0x1d32636c4870912 0x2a246334c6f891a 0x4d43a24c67845e 0x2f8c3c54c718d1a) (w 0x23cc3c68565146e 0x2dac1db822f1512 0x2a264968ab08f1b 0x29b25f1c3b718cd)) (q (w 0x31bc39d4c6598ca 0xec41e24c6798da 0x31be243874898db 0x1cda5dfcbbf0dcd) (w 0x12343724c73891a 0x8bc17c4c758dbe 0x4140058b8698ef 0x8f41984b878022))) (q (q (w 0x2bb2198c2f705f6 0x8a44e74aed88da 0x31e60c28174939f 0x1652593cb270cf5) (w 0x8744cb4c7b94a2 0x10fc13b88ec98fb 0x234a63fc22f0f16 0x1e02178c02705e2)) (q (w 0xa408b48d38912 0x24843b485e89903 0x44409483c69243 0x321607484049907) (w 0x1c8a643c48f0c15 0x124437a4c898912 0xc0c37b46f58e6a 0x228c38443038ba2))))) (q (q (q (q (w 0x1cdc24886f69917 0x17bc24885e6991b 0x1c14244870c8bcf 0x32462448742991f) (w 0x19025c5c3b11715 0x82c4c646418416 0x25261b88948931b 0x2dfa1d4c3a91419)) (q (w 0xeac4e84a0d81fe 0x39607284648757 0x2522232c89f1549 0xeb4072494988e6) (w 0x274610a88ec81cb 0x2dca43ac14f10e9 0xd8c3214aa598a2 0xd0c0b98b5496e7))) (q (q (w 0x11625bfc461068e 0x29c2fc4c5183fe 0x325626b83ce9927 0x186c38589c30be9) (w 0x540738b0e992f 0x416082800b0022 0xed410c8b730fe9 0x19e4180867c961f)) (q (w 0x92e2a0824a8cf3 0x2dce0fd820d132d 0x1f540e289bb0b45 0x4943c649bb8a2a) (w 0x1e364d88a6d17c6 0x86a5f1c2af0685 0x2edc3844a119422 0x1f8a64dc73f1933)))) (q (q (q (w 0x270c2ee47e385fa 0x1d8c4cd4c9d8cf6 0x1c5a5bfc2af16fe 0x256a620c60f1882) (w 0x2edc3824c9f82d6 0x328e2448b1e9943 0x2db66518b6d0e6d 0x180233cc6790d15)) (q (w 0x1ec439a4ca3993a 0x8240ff8b72994b 0x2dc60748b7096e7 0x22422e82d70661) (w 0x329e1598a0f02e6 0x45a403c089100d 0x318455981a301f6 0xd4c2b0865a9567))) (q (q (w 0x318605884648ac3 0x86a654c4890e79 0x7a23f3c2230fce 0x2a2c0f641e9810e) (w 0xc0417b80049517 0xb14126430185fa 0x1cda126c339066e 0x20cc3334cab8912)) (q (w 0x21c1a6836f0b9a 0x1c8c1578bb9068e 0x32b6153845c8ccf 0xd1a611cc230d2d) (w 0x21f40e34caf86de 0x32ce5db87429963 0x247265ac8d3166d 0xd34402495792ae))))))) (q (q (q (q (q (q (w 0x1d7601e875c996f 0x3032324c6490435 0x74c24c4cb9976e 0x1cd265ec3531977) (w 0x20463484891972 0x114451586489973 0x17bc2398a7d18be 0x1c8c1a683551116)) (q (w 0xa9c4fd864894fb 0x1d84043830105f2 0x303453e8ad905fa 0x1c8c65e873d083a) (w 0x31a43d384890d3e 0x32e463380130716 0x222457e4a7d996a 0x3b407480f701d6))) (q (q (w 0xc6c20f83e8997f 0x283c653883f0ef2 0x2de465f87a90566 0x32d41c58cb918ce) (w 0x9dc1f4431b94fa 0x23b4142820f042e 0x3306244870494fb 0x25045be431b8636)) (q (w 0x52c62f4cc38346 0x211408b4cc59112 0xd1c15787a8998f 0x1cf2664c31b18ce) (w 0x31a4244869f1976 0x3326664834d1997 0x1e9c24486670d3d 0x199e18d8c671992)))) (q (q (q (w 0x68a642c7f11909 0x18c2304cc7998e 0x32e46604cc980c2 0x332c5fb87049973) (w 0x34c6064bf78912 0x332e1c7856709e6 0x21c66584890ec1 0xd341b588bf00ea)) (q (w 0xec058834316fe 0xabc521883f01d6 0x27c1c587a916e6 0x319c1d38cb91992) (w 0x24ec2c647618cce 0xd0c1c4821105aa 0x107420f87a9055e 0xcc01c80b10806))) (q (q (w 0xe2c5bc8cbf0076 0x319c3b08cb50cce 0xcfc61240398636 0x2df40938b851352) (w 0x1ea201dc4751986 0x117401d8ab3143e 0x18402d80631992 0x1d843338cb50072)) (q (w 0x182201cc31b18ce 0x100a01dc61712aa 0xe9c4cd4063883a 0xd1c1a5836f04c6) (w 0xcfe3b1837e8637 0x4b43a8826100c5 0x2edc5e781330e86 0x2b439786cd086a))))) (q (q (q (q (w 0x1a2c38684430c3a 0x1f6c0e98c1a80c7 0x199e12288a68267 0x1a9c65a80631671) (w 0x319c01c866d0b2a 0xeec05088a680c7 0x23bc18d85c30bee 0x1d41d3887d0dce)) (q (w 0x2ee4122826304be 0x1cc43d482af1162 0x18c345873b0cda 0xe42ca861d18ce) (w 0xc6e2aa895480c7 0x1174324806d0909 0x19c46082d9194e 0x1ea41598089141e))) (q (q (w 0x1b3c3988cb50716 0xe40318c6702e6 0x1b60448bb880c7 0x232216cc8f10749) (w 0x9444b4466d84a2 0x295415e88c48ec3 0x94c4b442bd8012 0x83c21189ac9567)) (q (w 0xf2409581a29673 0x32b25b9ca6d08ae 0x1e4c142447388e6 0x117a5bfc2230f27) (w 0xacc230445f82de 0xaa42874c1b82e6 0x36a154c8a9002e 0xc54235450f810e)))) (q (q (q (w 0x96612c8342994f 0x32b60ff81fb05e9 0x28b2518c4211461 0x31b44794a2d8112) (w 0x19b60fe866c91e7 0x1db44f280ed14d9 0x96454c476d845e 0x2a64131834284b3)) (q (w 0x7f412988c298db 0x330e03a89289973 0xc4c39886cf0435 0xcf41434ccb862a) (w 0x1e2c13a823a850f 0x266c0c089ca999b 0x234446b4ccf8ec6 0x230c15788ba91a3))) (q (q (w 0x334618687f50cbe 0x334e10a82ab1531 0x9a25b8c0f516e1 0x3b45b84269800e) (w 0x33560ee88a296e3 0x29e63a98cad14f1 0x12a40d2846310b1 0xfe41424cd78962)) (q (w 0xa1e14382f487f3 0x1a3256bcba315ad 0x1774342868719aa 0xb6c2b2896699ab) (w 0x336618a846b059e 0x336e39486c70435 0x12266ec8d519a5 0x25543874cdf883a)))))) (q (q (q (q (q (w 0x1c3a670c7450dd2 0x21ec0e34c939926 0x322e645870690f7 0x338e011801f05f1) (w 0x1aa45b2c40916c9 0x177c34b86a10d26 0x2d9430c4ce58d46 0x183430486170bb2)) (q (w 0x148441881ec96cb 0x2b419b4ce789d2 0x1b9c24486de99d3 0x1da44838ce899d7) (w 0xa746068c8f19db 0xf7c1eb82f500ea 0x10c4472823f152a 0x33b2677c34d1746))) (q (q (w 0x1bfa678c075053a 0x15b462b4cf38902 0x228a67ac69303a6 0x183c0e989950fbe) (w 0x1c6437f87171752 0xa443a54cf78d32 0x1f543fc8bf299f3 0x21ec3db85210a46)) (q (w 0x170447281af14ea 0xc5c18981d30dce 0x1b7436b8693062a 0xd3436c86e10dd2) (w 0x21dc06a860297e7 0x19643544cfb975a 0x14ac2798cfb0bf2 0x17e65d689550ab6)))) (q (q (q (w 0x2e7c673cce701a9 0x1a8267ec60d0d2e 0x2eb42fc861719ce 0xc4c5d188e519fa) (w 0x1a7447245f9869a 0x2eb43b94ce799ca 0x75c3b94cff8492 0x2b8a680c249014e)) (q (w 0x74c64545db8bb6 0x33d43744ae38d2e 0x1c2461086189917 0x33543ef89629843) (w 0x1f7e34686850bba 0x19624b1c2910cf9 0x1d8c1c346598a56 0x3356513839f04f6))) (q (q (w 0x1a4a67ac1351a01 0x1ba436b860917de 0x33fe09a8cfe9a07 0x2e943d5816b0c61) (w 0x74c5d68cff0c2e 0xd3468186318102 0x14ac2798cfa9a0b 0x341435089550ab6)) (q (w 0x33f41a68d03175a 0x156c2798c3699f7 0x324c1a6874512aa 0x30de6818cfb0e1e) (w 0x52425681b51709 0x100c21f83e108a2 0x9d452d83e907fe 0xb3c1c3821712ea))))) (q (q (q (q (w 0x2d0c61b8cd50b1a 0x2d9e1d78b6692eb 0x30343fc851d0149 0x30de0e988770a46) (w 0x1f6c3f9c7f31371 0x30dc05687ab09d6 0xfec01f49b983a6 0x6744fd862908c2)) (q (w 0xa7446082f512ca 0x205c4ca8ce9048a 0x26e430187ab09d6 0x27ea01fca0f13f2) (w 0x148c17c87f90a3a 0x74c3e2887700ea 0x11c01f860d0d2e 0x23941cc80c3069a))) (q (q (w 0x269201fc37716ce 0x5940ce80fb14fe 0x25cc4fd84410842 0x33a414e88c105ea) (w 0x2b406a84eb102e 0xd3401f870f0c3e 0x23941b980bf13f2 0x25d41bb8cef16ce)) (q (w 0x83c108837e807f 0x118c2b684b8817f 0xfee23889768187 0x21da28ec03f165d) (w 0xcfa4bac1330a46 0xcfe513839f04f6 0x148429185150fe5 0x2b44d2c8770fe7)))) (q (q (q (w 0x74c1a68b571373 0xfc5864b57807e 0xfc59e4b5796ae 0x2f344aa403f96ae) (w 0x2f3613d83e896af 0x17f261bc29d12dd 0x1472677c275184a 0x74c62b403f807e)) (q (w 0x20fc508451d8d26 0x74c26e829d1423 0x180c30b837306ee 0xd343048b650c32) (w 0x5dc2424b65807e 0xa7422e80e305b6 0x33a4098816b00aa 0x1f5451981c7038a))) (q (q (w 0x16b42d2852b09b6 0x1a4c373851d03a6 0x110c1a686db0dc2 0x26bc06a40e3815a) (w 0x225406580808263 0x1a8420489550aae 0x2b40718bef0d46 0x32e01f834d16ca)) (q (w 0x38e0e2844b0971 0x5de35384890d3d 0x136c2d280e303a6 0x2b4674855b0faa) (w 0x1d8c4cd829d181a 0x32e1a680cb074e 0x32c34b856d15c5 0x2902065c03f069a)))))))) (q (q (q (q (q (q (q (w 0x33cc56f8b1f197a 0x25ea065c03f0196 0x126c3db40e3853a 0x156c549852b16f6) (w 0x17bc34f829d0b46 0xd345a18cd50b1a 0x38a225c0cb0912 0x27fc071c9b7080e)) (q (w 0x1a8c39b81d3144e 0x284224dc34d0e52 0x38e1a68a2701c6 0x13ee14e84fb05ed) (w 0x169427987d5066e 0x1af439084110b5a 0x1fcc34f80ad0c7e 0xd340718a93015a))) (q (q (w 0x112c1b983770936 0x38e01f80cb0912 0xbe407f819f15f9 0xe7c11484331442) (w 0x1a7c4728411944e 0xddc07181d30d3a 0xfc06584890896 0x112e0e989b881c7)) (q (w 0x38c353861d069a 0x126e0e98ade81c7 0x1d5c2448bf70e29 0x32c01f80e3067e) (w 0x14340b0808081c7 0x101c08384bb0b5a 0x1c145138ccf1442 0xd340e987b50912)))) (q (q (q (w 0x38c34b870d0e06 0x12a2065c03f0196 0xdcc1bb846b0276 0x4ee0d287b681c7) (w 0x17922b6c1d315c1 0x74c5d6851d09ce 0x4ee09d84ac89cf 0x3354673863109cd)) (q (w 0x139e01f834d1686 0xf6c11484510789 0xddc07188e51422 0x32c23584e706e6) (w 0x12e4231813a89cf 0x14843ea853a8a3b 0x9242ed82c910ee 0x103e25d84b9081e))) (q (q (w 0xcd4161828d0545 0x176c20785a50faa 0x13c0e242a38492 0x13ac3b482a309b6) (w 0x308405681330ab6 0x1a8c22187270c32 0x322c43482e10522 0x139c19f849b19ee)) (q (w 0x1182099c03f069a 0xa8e17b8a590326 0x13cc3ea84fb19d1 0x118c25c85ad0b4a) (w 0x2b43f9813b0587 0x32c1a686930c12 0x26742d088d6881f 0x11ac1a68b43175a))))) (q (q (q (q (w 0x1fcc05682dc8937 0x30e1a680c30276 0x4ee54a8cf112e5 0x180c09d82c30951) (w 0x103c24d88e50186 0x11ac099803f069a 0x1d467640c38196 0xa744b786028587)) (q (w 0x239409d84b10aa6 0x74c0eb86030bbe 0x32c1a6846b0186 0x21dc57940c38266) (w 0x118c25c85ad0a56 0x32c01f88d7069a 0x1634167837f042e 0x32e09980c3017e))) (q (q (w 0xd34349844b0c11 0x4ee23588d68267 0x30c099856d0195 0x327c22d40c3807e) (w 0x15ec2ad839b09b6 0x32e056824912aa 0x2cfa099cb450c31 0xfc61e80c3007e)) (q (w 0xe2c2fc8bf2807f 0x30c3188ce48187 0xe2c66a8bf3069a 0x30c57142dd807e) (w 0x6bc48a85230ff2 0x1c342e286970bd2 0xc541a68cd505ba 0xf12061c03f062e)))) (q (q (q (w 0xebc1d8883f05da 0x30e01f80c31702 0x5dc0e98bad1349 0xc541a68c8f062a) (w 0x1cc216ec0c3007e 0xb745c0840f9912 0x30e01f83150186 0xb7634b82fd196d)) (q (w 0x23a224dc4890e29 0x185a273c2fd069a 0x112c30744fb8a9a 0x112e1a686ff0d32) (w 0x1a5a24bc4970acd 0x13cc273853b983e 0xd34225838f0ace 0x30e01f80c305fa))) (q (q (w 0x32a2225c249122d 0x14843ea8ce119aa 0xd3441881af03d6 0x1d442eb86a91926) (w 0xfc18a83171702 0x30c59780c30e66 0x6bc09a887a807f 0x17942e086e103a2)) (q (w 0x30e34986e714ea 0x20cc0e884890bed 0x30e061808089cf 0x122438689550e85) (w 0x13bc40b8509194a 0x2e7c0408ba109d6 0x18222a6cceb181a 0x180a2a9c6d719da)))))) (q (q (q (q (q (w 0x33b42ad85d90cb2 0x18322b6cbad066e 0x1c342e286970682 0xa7417c80750ada) (w 0x1cd21a0ca110452 0xd042a6456d9922 0x8a404382f88683 0xdd41a683410a9a)) (q (w 0xde43f687e506e2 0x7443b94341807e 0x17ac5d48135014e 0x30dc17b454d8e2e) (w 0x30e30480c3010e 0x15ee34c854d0101 0x15ea2d0cbb70d41 0x2cf41a680c30526))) (q (q (w 0x90c67540c38682 0x279a2bdc6dd13ce 0x2d5a2edc2431746 0x176c606856d015a) (w 0xfc061857b069a 0x2eaa2bdc341167a 0x1c5c30789e7139e 0x176e1a687130db2)) (q (w 0x1b742a989cf13cd 0x33a427d4553869a 0x21c54d8cda89f7 0x1f542af87670522) (w 0xa742ed855309f6 0xfc1be837b1422 0x12245724553869a 0x154c2edcceb0eae)))) (q (q (q (w 0x33cc2bd80c30682 0x1d22061c3410af6 0xb0c17c43419956 0x284411482c3853a) (w 0x9ec501821b0062 0xd34513839f0766 0x91c1634553807e 0xcdc19c80b700d2)) (q (w 0x148429187d509ca 0x20cc2e681af03d6 0x15ee24487210bde 0x139405b8069058d) (w 0x248448e84eb048e 0x25bc14e82f700ea 0x1cbc2ea85f703a2 0x21c22182e10af6))) (q (q (w 0x33ac4b7829d05ee 0x2eb42a98c0d02ee 0x126a034c0c3069a 0x1a41bc871d0aa6) (w 0xe02034c0c3007e 0x289c1cf827b1406 0x1efc2888a94816f 0x17a40e8860d11c2)) (q (w 0x1a5c37f87e506f2 0xfc03487030dae 0x83c56240698186 0x2cd44b78c0c848f) (w 0x2dc123858d053a 0xe2c061803f069a 0x107459242c780d2 0xe2e01f8a270aa6))))) (q (q (q (q (w 0xb0a24dc1cb0a21 0xb0e20e8a2b13f6 0x1c32115c08b0455 0x8ac65a80390586) (w 0xe2c606840f13ce 0x30c01f834d058e 0x26ec430406980d2 0x1a642f580a703a2)) (q (w 0x116a061c46d0dfe 0xf6c54a83a70326 0x11ac27e87e50587 0x1202163c46d0952) (w 0x13f40d280c307aa 0xb1c1a6846d0952 0x185a061c03f00d2 0x2e94306860919fe))) (q (q (w 0x42c0b581cb0102 0x30c1d38a0308b6 0x1a4163846d069a 0xb0c4f340c3807e) (w 0x12a423584fd0186 0x30e01f806908da 0x1672161c46d1305 0x1764301855b03a2)) (q (w 0xe2e5d68ced066e 0x1a5c2f48bfd0c19 0x1f9454a80750716 0x11b4254846b069a) (w 0x78a1c5c4fd034a 0x42c0c08187109e 0x11ac236838b048e 0xe2e167829d09fa)))) (q (q (q (w 0xde44f383df1665 0x30c16189730716 0x11b4254846b09fa 0x183a034c03f00d2) (w 0x1c5c37f86d90196 0x214515821a8187 0xea042c41d16ce 0x157c27987d51742)) (q (w 0xc4c3f2403b8ace 0xee01d838e8587 0xea1c5c54d0d31 0xbf41a6838b175a) (w 0x1a43f682c30102 0x2dc5e6403b807e 0x74416e438b848e 0xec34b86ff0bd2))) (q (q (w 0x1fb416183810716 0xb7601f806905aa 0x27d450b84510185 0x279c24487150102) (w 0xde41a687130e3a 0x1822061c03f05ba 0xa7450b44e595b2 0x13943d584fb181a)) (q (w 0x159c2af84f30faa 0xbf41a689e7071e 0x1c94065861289cb 0x20427283b50dba) (w 0x1a401f834d0186 0x2d9c4a940c385ba 0x101c2d783f28197 0x22742af80810736))))))) (q (q (q (q (q (q (w 0x279c647838f13ea 0x30c38186ff0e0e 0xb741bc837d0196 0x1a417e803f069a) (w 0x32e3f682c28187 0x176a161c7a10d45 0x32c061803b016e 0x17a201dc069007e)) (q (w 0xec34b86ff1446 0xbf401f834d0196 0x30c520403b80d2 0xee01f803b06f2) (w 0xee01d80c30901 0x1a5a061c0a71375 0x26ec43642dd900a 0xc542f58699014e))) (q (q (w 0x177a053c1cb08da 0xe3c2af80c3100a 0x72c23682fd014e 0x72c17e82dc814f) (w 0xb5408580a70dfe 0xc541a6803f08da 0x1a72053c0690076 0x1c4c3fe81cb100a)) (q (w 0xc5418c80a713ce 0xfc03482fd0076 0x674404403b869a 0xec10081ff08c2) (w 0x177448f86008077 0xec1a686770d0a 0x1a616789a0807f 0xfc66a803b18d1)))) (q (q (q (w 0x29e01d867a807f 0x1bec4e2403f807e 0x12b40d289148187 0x14ac2d284b908c6) (w 0x77419a855b0faa 0x1a342ee86710492 0xa7433d86770d0a 0xc542358771133a)) (q (w 0xe0c01f834d0076 0x2f0c65142dd9686 0x19ec34685dd0c02 0x19c43ef86008903) (w 0xec1a68b3f0cee 0x30940b242dd85ba 0x60452d85fd07c2 0x1a41c3846b133a))) (q (q (w 0xc545a182dd19aa 0x4ea272c383007e 0xe1c13d84e50f32 0x33544ce80690302) (w 0xfc18a846b05ba 0x1dc201fcb430706 0x28fc47240699746 0xfc01d8681150e)) (q (w 0xbe414e854685bb 0xb74634438385ee 0x69457842dd8076 0xf7c30084b10706) (w 0x1a041a6831511ca 0x19c41248a870cee 0xfc01d86770d0a 0xb7601d867b05ba))))) (q (q (q (q (w 0x3921c1c3170731 0x169422584b507a2 0x155c3ea84d7112a 0x92426e833503b6) (w 0x2e0450840e58812 0xa744b1837306ee 0x19c4343868b01ca 0x1a0433b86850d1a)) (q (w 0xfc16e83b7069a 0x27dc47240e58076 0x38c508846b08a2 0x38e1b98377062a) (w 0x76e33b89630d0d 0x21a21b9c85b1145 0x228a1e8c2830492 0x38c44744dd8fa6))) (q (q (w 0xfc07280e31662 0x38e16e8b3f05ba 0x155a072cb810731 0x9242048335192a) (w 0x1a34343868b0d06 0xa741a686770d0a 0x38c1d387631336 0xec33d803b05ba)) (q (w 0x12a40c98a9489cb 0x12d4231845b095a 0xa7419a87d50b4a 0xd3418a88e50546) (w 0x1a1c124840903b6 0x1a0433b86850d1a 0x38c01d84e5074e 0x29e053803f05ba)))) (q (q (q (w 0x31a2071c33f18d1 0x104405341db93f2 0x2e0447281db18d2 0x1a04053803f06ee) (w 0x38c05341db8076 0x1632071c1db0076 0x30020edc2cf05aa 0x2bfc1ef80a51462)) (q (w 0x11ac05388e50cee 0xec0718315007e 0xa8e16d813a807f 0x29bc003897f198d) (w 0x2be409e816f1322 0x100c61283e1172a 0x9d42fe843b07fe 0xec0ed837f04f6))) (q (q (w 0xfc19f80bf01c6 0xec33e8c07014e 0x28ec300403f807e 0xe2c5ed40a78cee) (w 0x19dc4fc8bda817f 0xfc01d868113ce 0x76c05f838081c7 0x177c48f86a0817f)) (q (w 0xcfe32b861685bb 0x3172163c315058d 0x90c6344377970a 0x1a0406587e515ba) (w 0x90c053867c8487 0x1a1433d803f0bba 0xde459042438076 0xfc01d86770486)))))) (q (q (q (q (q (w 0x180424d8a948487 0x1f9456e87bf010a 0x1a0401f837506e2 0x21601d82430ce2) (w 0x19f412380b7017d 0x1a04121803f010a 0x31a2042c03b0cee 0x2141bc867d01c6)) (q (w 0x21601d8243007e 0x19f42ee80a70cf5 0x21416386850076 0x2042053c03b007e) (w 0xf6c54a83a70326 0x279c52684fd0952 0x21423680a706fa 0x29e01d8681007e))) (q (q (w 0x2a5403a883b0c01 0x1f9427e84a9034a 0x19c4340846d0196 0x9d45e88402817f) (w 0x42c1c081cb0982 0x2fc12380b703b6 0x20401d867108da 0x2de01f8085014e)) (q (w 0x293447b8a6f15f1 0x11b41be8bc913ce 0xec05380b70d02 0xec33a803f010a) (w 0x16340ed82388077 0x2e0451b403f8076 0x235401f408591ca 0x2de1008c50814f)))) (q (q (q (w 0x251c23684290436 0x2e8c33640bf8fea 0x30ca065c31511ba 0x12a42588471024e) (w 0x300405283df02aa 0x10844b040e388d6 0x80627980d68217 0xebc3f288c901c5)) (q (w 0xdc41ba83630c86 0x1f92071c46d016e 0xc5423584a907be 0x38e23680b701c6) (w 0x19dc342891f0bb9 0x1fbc44f42438cf6 0xb1e46a8392848f 0x1db21b8c7d90b45))) (q (q (w 0xa4c38d437f99c6 0x2bbc0c584828717 0xd94042418b92ee 0x1046365872d010b) (w 0x302224dc3070a71 0x5540b244b58e5a 0xe94220858b127a 0x1b2c39684b51316)) (q (w 0x12744d544b587aa 0x299c5cc88c916b6 0x1b2c39683d5096a 0x25b405287e4893b) (w 0x6d44d5842b0e5a 0xc545ad86cb1032 0x30a25ac49d0de6 0x143c17b40c3853a))))) (q (q (q (q (w 0x17d4385861b0186 0x25b41cc890111aa 0xc5425a874f0622 0x1b2c396849d0de6) (w 0xb4407d89108187 0xbdc50a87c107ce 0x21c0dd800f1152 0xc5467180db008a)) (q (w 0xdc3c543e78186 0xc5436583e706fe 0x23421f3c81b06ff 0x1276365872d0fca) (w 0x127411182871569 0xdfc1f3831512da 0xd9455a42878186 0x1b2c396896d1202))) (q (q (w 0xc541cc8287062a 0x1a940ee87c4850f 0xca42fa85d300f6 0xf8c1cc8c130e9e) (w 0x2e21bfc6cb0e5a 0x313434440b98146 0xca41638c9687c7 0x13a41f185d30232)) (q (w 0x1be4365872d0a42 0x17d430d82870de6 0xf8e352883503da 0x134427f802b0219) (w 0x13bc284815f0286 0x35c420817d0356 0x1ec3e2866b1076 0xf8c06c86a50ba6)))) (q (q (q (w 0xa1c37c884706fe 0xae30d86470e56 0xae01580c31705 0xfbc175829f049d) (w 0xf4c29c843905fe 0x410f8283051e 0x15042b984ff021a 0x57c0a184d509a2)) (q (w 0x153c26b85090f9a 0x13b4277811b02fa 0x1d7c42087c51076 0x22cc0b440c380f6) (w 0x1ec4385809f0e82 0x13a43bd87ab01aa 0x6bc20881ef0a42 0x1b2c39685d301b6))) (q (q (w 0x186c344874d18ce 0xac5ee86a50cd6 0x93e0508bf8843f 0x1a2410f80d90bea) (w 0x17d210fc61b0d4a 0x354050839701ca 0x6bc0f7852109d2 0x1cb434483830ba6)) (q (w 0x2f74352874d0d96 0xae10f861b0056 0x1c6a072c0891085 0x1d1c10fc02b0536) (w 0x1bcc0dd8aef050f 0xac4d182e105fa 0x13403e428f89f2 0x35c0b080d5003a))))))))) (q (q (q (q (q (q (q (q (w 0xc2c4be855080fb 0xa3c364872b011e 0xbfe24a802b0e36 0x3c40a385450871) (w 0x14cc0d281a70356 0x162414b81ef03da 0x191c364872b0a42 0xdfe015871b0d4a)) (q (w 0x1dc03c802f10c5 0x1dec06b80d502be 0xbfc2e9837f09d2 0xbf432386c90e56) (w 0xbfe015871b0c36 0x174c372808718ed 0x319c3a683090522 0xa3c37c82fd05fe))) (q (q (w 0x137a17fc02b0e36 0x1b94141807d04da 0x1dec2a1821d045e 0x21c29082f909d2) (w 0xc2424f85d303de 0x1b243958c670e9a 0x1a9414786f905fa 0x1f6015871b0c36)) (q (w 0x154416886ef040d 0xc2c25682f707be 0x23c0dd80870f82 0x2ab2103c49505fa) (w 0xc2e25884ad07be 0x9b61a8826d0669 0x86c111828d0dc9 0x1f54136870b054a)))) (q (q (q (w 0xc2c0d281ef0a42 0x1a94365872d04d6 0xa7417c802b0e36 0x5044d5426d85ee) (w 0x12b426a874f08f6 0x6940d381ab129a 0x191c39581ef03da 0x12b422a81a28617)) (q (w 0x120c215843a86a3 0x1fdc439437f894a 0x1cb4215879b192e 0xc2c29084e90d96) (w 0x12a41ef86a516b6 0x4dc26643838e8e 0x20ec0af807700f2 0xe0c3a7817f082e))) (q (q (w 0x6d44d5814106fe 0xe346408351034a 0x1484291877b0ff2 0x160c29883b70616) (w 0x9b429987fb0a72 0x1a9432382f705f2 0x2d6c24a871b0c36 0x1f410385d305fa)) (q (w 0xa3c37c82ff0e8e 0x1b2c39586c90056 0x69441d40778e5a 0x1d4048883a826f) (w 0x174c30d86a500ee 0xbfc3a3807d040e 0x1cac364828f0df2 0x20403bc72d0d96))))) (q (q (q (q (w 0x1b94015838a80fb 0x22c044855c8123 0x1c6c183807c840f 0x236c06b407d8056) (w 0x1c007808c84db 0xd3c3f3870a85ff 0x1d3c41387950582 0xe3c58d8bd30a72)) (q (w 0x22c04385d300fa 0x1b24365872d040e 0x3c426a802b0e36 0x20ec420811b02fa) (w 0x1f1413681430c8e 0x13a42af872b0d4a 0x186c03a866b01ae 0x2c6c112832c81e3))) (q (q (w 0x6c41e482d7011e 0x122c1ea8aef0b56 0x3c437c86f317ba 0x41c0d2802b0e36) (w 0x46c0be84f50a26 0x9b40a1883b1082 0x1d4352861b0f8a 0xa6439586470cd6)) (q (w 0xac38d821f0e8e 0x7408d8a4e81e3 0x5840af804d005e 0x13cc28680d701aa) (w 0xac4494414382fa 0x6c6640835082fb 0x26ac5268a770435 0x1b2c396842b0852)))) (q (q (q (w 0x134a103c3e107be 0x57c026801d005e 0x1dec06b80d502c2 0x50c0f7401d89d2) (w 0xe3c40285670a56 0x191c364872b009b 0x19ac352802b0e36 0x10a41d28bc4843f)) (q (w 0x1a2443b874f083a 0x162c2d58aef05ae 0x7bc0d286cb0e5a 0xaf4413430b8d4a) (w 0xbe42e9877904a2 0x1d343c5822f035e 0x1b2c396830b17ba 0x1a940f7809101e2))) (q (q (w 0x10a452684b08617 0x1b2c39684c9040e 0x1a221a7cc670de6 0xc2c1a7874f10ee) (w 0x7bc0f681a50396 0x186c10f834d0d4a 0x11141dc815c8617 0x1e5c62c8741026a)) (q (w 0x1ce41d1877b0cd6 0x1c2c34481d30d12 0x1a94015871b06a6 0x10ac4d5437f869a) (w 0xd3c26481b50372 0xf840b2434f98ce 0xe0e0a8843b087e 0x81c21484bf13d1)))))) (q (q (q (q (q (w 0xdfc3a7834f0706 0x1b2c39686f318ce 0x25c44d54207869a 0x10742158a67074a) (w 0x86a1a7c58b07aa 0x29b455883a517d2 0xbe4083812d059a 0x24a4117816102be)) (q (w 0x3c433586cb0e5a 0x6d40dc89aa86ff 0x74c25b84630b56 0x101c0aa874f0d12) (w 0x2f742c58919069e 0x1dec3fc820706fe 0x1a9418585210a46 0x24630d821f0122))) (q (q (w 0x6c617c81b105ed 0x2d6c03e85d30376 0x1be417e80f118ce 0x62a03ec091051e) (w 0xc1403b4207869e 0x1c6c17b82070e9a 0xbf4078866b0056 0x24403e828f0df2)) (q (w 0x1de23c89768057 0x1f62c581551231 0xea2015c02b050d 0x7b2048c439023e) (w 0x47e29581ef0286 0x12c411f88fb06a1 0xc740dd82f905ee 0x81e1de82848287)))) (q (q (q (w 0x163a10fc23d11e1 0x241c19d4287823e 0xf544c58976851f 0x215c55f88ec860b) (w 0x2941ef8c048617 0x7221a7c46b0fee 0x23721bfc13502d6 0x23b45268ac904d2)) (q (w 0xf5457d426990ae 0x51c0a281c68707 0xe2e65686b0828b 0xe364bb89730951) (w 0x260211cc239056d 0xea61ea82b795f6 0x275c122809f114d 0x29ea1e9c7f10686))) (q (q (w 0x2a0c1d243e38856 0xf9e1f0881d0246 0xfbe06b881f0505 0x1046056828f0f55) (w 0x2e6a18dca850635 0x25dc23d83e700fa 0x10a42b4863c882f 0x2e1400a80110016)) (q (w 0x11ec20b807d0b16 0xf5457d83e7076a 0x2eca005c97700ee 0x29c423d89ab091a) (w 0x10ec25884a90856 0x12344d54011903a 0x2e143168bb31022 0xf845d1842b002b))))) (q (q (q (q (w 0x2e8c00a40778022 0x2a5a00ac01107c2 0x20cc3e243e7894a 0x1d4078848d0c2a) (w 0x9fc4f381750346 0x11e4252821b04aa 0xf9c25640f19676 0x10fc4a0815301e2)) (q (w 0x1dc00a815101ea 0x3c65d1801107be 0x3c434f848d0d49 0x1dc00a81511676) (w 0x86c13a89d481e3 0x2e8c26284c908f2 0x44078800f07be 0x4603b801502a2))) (q (q (w 0x25a44d4834f1581 0x2cec1d18889000e 0x4421f814902a2 0x2c0cc8077002a) (w 0xf7c3fb401190ae 0x21e401f84a90986 0x7ac2948563071e 0x72c1a687e50db2)) (q (w 0x6940dd8a970986 0x1ab425484ad07be 0x6645cd842b0dba 0x11b463a401596b6) (w 0x440058693002a 0x5617380d28017 0xfe3e388e5072d 0xe3a03bc0751379)))) (q (q (q (w 0x2c9c12140f186a6 0x54e0c3818c82a3 0xf340c6c2870871 0x90e3d781ee83d7) (w 0x12b212ac32309f9 0x84423c842f153e 0xfa13fc367042a 0x2845e7403f81b2)) (q (w 0xd3e13a8284850f 0xd1a1f3c31319a1 0x29a20bc34316aa 0x652053c96d062a) (w 0x6dc60a4195864a 0x22c2c341b78366 0x72c3e244798112 0x17a44ca85dc88f7))) (q (q (w 0x2b434344838bb2 0x254c005449d8e12 0x12d6246802a893f 0x222462f814916f9) (w 0x13240a584008293 0x130608f8566897f 0x59a0f4c08303d1 0x196a0aac155014a)) (q (w 0xaa0b3c1ed0fa2 0x8042c744c5891e 0x2934191808c89a7 0xc0e181871889bf) (w 0x139634f87c50c29 0x17aa279ca1b0c1d 0x1c5c38f86d919ea 0x13e6426867d0dfe))))))) (q (q (q (q (q (q (w 0x271227dc8570d59 0x1f5427480a3002a 0x540188132802b 0x148429187f90976) (w 0x12ea27fc357098a 0x18540ee84ff17da 0x543fc861d0c06 0x122c24885210a46)) (q (w 0x75c33844ff86ae 0x180c00a84e30172 0x33200ac4ff10de 0xb4c15682cf0bfe) (w 0x2e61cf890b0c86 0x180c167c29d0821 0xb9c19d42d3848a 0x146c26c899f01a6))) (q (q (w 0xb4c230816b0392 0x180c0968671015a 0xb846178c4b048a 0xe7c4bc89710d3a) (w 0x1a7c199848b0d4e 0x229a169c4c50922 0x1ddc34982e7843a 0x2b410d83db0ad2)) (q (w 0x56405c867108de 0xb4c2008ad502b6 0x25e46178c4b048a 0x1314170839f12e2) (w 0x1a7424586a70666 0x124434f86030d22 0xb4e1a982e282b7 0x194a271cbb70101)))) (q (q (q (w 0x56c33886a1176e 0x56e00a85df0c06 0x409c84090121 0x13dc2808503021a) (w 0x21040ec811b09ea 0x135c0f781ed04da 0x35c274852109de 0xefc60e8b848003)) (q (w 0x29ba086cb950222 0x5bc4c881a312fe 0x12bc4bf81a28237 0x31209cc45108ae) (w 0x10404a80930f2a 0x332020c627011a 0xcb44728045023a 0x3c03f805700b6))) (q (q (w 0xbc411e821b0082 0x117423783c9004e 0x137a02bc6810cea 0xf2401382f10082) (w 0x1a0433a805702e6 0x114c255404187ba 0x10454040938346 0x30cc1ee81390126)) (q (w 0x2e54340811b03ca 0x11ec02b4041821a 0xccc4bf845d0946 0x15e0d180750c02) (w 0x15c57780010d0d 0xb840d180750102 0x18042488683098a 0x19fc245868b0c4a))))) (q (q (q (q (w 0xf34269843880af 0x1a1c03a84ab0c02 0x1a0c245868b0b56 0x7ac04040958922) (w 0x1a1c20480950126 0x180402b84530b56 0x19cc245868b0c4a 0x13141cf86850cfe)) (q (w 0x15e0a084910d06 0x24e0dd8baf026d 0xccc259804100ae 0x1804245868b098a) (w 0x124434180150bba 0x56a02bc2e102b6 0x122c34586010126 0x1244000409385c2))) (q (q (w 0x20433f848b0c4a 0xd4c260891a812b 0x2ebc25883290cfa 0x189430082e1012a) (w 0x19fc339848b0d16 0x1f434340958102 0x15c1df8093012a 0x131417080410282)) (q (w 0x1a0c0ad84b30666 0x1a2c00a85dd0922 0x1f457c40418916 0x6d423885aa80af) (w 0x15e49e80570127 0x1894026c3530099 0x256040867f0ce6 0x19f41948baf0001)))) (q (q (q (w 0x189430082fd012a 0x1a2c02b86870cfe 0x20417084c50916 0x2062c4910d06) (w 0x240433e809505ca 0x180433a8081018a 0x1a1c340867f0c4a 0x1a2c2b484c500ae)) (q (w 0x25624886830916 0x3160dd83290961 0x19dc06185b912c6 0x19cc34586250c02) (w 0x50457c40c38cfe 0x204061809512e2 0x124434180570d0e 0x1314245868b12f2))) (q (q (w 0x18940c68600812b 0x632061c67f0ce6 0x1a1c33f86730c4a 0x86c23780b8821b) (w 0x1004129814d0296 0x101c20486851896 0x20205cc6810cea 0x1a1c30080b9021a)) (q (w 0xf6c1e682e100ae 0x1a0c04a83dd15f2 0x122c34589790922 0x312a05cc4c50666) (w 0xba43428283048a 0x47c00084090a96 0x2e433b80810186 0xf341ee8af90282)))))) (q (q (q (q (q (w 0x15c3438979012a 0x1a2c339867f0082 0x1a0c2ee86010c4a 0x542458491098a) (w 0x26bc482400182b6 0x2a9c3b44041815a 0x17340dd8329135e 0x1c5417087a90082)) (q (w 0x15e248869f05a6 0x15c06c80410b99 0x1c5434f80150bce 0x124430a82e105a6) (w 0x15e03080e88083 0x124461f80410e79 0x31c4136861e8083 0x2e66228744812b))) (q (q (w 0x30e08b8c810f39 0xce424181d70e1d 0x13ac3ed8817038a 0x196a086cb9f1742) (w 0x1fe40e28ce90892 0x2b427587db102e 0x1e4a08dc3530f56 0x22417d411d845e)) (q (w 0x26a09bc22f0566 0x24d204dc1bb0646 0xa944eb413986d6 0x293411541418422) (w 0x2934008414d8436 0xecc43a415b8502 0xabc1e183a6831b 0x43c06141d99486)))) (q (q (q (w 0x8ae0418be483d7 0x1162172c30d1995 0x8544a442e988da 0x10060048a2c8787) (w 0x2c3a224ccad13c9 0x85c59c447b875e 0x96641782588907 0x3402257c82f18d9)) (q (w 0x84466c44c186ae 0xc161c1830489a7 0x10c20a0c2190281 0x2e8c1f444319746) (w 0x13d6656858c87d3 0x278a27bcafb14a5 0x32b44b944ff88d6 0x140e0fd87e68a03))) (q (q (w 0x2f320edc21103b5 0x82404d450f841e 0x144e5b989288137 0x932298c46b11a1) (w 0x125401c424d875a 0xeb610584828073 0x143a0edc20d03b5 0x6d4410420d842e)) (q (w 0xf9e18a83e68907 0x144a04dc0830135 0x21c0a1450f845e 0x144e06c88fc8287) (w 0x2cea039c0bb00e5 0xf2205dc4c704f6 0x2432299c3d9108a 0x2dd229cc9d90142))))) (q (q (q (q (w 0x180219dc33b089e 0x1ec2e2444f94c6 0x150e14a8c548a83 0x13922a2cb5f0c29) (w 0x1a0a272c5cd00f6 0x11722a3c4910082 0x11bc491454d8326 0x1a4c61182dc8aa3)) (q (w 0xcda16ec6970d32 0x30b421d45538aaa 0x155656a841f087e 0x1a32064c1570191) (w 0x187c3a2870f176e 0x16e40d7868a82af 0x1a1c4ba86a28aaf 0x32722adc74b0e12))) (q (q (w 0x220405a455d9742 0x156e2ad8718816b 0x18b22b9c1af0b8d 0x2044601894702b2) (w 0x160e2aa8cde8af7 0x251a16bc2d70909 0x18620accc0302b2 0x312402644858ab6)) (q (w 0x19ec31286730cfe 0xd4c374404d892a 0x17740ee868c8b13 0x11d40ef458d9062) (w 0xc9e19385d683bf 0xd2a2c4c5890dad 0x199215dc3490576 0x634202459d83a6)))) (q (q (q (w 0x97c630418d87fe 0x168e51c83e8880b 0x262c0ca83a10725 0xc161ea8a5b060a) (w 0x10b21b5c36b086d 0x98c50c43a185aa 0x10de46484b0885b 0x2cea151c2d50545)) (q (w 0x11822e9c425109e 0xd1c4fe805b01da 0xabc4b2826305ee 0x1cc04e45db97c6) (w 0x1ce04d80830376 0xe3a2fac9790319 0x74c66b45f997b2 0x16cc0d7861c8bfb))) (q (q (w 0x12ec43f81c68bff 0x2a4c0dd861c8c63 0xb1e06582c68c7b 0x20231fc96d0a89) (w 0x195e3018647984e 0xacc09b83a708c1 0x309c30b465982e6 0x195c5c8465b8102)) (q (w 0x19963008315181a 0x163413d84030cb5 0x88c3f288e50436 0x184c30086030f26) (w 0x14d401b876b0c0e 0x22d232dca0f1552 0x184c144828b04ea 0x134c32d466b8c0e)))))))) (q (q (q (q (q (q (q (w 0xc60188c0d062a 0x180c300858d0cad 0x1f9401886578c2e 0x181c46a803b11ca) (w 0x134c335465b8c26 0x134c40d8c0c89a7 0x83c189866089a7 0xc626980310cb6)) (q (w 0x6942318b630c05 0x176460684b10952 0x187c1898bbb14f2 0x23541b0835f06ca) (w 0x184c018803b06c6 0x180a018c34d0c0e 0xa7c29744d395ee 0x9242258335073a))) (q (q (w 0x16bc26983650c1a 0x16b42d2852b0faa 0x187c0d2846313de 0xf6c40e84b10952) (w 0xd3422186110c0a 0x180214fcb910922 0x1764124840912b2 0x1f94472860d0c3e)) (q (w 0xcd6303861311aa 0x2e4419a8325053d 0x187c00a85d8853f 0x23543f288e50c1a) (w 0x200414f8609032a 0x184c018860b0a8a 0x2c1200ac6190c0e 0xf5403e83a114fe)))) (q (q (q (w 0x181c30980150126 0xf541d08a568063 0xbdc1e08350853f 0xcd604381bb05f2) (w 0x1f543fc88ab0c01 0x7b429085230a2a 0x235430680310c36 0x23942ec860303ba)) (q (w 0x184c30387e50c3e 0x18344e486028063 0xe8630f85d90c3a 0xf06528811d0ed9) (w 0x186c400803b0cca 0x180c0ee80310742 0x17643f2861f11aa 0xc6309860711ca))) (q (q (w 0x77601884b50c29 0x36a1d0c1bb1429 0x184c30388e50c7a 0x86c6778b048897) (w 0x12c4237847107c2 0x184c303844b095a 0x1f9432b839103ba 0xe46309860711ca)) (q (w 0xc41c888df0a89 0x77400a8031181a 0x28c5d685dc8063 0x17b42f187e48147) (w 0x28c33d41dd86f2 0xf6c3f240a3973e 0x112e23688f88723 0x134e2f281d10d25))))) (q (q (q (q (w 0xdda297c1350dc1 0x24f43d445e58896 0x182e17e80f08bdb 0x1e2c14580370ed9) (w 0x24595461b9552 0xc4622183108c7b 0x86a25fc425097d 0x93c34c465b9802)) (q (w 0x1d2a330c5eb0c1e 0x13a414d855f144a 0x1984443878313b2 0xb2414c83aa8ccb) (w 0x198c25c812f0d8a 0xd7442981c70536 0x1fe43ed80a103ae 0x1e0c28289d909d6))) (q (q (w 0xa663308665110e 0x183c34c824f0cf9 0x61c1bb42c98bd6 0x300c27e844b08d6) (w 0x204c5668b12830f 0x2f3c2c7812d10fa 0x2f743d48081023e 0x192c35386cd0e5e)) (q (w 0x3322225c0050916 0x112c3a4446b873e 0x165408a8801013e 0x2f74235839f1102) (w 0x145c0e4444b8f52 0x2bac122812d0506 0x117c0b5862d031a 0x282c10d82ab1056)))) (q (q (q (w 0x1b5405a844b0bda 0xf2c10e82330ffe 0x11ac2ca81151442 0x2f743d4839f1102) (w 0x2d6367809f105a 0x86a0e4c37b182d 0x19c21bdca9f043e 0x270c27587f90cc6)) (q (w 0xd342ef86970c06 0x1aa41c989010b2e 0x107c20e88c30436 0x1a4434e8403080e) (w 0x4f420f893e8897 0x1d7407480890552 0x1a4434e89690896 0x117e47581c68897))) (q (q (w 0x1a54282c4910d3d 0x165e24886948a2f 0x840118b110a2d 0x19c453984108a2f) (w 0x145c4ef829d008e 0x11e01186030d2e 0x165c28bc2af13bd 0x8c588869f008e)) (q (w 0x2bc31440238042 0x106c31440478066 0x124434f839f110a 0x11ac5dc45978046) (w 0x2214521862900ba 0x1a54011869d073e 0x1004314405d8b2e 0x8c45888a1006e)))))) (q (q (q (q (q (w 0x1742cb8695055e 0x1aa40eb8a1288d7 0x22ec3fb834d0d32 0xbf41bd821f0f0e) (w 0x11741c28a0708c6 0x177c030805b0ce2 0x11ac01980470c52 0xabc01186910d3a)) (q (w 0x11e02e85970d2a 0x1a9c4b682a31815 0x1a4434e844b0912 0x88c452405d8d3e) (w 0x12b202ec28100ba 0x75e23782f70a9a 0xa8e10d82a7149a 0x224c0bb86910d3a))) (q (q (w 0x17434c87a517d2 0x1143b580370806 0x5640c340238046 0x10744f08cde80bb) (w 0x13f44648240830f 0x352120c46d04aa 0x21bc29084e91092 0xd8c30a85ef0e7a)) (q (w 0x2d7410d444b86ca 0x29cc1fb446b9296 0x4d43d885071136 0x2c4435086710102) (w 0x8cc08a83cb0736 0x1a5440684910d3e 0x72c0f6454d8c52 0x17b600f885e8b2f)))) (q (q (q (w 0x60c5ff82a10645 0x2ea0c1c899030a 0x9d44b440bb88da 0x130c13b89688543) (w 0x5d412a846d0542 0x212c00680090306 0x121414d8c428307 0x20432183a70b56)) (q (w 0x6ec04181a30306 0x9561298251042a 0x130e00280410cf9 0x261c330c5470009) (w 0x94412a84530ccb 0x6ec0d1818312d2 0x94c52f42558106 0x2acc1d286648cd7))) (q (q (w 0x68c0c182550a7a 0x130a12ac1bb0106 0x1cc1a384850536 0x11bc4c3821b07be) (w 0xd440c2817508a6 0x95419184b1095a 0x60c425800d0012 0x1ce0dd80830346)) (q (w 0xe2404d80c10139 0xc8c0dd80830436 0xc8c25682db001a 0x212c0c180730542) (w 0x6ec041800d0346 0x43c08a80c280e7 0x30a439e407380e6 0x1bd4248809b8d06))))) (q (q (q (q (w 0x24142e8409d800a 0x22e2060c619093a 0x2e7406040c387aa 0x1cfc34380730102) (w 0x131408a82331622 0x336a060c0c3000a 0xf0c4d6828504ee 0xf6c006846d0182)) (q (w 0x4541198b110186 0x22e41d88005098a 0x1cfc13880808183 0x1274060874b03a6) (w 0x2c4400380090a9a 0x1426281150466 0x30c30c80c30d0e 0x183c484871e8183))) (q (q (w 0x30d4467410f8cfa 0x27c087829b0d0e 0x12b446482d5068e 0x11740b5818f04fe) (w 0x1d8410d82ab08de 0x20442885170a9a 0xf6c0068009000e 0x45458883b10186)) (q (w 0x8cc16c88b90466 0x143c15e410f930e 0x4540038c6b1452 0x27441964175930e) (w 0x22e41ed823300e6 0x60e061810f02ea 0x13a42d789171861 0x21c4060852118e2)))) (q (q (q (w 0x56406681cb03da 0x2040b7862d00e2 0x261c1cd83dd0346 0x43c0ba8b890a9a) (w 0x166406d82a1063e 0x2400380c30256 0x9e412284a30742 0x2c440c188c912d2)) (q (w 0x22e41d88233022a 0x306428801f001a 0x12b400f84530345 0x3044c3811510a2) (w 0x30c409a8bae819b 0x1dec0af87b301ae 0x6940f7852109d2 0x1c004854d019a))) (q (q (w 0x20411981151622 0x30c087817500e6 0xe4c15088ec819b 0x45458880c1019a) (w 0x14262810f0466 0x306061810f02ea 0x20c06081eb0345 0x9d41c340c38376)) (q (w 0x25a41cc839301b2 0x115463c82e915a2 0x285419480c316a2 0x30e06080090376) (w 0x33623680c10cc1 0xc944c783a708b1 0x2415c80cd0182 0xde42a3410f801a))))))) (w 0x43c1cc839301b6 0x43e00280c30182 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,68725584355386),(1,4427691511731897073703),(2,1753174),(5,1139547611097399374),(8,9335174030109896728654),(10,1094506665947668510),(12,1053922586415644778),(14,15238852613418722279455),(17,73450914547249491540566080),(18,116009685147786),(21,1982578),(24,123709890822174),(28,126452830773345),(29,1094496220117393614),(31,1026944423119003801),(32,9298194960925038665787),(33,66498447071048940483936394),(35,1094503916765306944),(36,8707921672962785788108),(38,4421941665151403319931971410714655),(43,7158142938951252525190),(44,544757697290793403921059741836),(46,1139547611231650008),(49,1117019161760940129),(52,9298280541963685781725),(54,8966144560948835467411),(55,9335146994218279608473),(57,9187487472685524656263),(59,680079281887633434),(62,136905372786861),(64,46),(66,599232802892935526924194168989),(72,7464223873909382567510261274869794),(73,1121529914053157045),(74,1135035757279698966),(75,828750302903738515),(77,9298194899894626951215),(78,9298212981920617734191),(81,119857236664347),(82,136905372827849),(83,616563661211475943816349417666),(90,1117021914566713464),(91,16376553667),(92,76170960693801026524143647),(93,1139547611231527100),(95,76473745663681218024734920),(96,136904701501575),(97,9187491978484175282311),(98,136904768757913),(100,76170444013849974603464852),(101,75264524637605818181296335),(102,75264672270101354387202183),(104,10552528522490501390358),(113,9335174031211086225629),(114,118761685950611),(115,873790146729820294),(116,873792345753075846),(117,873796743799586950),(118,124804368777350),(120,1585335794821455960),(121,873791246241448070),(122,873793445264703622),(123,873797843311214726),(130,571997215260455925765106925736),(132,11585037196439035723823),(133,132506923385005),(134,623987672012799178688168345631),(135,5050921699085432365145879540785287),(137,72846525446946367144100034),(139,126455112851590),(140,136904701452441),(141,37783175050993310567456799),(142,127008023109771),(143,130869909619371662761017375),(145,1121523315976634537),(152,562985691508891674),(153,1080992561818869790),(155,1094501717474140307),(156,9335169527061702992077),(157,9187577558973267247304),(158,11544125578),(159,15704875146),(160,9335038907827223019674),(161,1121528264047386777),(162,1414190210337841178),(164,139104396075234),(166,75264044954698759489994887),(168,70730425570698807533322271),(169,136904768463029),(170,136902687989933),(171,1135035763588562991),(172,1139547611231649965),(173,626472924403031012219519860930),(179,4612208489316584267836),(180,8412728728488423030978),(182,4427745561524495081490),(184,113812943519879),(187,16644882496),(190,8523382168583599734931),(191,63140865398124028221031242144504447042),(192,1026942225236975816),(195,76473450479738995382894798),(197,76171514204273961841918163),(198,1058470170803470504),(202,1121523315909451977),(204,139104932790453),(208,118761685827751),(216,75264118746180301880623254),(219,1080965626938466416),(224,136351858401432),(228,1139544310683238557),(235,9187573042178493685970),(236,73450877604221746274427030),(237,1035949424760234190),(238,1139534415615557660),(239,1139544311152943261),(243,2398346976348290105366),(244,84122774093910),(256,29058392086),(259,1049465722005741770),(262,1117025214175879373),(271,1058466323519627465),(272,1837524728832122886),(277,84122774093854),(278,139104530219189),(283,73450914556265487358607560),(284,599232500292505204447992463560),(285,8634116677871190270156),(288,5132066197314092988935067343012024),(289,35737886384170),(291,14698438812),(293,15052948530999511834634),(294,7018003432872599576237763171926026),(295,35738087579677),(300,1053963273782313099),(306,981897982156300426),(307,1053955576194228362),(308,616564870211096047189250138316),(310,25841342078998),(312,481918149437284378),(323,265738219356938269),(327,1292583126337929242),(332,9298240000215954710575),(335,5111783787408689523997073242390722),(337,75264598415569415199850690),(340,68917073721254765286047891),(347,8560329705974331457736),(348,981902380739747986),(349,8929210537655118545042),(351,1089990970954113170),(353,1080949679992578107),(355,5050916747929848845424482624012482),(356,15033663584),(359,950309554120777759),(361,4612122917624860860447),(363,1135043461982658740),(366,70730425570698807533371423),(367,1139544312226996437),(369,3579082731498989117471),(370,1013429227600052344),(371,896259761522335770),(372,1139547611231699154),(376,119310837670039),(383,117657945956491),(384,945838393240854617),(385,8855446079355061403737),(386,616566986015761329824378511554),(389,5132029055486136986701180584976588),(392,9298280541962477576307),(397,68010046828697926813081626),(400,8412728726838417309849),(401,9187505488733100589209),(403,15201252107413974097985),(405,562985691509022762),(408,74961665925842512922214550),(410,9187528014428624314521),(413,60154584807748857885839356254906302490),(415,1053962164874338334),(416,136355549855856),(423,121509928083654),(424,9187451442237694853270),(437,9335174030110098137293),(440,11621863147636018077725),(441,13392899209596144156732),(443,76473745663674068514472104),(445,71032804604064704868483266),(447,11585361481450729627674),(449,136905372786883),(450,1094495120471548054),(453,14497112150),(454,616567892931419408538531381442),(456,626472924107896624987082825922),(462,194621209362531),(464,136905574064281),(465,16242229475),(466,16242262243),(467,15705358563),(468,75264524642109967228846280),(469,33853944816845430664478764),(470,1139544861915750605),(480,1040450275608486082),(481,9335147007963584798933),(487,1657391190910009447),(488,100954161428872561898938438),(489,5132014196880787449238776181211167),(497,1139543211641249949),(498,5132066197314019215469570044534936),(499,626468692572330524061378207938),(500,1117025214578606280),(501,1117024664621220008),(503,355825057190371350),(504,7343049349592778218679346689310730),(505,13355929156955920621615),(508,1067482319538479302),(509,9187573055923462799541),(512,1035948325248549011),(514,8412701699742826209419),(518,4612122917624927969311),(519,16644882661),(520,409872651033993247),(521,4612203982417885093917),(523,990912328638890130),(524,2515288693821595256373964144181282),(525,133605831172243),(531,12148105354),(534,8966176086146227085451),(535,5132066196407620016681475903127746),(536,1135039612953886941),(537,1135039063399170220),(539,75264192587205291147804856),(542,1121528813870096557),(546,1022604971449958754996294475818),(548,972895730300936330),(549,8486515705333284651073),(550,626472924218563573681246240962),(551,486447588594540574),(559,37783211921946417352228890),(562,8412701696994047139994),(563,129206509478086),(564,626472924476817976968210743453),(565,73450914551760238665105602),(569,1139544310817661106),(572,1080982118203474032),(573,1139544311757283542),(574,136905574113449),(575,9150688575525389566132),(576,1135026963334447162),(577,9335174029561080225960),(585,131955220553792),(587,194072191443003),(588,4612231007314788229180),(589,123314123386405014953541657),(590,1080983764852793371),(591,626472924403062544563535626318),(592,127008023134343),(599,990912328639283339),(602,1982567),(607,1139539913509404845),(608,37782879876059936313393181),(614,14351864145614343323654),(615,120410415939723),(616,14315123789751604543522),(617,927827290380279867),(618,15089887040847405711394),(619,3481969),(620,3514655),(621,3547451),(622,4612194984015327404092),(623,616563056342643179739413627014),(624,6368958896100940945220405467365416),(625,58829979475999),(626,8486186877130686038047),(627,9150620974240502358075),(628,3383583),(632,136354475982944),(633,1135030266030170142),(634,8486475169637500305608),(635,8560329705974532849870),(636,623992510225402357356692242479),(637,1597518),(638,1139547611231617208),(639,9298280542513307295960),(640,8597218685024632193230),(641,626466576730762747728709083290),(642,15435751488),(644,3481903),(646,3547439),(647,601711403165244852735801868438),(648,83017490464799),(649,123709756252313),(650,3383611),(652,32342381569829139229523994),(654,7708108006276379231926934898704443),(655,80273610948675),(658,1121520016971981005),(661,3547457),(662,1787984033285242946),(663,8634004010904221769771),(664,623997044361407791259945992392),(665,132506654916777),(666,80273610948638),(667,1035908187906162790),(668,270248416054075421),(669,157244793028667),(672,8043465012764586795031),(673,136355549724751),(674,15436791838),(676,3514703),(678,963884129509785664),(679,3449175),(680,75264598429080764441837767),(681,414381199000330266),(682,8892389114799929794740),(683,1116976274834145337),(684,972895731106570441),(685,76171292834328531350454303),(686,157244793782303),(688,4612208489316584456252),(689,3514721),(690,1040450275608510671),(692,1121523315976560841),(694,136355147202666),(695,226505905635416),(696,436899747295649814),(697,8264825958692135903289),(698,4169450608248966889514),(699,2973999),(701,626472924476817994562544238760),(704,136354475212913),(705,626470506330030860124707995828),(707,1080944184179867760),(708,9298140911124588765262),(709,136905372827879),(710,138548934615101),(712,36272091640008665385680948),(713,109412398870107956040917039),(714,1116972981198831736),(715,21476384833),(717,1878069771875614780),(718,563009333223759931),(719,138555109851260),(720,8633486089250492768287),(721,74962293209726507833589975),(723,11585118278274758623261),(724,614091710584585833374241325254),(725,1121530463808970936),(727,3383659),(737,211692274780987414),(745,9335174031210683383981),(749,73450914502215694894686402),(754,76473745663674070930456748),(755,126458199769116),(758,13892771975),(762,9187573052624592257192),(764,123323420671525002857349186),(766,75264192533107112520720443),(767,1116976274834137118),(773,1585386374235431003),(781,8523368657784718016706),(784,8412710713539151020189),(785,27917541402),(787,80273610948666),(788,80273610948672),(789,11584848044704326213661),(790,1026919683100868776),(791,927821796849270862),(792,37782916774041237999403034),(793,963869287847886934),(795,981883686357368922),(797,1008886590141939808),(798,8966153565948462940307),(799,1121522766153744414),(800,1035948325181448397),(801,9003105606939157643476),(802,1139547611097038878),(803,58828234653755),(804,626472622171585122908642017474),(806,76473524235186243129000075),(807,1135006073687965820),(808,8966104026902922125513),(811,138554169851934),(812,1094503366741581971),(813,75264524628591471094153392),(814,1094503917571096746),(815,5132063721132041249219137427275970),(816,138553901924566),(817,14020088505352482938909),(819,914274159763382298),(820,1094495670428213395),(821,1058470171139219594),(822,75264044999738604926918859),(823,1089990971155439762),(828,1117015867252219962),(861,1085494517682217095),(874,136353804828750),(885,136354073329754),(889,16242229462),(890,128658297241706),(894,138553901891708),(937,1094495120471548102),(938,13429788191944845393964),(939,1117024664017289336),(940,2629919),(941,139103321694361),(942,13892935819),(943,157236001497113),(945,133605831188693),(946,157784281145373),(947,106394622792125097779667036),(948,1288079525166702614),(949,11476787334),(951,19260776504),(952,76171514199766513923948765),(953,27808651491857247890653210),(954,1008859099196284955),(955,1094503917638443206),(957,3383599),(958,1035947767907999771),(959,3579078226246335963158),(960,131956831207521),(961,16106922014),(962,2629935),(963,1058466873409683663),(964,968389932254576791),(965,127008023109834),(966,74962330121229603585056975),(967,128657893761130),(968,118211392684167),(969,13893157003),(970,13892804747),(971,120960977592459),(975,2482463),(977,16107962426),(978,16106922048),(979,15436791929),(980,16644882646),(981,157236270161951),(982,118211594543239),(984,166033436925999),(985,20268793886),(987,1441220604597854264),(988,1135043461982617785),(989,139104596893867),(990,292766965087682586),(992,1121523864993988761),(993,1139547611231568050),(994,35738154688534),(996,963850593868234838),(997,2892097),(998,3481935),(999,136354475917432),(1002,3383643),(1003,1135039612953886923),(1004,2842939),(1005,3416379),(1006,2580767),(1008,1134987379708313724),(1009,118207567044691),(1010,9335079445721964413122),(1012,139103322202272),(1013,35737886384166),(1015,13087506587),(1016,14765744323),(1019,9335079443522806939842),(1020,3416445),(1023,16644751418),(1024,16644751390),(1025,16309330098),(1026,436899747295928380),(1027,120411020517523),(1028,14430003350),(1029,16644980800),(1030,16242098240),(1031,9335137988668561154249),(1032,1139547611231699122),(1033,1094504467595583658),(1034,35738154819622),(1035,3416411),(1036,76473745654665222408388792),(1037,127008023109774),(1038,1139547611231748312),(1041,35738154688538),(1042,13624270982),(1043,13893156998),(1044,1035945575462789254),(1045,133605831123122),(1051,75264524642054433703206971),(1052,15503745190),(1053,35737886253078),(1054,123615100291544634567647238),(1058,16174620839),(1060,126454307012635),(1061,16711983288),(1062,1135030266030686301),(1065,94905289007684416478355482),(1066,12416589996),(1067,1695939),(1068,4612208486566060326968),(1070,1135039612953886924),(1074,9187568547372878684306),(1075,1360145915297783846),(1077,2213875024314985824278),(1079,175930249584669),(1080,35738154819626),(1083,175930249584699),(1086,136355146301483),(1088,129207784136843),(1089,131956428505167),(1090,129207784038539),(1092,1139543212648317098),(1093,1139544862318485724),(1094,76472970792326687528386754),(1096,508966138500472874),(1097,118211393175753),(1099,139104060407989),(1101,3416427),(1103,14698438810),(1104,1058466323049865370),(1107,355825057190371354),(1108,1013428127551529110),(1110,1044962120431968425),(1111,16106774592),(1112,1094495120404332698),(1115,68917073748282960992985282),(1116,127558852665479),(1117,1058469622188753101),(1118,702630265642000443),(1119,8412710711340798935190),(1120,118211594494102),(1121,8412728726839155589314),(1122,968389382498336903),(1123,8412701705241055789210),(1124,9187505493132019597506),(1125,120410617782426),(1126,58828167438379),(1127,76171181577315914944430106),(1129,131956831363169),(1130,8412728729038447247554),(1132,968389382498762887),(1134,1035947225669820618),(1135,136904298913952),(1137,136905573728361),(1138,8412728729037172129949),(1139,103915862712458),(1142,1053962173465329862),(1143,1094498968963555482),(1145,9150666051479267909830),(1146,76473745663672971553325268),(1151,1139539912234213546),(1152,8412728726288393060509),(1153,98416760938634),(1154,1288077324264357913),(1157,1099011915513651410),(1158,1292566082363932698),(1159,1121520016703504534),(1161,70730278001252019864174786),(1163,13356005721448725102666),(1164,136905372786864),(1170,1121531012893655225),(1171,564565645462391544464620978314),(1172,1040449725517127830),(1173,104576695564622343550132250),(1174,13893157031),(1175,3579082731499056414746),(1176,1139539913509396685),(1177,1139539913509298381),(1179,1099011914909573335),(1180,133605831155925),(1181,129207314800782),(1182,132506655146153),(1185,193528878342232),(1186,118761685926067),(1187,1139547611231781084),(1191,138555110088899),(1192,4612172457769041354808),(1193,76473450479740094625972418),(1195,62567150454755190760529942),(1197,94904624852840169098043423),(1198,981904030141407378),(1199,1085497268072374471),(1203,616567892894588977933727752392),(1204,13893189767),(1205,136905573990553),(1206,136904298954967),(1208,136904701657257),(1210,73446855664506345747865631),(1212,136905506963637),(1218,129758144356491),(1219,127008761307271),(1220,120960977551507),(1222,1058472370632253645),(1224,136905506832565),(1225,75263897389754469116870841),(1227,74961665925842512922607814),(1228,1058466873409683661),(1229,9298276039463033012434),(1235,1139544312227045589),(1239,157788307726395),(1240,1044962122311327951),(1241,1139543212379832525),(1242,4612095881731566403615),(1243,76171292834334579537576138),(1247,4929207435329698817189611755372738),(1248,4612208486017445355549),(1251,157784281153592),(1253,9298240006267967611082),(1254,626467483757186866425871523994),(1257,16107962398),(1260,157234122448925),(1261,1139543212648267957),(1262,9335169527061367455956),(1267,9335079443521531822237),(1269,1117024657037074511),(1270,16107814976),(1271,14020088509751939129436),(1272,8929206035155875692742),(1273,1085494518957547718),(1274,1085494518957662409),(1275,1121523315976626377),(1276,8966203116541158547657),(1277,132506990485703),(1278,873796744135131270),(1279,623996742166823858302160109778),(1280,1094504467595583690),(1281,1139544311555875029),(1282,127558852591785),(1284,8855486620551492485288),(1285,1085496717980950733),(1286,9335169527061702738093),(1287,133605160050835),(1289,4612208489316651565116),(1291,1085494518219423945),(1293,1135026959375114270),(1294,1058470172011749515),(1295,8486470663288824971398),(1296,127008761258150),(1297,3579082729848245280797),(1299,601710194387062244390360170690),(1301,9335137998014275797193),(1303,8855419025868774957083),(1306,133605831139541),(1307,8929264583050610270409),(1310,1139544862318362829),(1311,1135039612953878729),(1313,1094498968963571890),(1314,1121523315238314134),(1315,136354475212879),(1316,9187573055923731357912),(1317,1085496717980852429),(1318,9187505488733838868674),(1320,127008090284167),(1322,968391031765778567),(1323,623997044361412295409798979800),(1324,1121514518809747640),(1326,1139539913106604205),(1327,129207784521866),(1328,129208119345182),(1330,1121528813870399704),(1331,139104932921525),(1332,1040450824424702118),(1333,8412701704141543784598),(1334,1040455773166624934),(1335,136905506881717),(1338,8043708243427744768027),(1340,601708682971479263127449272524),(1342,74962293200719308108980422),(1347,15034073146),(1348,1040450824827379910),(1349,292766964282376230),(1350,1630414672719790122),(1351,130306826453197),(1352,626472924476817990714052501698),(1353,15771574302),(1356,8634067138824709456076),(1357,1040450275608436886),(1358,15033311290),(1360,129758144512172),(1361,1121528813870399654),(1362,1117010367413059752),(1364,118761685901447),(1365,9335174029561080512725),(1367,120410416398475),(1370,9187568539678377894089),(1371,129207784661199),(1372,129207784562827),(1373,127007486197961),(1374,1058472920723677391),(1377,1049465171377447046),(1379,103908211286058),(1380,1035947225669755014),(1381,1008925627905581208),(1383,1026942225639629000),(1384,1121529913046376658),(1385,9187564043225576104141),(1386,129207784546474),(1387,76171514199766512648683714),(1389,1121529913046425813),(1390,16107814970),(1395,113260167282715),(1396,131951865233435),(1398,76473745663680668939780263),(1399,1121528813870317752),(1402,1139544312159985845),(1404,98967590600762),(1406,9298276039463032750258),(1408,13825220666),(1409,13825351710),(1410,98967590600734),(1411,16107814942),(1412,98967590600768),(1413,15033032768),(1414,15034073152),(1416,1094503917571063974),(1417,1094503917638443174),(1418,995415378779332754),(1419,16108003425),(1420,138552290541665),(1422,136355548954703),(1423,136355549659256),(1425,9298172442926029996188),(1426,1080983771161567322),(1427,1008926173768163386),(1428,1103507265045233832),(1430,128657893703759),(1431,138553499172988),(1433,16107962574),(1434,119860592648282),(1435,136355548954721),(1439,131956026753114),(1440,13826023521),(1443,10470252679),(1444,15435751482),(1445,1058466873409249419),(1446,117660160565278),(1447,133605831221461),(1449,1139544861982810317),(1452,3947895998738931843119),(1453,136905372663977),(1454,1094503917571219657),(1456,1139544862318485692),(1460,65894353330339971014918343),(1461,9150666051479267508390),(1462,136355549855950),(1463,1094504467595583665),(1464,76171182131329593450250374),(1466,13355924648408021327914),(1467,1135039612953886861),(1468,1925315),(1470,139104396075184),(1471,118211393167499),(1472,68917073748281861346967709),(1474,124806650757288),(1475,1026919682631073959),(1476,14631002247),(1477,1094502817254269082),(1478,15033032734),(1479,118207633670168),(1481,127001244287006),(1482,136904432885932),(1483,1094495120404078731),(1484,1139547611097522381),(1485,927840490828922958),(1489,1974501),(1491,1139547611231748280),(1496,409860004838195231),(1497,1035926881885814886),(1498,8080601732130087682126),(1499,481935191867514911),(1500,8966144560948835467414),(1501,1094502817254269129),(1502,139103322177693),(1503,136355683876942),(1504,32040223987483365108965386),(1507,1044962121572728967),(1508,9335174031210683146397),(1509,43435205845018),(1511,25841342079002),(1513,14942425704640249831490),(1514,1441218405574606873),(1515,226507784462395),(1517,131947905540154),(1518,16644980950),(1519,1058466873409659027),(1520,698126666081722410),(1521,1094495670428688586),(1523,1053967118582825098),(1524,1085496716705767594),(1525,1085496717511073962),(1527,562999985562935327),(1528,8966135553199758000274),(1530,34458075608699324796076050),(1532,292766413452714010),(1533,8855491110951476633678),(1537,1139547611231649980),(1539,131955220553786),(1542,16644882462),(1543,75264044999739702894657693),(1544,75264044999739704572657824),(1545,9187505493130475733149),(1548,9298212975316300472413),(1549,133605831139475),(1555,481920898283561007),(1556,563008781655957551),(1557,1026919682966642856),(1560,157245868032106),(1561,73450656238788712510881960),(1562,1080992560945946667),(1564,4612167953620597465117),(1565,128658296430698),(1567,126458468679770),(1568,8634085152665811509295),(1569,1053965472737525807),(1570,76170369974642956996829215),(1571,1116976276310319127),(1573,1094503917571096749),(1575,9298086840441269624910),(1577,136353804419100),(1578,136355549724784),(1579,940910601039015841510602686524),(1580,1058470171944542346),(1581,127007485780103),(1585,1135026961186545691),(1586,127008761372879),(1587,16644980966),(1588,16644882490),(1589,124808999395466),(1591,136355548913776),(1592,1135035757279698987),(1593,131956831314032),(1594,133056343687246),(1597,74961924184764789455667320),(1598,74961665925842512922607687),(1599,72846414748459278966317232),(1601,127008761061545),(1602,581900130890490747562029564038),(1603,14362239006),(1606,131956832125040),(1607,136354878668890),(1612,72543592461755873944264735),(1613,72544183234950541930258463),(1616,69521277890198554091577375),(1619,136904567431383),(1620,138553901154425),(1623,1139531116342124698),(1624,94909827478717237681414170),(1625,74962034432815491925270559),(1626,136355549855841),(1628,71032804631086303169601739),(1629,4612231007314788229179),(1631,614091710621479301175191879814),(1632,126458467917914),(1633,1040449725517127703),(1634,1139543212648317117),(1638,8634116679520659103951),(1641,8966171583096624423118),(1646,4929204958542815210260297317679298),(1652,12765561280206010277919),(1653,136354878570574),(1654,3394610782212584628246),(1660,1135039055814991951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400950 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4c0c0818f08b9 0x84418f84ad12d2 0x1da2066c0cd021e 0x1ec0d287b70eb2) (w 0x184c23d87030c9e 0x40434085cb1096 0x30c066810301fa 0x1400380090a9a)) (q (w 0x33606086f28187 0xc5455440c38186 0x1732061c0c3021f 0xa1c03d85e70a26) (w 0x20409a849104da 0x12442a286f50d06 0x3044b4825d000a 0x2192061c10f0186))) (q (q (w 0x59442a81a307ca 0x5c40aa892d003e 0x86c32d822707be 0x2e8c006800915ae) (w 0xe9c32080c300e6 0x43e060896904ba 0x43c1d38adb0199 0x336060896904ba)) (q (w 0xcb410a849f04d1 0x2e8c1408011101e 0x3403980cd0cc2 0x195a039c0c30182) (w 0x5ac4268481021a 0x2e2403881a3018e 0x10ec4a38979094e 0x9dc13c866f074e)))) (q (q (q (w 0x374122825108ce 0xc6414e81810042 0x1e444b48a4d063a 0x22c11888c514aa) (w 0x245d180731552 0x8606180c1001a 0x251a039c0c10f02 0x324063804304fa)) (q (w 0x158c1c7834d0aba 0x1c4290852909d2 0x1c0d281b503de 0x37417e8a550012) (w 0x2e240618aa9063a 0x10e04588c5055e 0x9dc4a3829b0ab5 0xc644258a4d0302))) (q (q (w 0x1e0c0218969055e 0x14554808b118a 0x30c0068491096a 0x310c021c0730042) (w 0xabc23380810186 0x8c44628a4d096a 0x1c4c0068aa90116 0x30c02180c10e2a)) (q (w 0x1c424886ec80e3 0x30406180430e2a 0x1a6401087a48087 0x185a010c0430186) (w 0x16c4504043889e 0x1f2c3db405b80be 0x1ce4b68b3280e3 0x3065c38b851545))))) (q (q (q (q (w 0x186c6668b5d159d 0x30e01d822f050a 0x4f2063c2a703ad 0x3265f482530216) (w 0x84418782a709e9 0x646148628819b 0x154417a410d8fc2 0x2fc2087ca4d0436)) (q (w 0x30441cb412b82de 0x5c6139841882ab 0x22b20bac7dd13b1 0x22431441298252) (w 0x10f40f241838116 0x75e24485d4830b 0x94c3c584890b99 0x17542e585bf1186))) (q (q (w 0x75a0f2c5c1062a 0x16ca0ebc5cd062a 0x16e40f5c081176e 0x1e2c12885c50b9e) (w 0x16fc2e088c303ae 0xa540ebc1e50b96 0x83420f85a283cb 0x230c18a81e50ba2)) (q (w 0x2dba0f2c5cb0b7e 0x121c015420d883e 0xc542ea820d044f 0x16fc461841f087e) (w 0x89a106c1e50b96 0x172c46a827b144e 0x89c2ea42318b7e 0xbb44ff4227862a)))) (q (q (q (w 0x172c25982270b52 0x7941868313062a 0x96c09e420d841a 0xe7c1ff8813097e) (w 0x8342eb865f0846 0xa040f28231061a 0x230c18a85d503ae 0x75e18985cb0b7e)) (q (w 0xe6c0e981350a31 0x266c2dd85b7013e 0x2f8c1578245118e 0xc3425984870056) (w 0x16e42e783150baa 0x172c2df88d503ae 0x2f406d41e58626 0x9dc46387e90992))) (q (q (w 0x121c0158be3055e 0x235418a85d51186 0x175c18985cb0b7e 0x7ac2e740bd83ca) (w 0x2f42e285b903ae 0xe4c1b180c2817b 0x1741c8881c83af 0x7445de85b083cb)) (q (w 0xe4a0f5c5bb017a 0x13a44ec85b1010a 0x175c0e981ed0a42 0x16ec05e85bf0b96) (w 0xac24685cd0b66 0x89e05e8bbc841b 0x7b429084e913b1 0x89c12785b08463)))))) (q (q (q (q (q (w 0x16e42d985bb041a 0x89e05e8392841b 0x35c2e280750709 0x1712119c4e90f56) (w 0x13a42dc85b30f56 0x1d446a80d084ab 0x95415783850ca2 0x2f42df85cb09d2)) (q (w 0x175a068c20d0b66 0x148443b81ed03d6 0x3462dc85bb01a2 0x12c20f5c1d30a39) (w 0x8cc2d941938326 0x2f610680bd0b72 0xec1b188770bad 0x2f429080d1044e))) (q (q (w 0x2f62dd85b9041a 0x3461cf8a0b137d 0xaa106cb110055 0x293453c40bb8176) (w 0xaa113c36d06d2 0x11ac2ed42339486 0x806100856684ab 0x9b2134c3630615)) (q (w 0x17742f88273826a 0x9f61da8b2884f3 0xaa13fc363068d 0x3374015428788c2) (w 0xaf618a84f48543 0x235216ac1ff0412 0xaa16cc03b1776 0x1f0c015430b944e)))) (q (q (q (w 0xc4e01d8946861b 0x9a218fc63d0055 0xfec060426986ea 0xe7c5ee432580fa) (w 0x11dc485432d8f52 0x74c08d437593fe 0xe46409802a870f 0xaa1f2c39f12f1)) (q (w 0x5bc01542af855e 0xfee238802a82df 0xaa20cc4750055 0x1164015443d88b6) (w 0x113e22e802a887f 0xe921cfc39f0055 0x114c01543a58886 0x115622b802a88a7))) (q (q (w 0xaa228c4510055 0xa9c015445788da 0xaae155802a854f 0xafa156c2ad0055) (w 0xad401542bf8886 0xace159802a856b 0xaa22cc46f0055 0x110c406417382e6)) (q (w 0x1176221880a88b7 0xe8a230c8b10055 0x23bc01543a38886 0x11be4cd802a88db) (w 0xaa238c9470055 0x269c01544759322 0xf0e1e1802a88ef 0x277223dc9ff0055))))) (q (q (q (q (w 0x110c4f844818886 0x129e501802a890b 0xaa256c9f90055 0x1bc01544b58eee) (w 0x12fe3b1802a80df 0xaa261c82b0055 0x110c52b42df85be 0x13d6524802a898b)) (q (w 0x28da28bca010055 0x1d4c01545198886 0x14a6548802a8a3b 0xaa29ec6430055) (w 0x29bc0154547941e 0x156e49c802a8a9b 0x2ad22ccc6510055 0x19a401545a38886))) (q (q (w 0x16c64db802a8b53 0x11fa27fc44309fd 0x2d3c015447f8886 0x16fe408802a8b6f) (w 0xaa2e5cafd0055 0x24dc0154237846e 0x1756326802a8b9f 0xaa309c4431419)) (q (w 0x253c015461b946a 0x190e5d3802a8c7b 0xaa326cb970055 0x2ee4015464f9716) (w 0x195e601802a8ca3 0xaa27ec4fd0055 0x2bd4015446988d2 0x8b6116802a8cb7)))) (q (q (q (w 0xaa32fc9790055 0x1974015466597e2 0x19a62218bdc8cbb 0xaa344c4430de5) (w 0x110c63346959896 0x1a96221878c8d3b 0x2efa358c44318e9 0x242c01546c98886)) (q (w 0x1b76576802a8d97 0xaa372cc1b0055 0x11cc015441b8836 0x4e6221813888e7) (w 0xaa376ccbf0055 0x1b4015450f8a1e 0xee01d802a80db 0xaa377ccd30055))) (q (q (w 0x2f2401546f397c6 0x1be653c802a8deb 0x62a298c4430a61 0x30cc015418b8886) (w 0x8e622182388df7 0xaa385c8f50055 0x2dc01542e985d2 0x1c6e40e802a816f)) (q (w 0xaa071c0e30055 0x2c4c01540bf817e 0x24e049802a8e43 0xaa337c4430cdd) (w 0x200c01541d983b2 0x4de09b802a8e4f 0xaa2a8c5510055 0x110c15d472995a2))))))) (q (q (q (q (q (q (w 0x5600a802a8577 0xaa0acc1590055 0xddc01545d38ba6 0x17962f2802a86ef) (w 0xaa2edc5db0055 0x15ec01541df83be 0x10b6216802a8af7 0xaa32cc6590055)) (q (w 0x17d4015472b92ea 0x30e061802a8beb 0xaa0e4c1c90055 0x110c14f42418482) (w 0x4ae095802a853f 0xaa235c46b0055 0x43c0154047808e 0x17602e802a821f))) (q (q (w 0xaa063c0c70055 0x3340154385870a 0x8e011802a819b 0xaa042c4430109) (w 0x79401541d783ae 0x346068802a83cb 0xaa151c2a30055 0x9540154227844e)) (q (w 0xb6616c802a84ab 0xaa189c3130055 0xdd40154325864a 0xae1f2802a86eb) (w 0x1a82161c2c30d0d 0x1a5c301867112b6 0xcd619a87c087cb 0x50e0dd8143063a)))) (q (q (q (w 0x169a19dc2490675 0x13042ef437186e2 0x12ea221c6a10d26 0x3ec24144c18ff2) (w 0x186030844e8907 0xea2d3c4070b39 0xc541c9872d86ca 0x7760ee84ca8e6f)) (q (w 0x29a239cc9fb13e5 0x135c21c423d847a 0x86a293c1ed0a4e 0x282c20e82df0e72) (w 0xec415b42df873e 0x4123a0c3af0426 0x1d040dc81b5172a 0x163445e86a8820b))) (q (q (w 0x7440ee8732836b 0xed410981cb03a6 0x12439241dd8766 0x1a040ee80ad04e2) (w 0xebc0818aa51362 0xec410b810101fa 0x14f20eec7030766 0x7746538633091e)) (q (w 0x8641da83af0102 0x40407e8b051612 0x329c37841dd8206 0x7745d9840f0922) (w 0x77608080fd0206 0x173a109c1350101 0xebc0ee83b5090e 0x18ca0eecca70e62))))) (q (q (q (q (w 0x40c07e81dd091e 0x6441e342178202 0x2a94248884b0e46 0x40431983b1075e) (w 0x85c39380fd0206 0x41c54540fd83ba 0x1c4c5d18b168203 0xd943f840fd81fa)) (q (w 0xdc3c441038fde 0x151400f805f0a6a 0x25423485d883bb 0x21c40e581d303a2) (w 0x29845c98601026a 0x7fc6438801169a 0x1d404680fd0c06 0x1e2c040801f00be))) (q (q (w 0x7c29a803703ba 0x17b4046401f80be 0xb444b58800806f 0x77602f895d0572) (w 0x17c04680211001 0x97c00f8288842f 0x77610b822b03ba 0x774179801f0515)) (q (w 0x1da4056828e803f 0x2aa4412828a83bb 0xda10bc28505de 0x14da01bc21700be) (w 0xdc04181e90922 0x316c076403780be 0x9402f80370796 0xde1398080804b)))) (q (q (q (w 0x9b2012c7930049 0x122c3d4865d10fa 0xa643384083800a 0x188413c809510de) (w 0x3f43b8822511aa 0x1a7c43b8682812b 0x197404a41e98e7a 0x20c0dd84fd03d2)) (q (w 0x153c29082eb05fa 0x20427684e90922 0xa740ff803501ae 0xa24002825f043a) (w 0x14247879704be 0x9c046801f00ea 0x20e01282f300be 0xe4a04accb10ffd))) (q (q (w 0x2f020f4cb1512ba 0x33a439781dd006e 0xbac33c848b0dd6 0x13ac27688170a9e) (w 0xa74140800501ae 0x25ac160802d043a 0x257415c82d103d2 0x23400f80750106)) (q (w 0x94179805f004e 0x3cc15f86fa806f 0xdc07b80f505e6 0x17c012802703fe) (w 0x9cc00c408381fa 0x3b43138c590102 0x9401380370106 0x7e03a805f003e)))))) (q (q (q (q (q (w 0x960da858d0ce1 0x9e42680a3066d 0x2c5201bc4570275 0x7fc1e04083867a) (w 0x3d655c80e8811b 0x261207bc01f0ab1 0xf843e041b584f6 0x7a607e855483bb)) (q (w 0x1f9210bc0fd0435 0x3f43fb421981fa 0x8ae07e88c28437 0x259a139c0fd124d) (w 0x3f4464427981fa 0xa3e07e83208517 0x131214cc0fd08f5 0x3f422642bf81fa))) (q (q (w 0xb4607e8a4c8583 0x254a177c0fd085d 0x3f429442f381fa 0xcf607e86208643) (w 0x2402191c0fd0645 0x3f453543af81fa 0xece07e89e68763 0x22321dac0fd0c59)) (q (w 0x3f44e643c781fa 0x60607e81808797 0x22fa1f0c0fd0ba9 0x3f4328440f81fa) (w 0x113607e8468885f 0x304a234c0fd181d 0x3f4232447b81fa 0x131607e864888cb)))) (q (q (q (w 0x19b2154c0fd0551 0x3f403644ed81fa 0x140e07e850280db 0x1be2294c0fd1971) (w 0x3f446a455581fa 0x175607e8b808ab3 0xf4a310c0fd11c9 0x3f437d43d381fa)) (q (w 0xfe07e803e8c5b 0x29a319c0fd1855 0x3f424f40a781fa 0x192607e8b86893f) (w 0x56a26fc0fd09bd 0x3f40a6415b81fa 0xdde07e8376829b 0xb1a2f2c0fd0bc9))) (q (q (w 0x3f42bd42c781fa 0x10de07e84368af7 0x1012182c0fd0609 0x3f42c1440581fa) (w 0x30e07e80c28b07 0xa7a120c0fd0481 0x3f4235429f81fa 0x43e07e810e88d7)) (q (w 0x552060c0fd0181 0x3f41bd415581fa 0x79607e81e486f7 0xb62150c0fd0541) (w 0x3f40eb42d981fa 0x95607e825483af 0x89a151c0fd0545 0x3f4042422781fa))))) (q (q (q (q (w 0xdd607e8374810b 0x9a2192c0fd0649 0x3f4068426981fa 0x5a607e816881a3) (w 0xb7a328c0fd116d 0xbb456440fd81fa 0xfdc09a867285bf 0x7e40fa85071136)) (q (w 0x141c3d886728a0f 0x23604685648a0f 0x19b6569856585a2 0x11aa33cc2930d55) (w 0x952340c39f1496 0x282c2e7821705b6 0x1ada12ac39f095a 0x115c47142db8526))) (q (q (w 0x173e14886b6895b 0x232378c39f156d 0x87c2cc46f9862a 0x87e157825d078e) (w 0x25b22ccc4110c09 0x2f2c35546fb8076 0x1bcc04f82510c0a 0x7c411586511196)) (q (w 0x176c12c4703855e 0x201c114851f0ab2 0xabc25087030a3a 0x122c366470383e2) (w 0x288410b84590e27 0x22ec257851f022a 0x1c0c35781f10d96 0x297a257c39f0836)))) (q (q (q (w 0x454510821704ae 0xe7c20d81f10a3e 0x12bc1558a1d0e47 0x197c38944af873e) (w 0x1c8c0888263031a 0x12bc2ac835f1442 0x1c0c35781f1073e 0x1b141b98916895f)) (q (w 0xd9451f86d10b1a 0x7d41a6855906c6 0x1b0434781f903e2 0x4d40e887bc86e7) (w 0x27c05886730bc2 0x1b422c6c6c10d1e 0x15d4203840908e2 0x15fc28681630006))) (q (q (w 0x7d4339813507ee 0x1954102820303f2 0x12aa001c6cd0d82 0x2a3c49e81b908a2) (w 0xf54049858b0182 0xa2c00186c500fa 0xdcc1c9848b0d9a 0x1abc1db81f1095e)) (q (w 0x65c52c40038e06 0xabc292890f0546 0x1244357416383e2 0x58e00186bd02c6) (w 0x58c101c4890d99 0x3d2001c0030d7a 0xe7c12e865d0836 0xd9c17740f583e2)))))))) (q (q (q (q (q (q (q (w 0x1b04283865482c7 0x1b34355802101ea 0x1abc24886bd0916 0x81600185ce81eb) (w 0x1b1207ac6c501ea 0xbf42b74205840a 0x147c06a854709d2 0xd3404f86050f2a)) (q (w 0x9743c388a111b2 0x3d415780030d6e 0x1952177c2050d56 0x147c12f84610b1a) (w 0x1aac17786590f5a 0x3d607a82af040a 0x81612f879508c1 0x814355800305b5))) (q (q (w 0x1af41688202840b 0x7c412a85db04ae 0x19e2101c6f301ea 0xabc00186b70f5a) (w 0xbec547895e85b7 0x22420d840104ce 0x80c16d851f0cb2 0x81415780f50de6)) (q (w 0x19cc51185e08407 0x151c03680af05fa 0xd3400186b70d1e 0x103c1b680b284cf) (w 0xabc28f808b085e 0x80c1338203040a 0x80c24586ae8407 0x2d6c2a68b84840b)))) (q (q (q (w 0x1a04068410b8216 0x2a3a133c4f501a3 0x162c28f8323056a 0xd3403d87970b7a) (w 0x7dc17e838f05d6 0x15e42a780030d6e 0xa0c35580210ac6 0x4d41fb857d0a92)) (q (w 0x1af413386c10ce6 0x3d410186af0922 0x7cc32a81f903e2 0x814366860503ea) (w 0x7e65ad83248007 0x1b3424886bd0006 0x3d410186af040a 0x3d61a984988007))) (q (q (w 0x196c444863316f9 0x190a101c39f127a 0x246403e8377024e 0xb42093c3d50126) (w 0x81622b805d147a 0x19ca0f5c60b03d5 0x1acc0fb81f50b32 0x7d420840038006)) (q (w 0x123435e426783ee 0x99c30242db8006 0x123c3c586ae84cf 0x1acc12e82db0006) (w 0xd1a133c67304ce 0xcf4131825704e6 0x1784139ca4508ca 0x1abc04f80a10d66))))) (q (q (q (q (w 0x1d445384110d9a 0x1aac1f78487091e 0x7d40f9867304ce 0x181400181f703e2) (w 0x141c360400385b6 0x1e2a001c6550006 0xe7c2db41f18a52 0x7d608a820c83e7)) (q (w 0x8341cf819b050d 0xe7c0cd84c283ef 0x68415c4267841a 0x2b5423581f704ce) (w 0x3c009820d073e 0xfac10785b08343 0x197c11684c30226 0xf428b818d02de))) (q (q (w 0x4941cf80130342 0x1baa089c20d096a 0xde453080a30aa6 0x172c14e84c9069a) (w 0xff407f814b050e 0x39c52f813d02e6 0x23cc1f584490412 0x7d425a8125073e)) (q (w 0xe4a07fc113041a 0x10f414384a30302 0xe7c1ed85f50336 0x109c2e54125824a) (w 0x49407f819b0406 0x44c25a820d073e 0x2b54413826481ff 0x7d408980ff0cba)))) (q (q (q (w 0x109414c40ff873e 0x4440c8827d086e 0x2b5410b8a210722 0x3c33282b9073e) (w 0x8fc11482650a7a 0x2b5432e8217044a 0x44e07f81fb073e 0xa40738261046d)) (q (w 0x10cc07c8b6b07d6 0xe4a014c1fb073e 0x7ec56a812588d6 0xe7c08984bf01fe) (w 0x12f401d853c8227 0x85a0a5c393097e 0xe7c0a582250b6e 0x3fc0fd842308d6))) (q (q (w 0x5be1768b688297 0x124185820f0726 0x3fc0fd814b08ee 0x94c10b4181873e) (w 0xa1a0c8c1fb044a 0xc2c0c084c911ce 0x11dc28b803d0322 0x3fc0fd839f0296)) (q (w 0x128c11b403d8226 0x5bc21f829912da 0xe4c01e80ff073e 0x124185820f0297) (w 0x3fc0fd839f0322 0x5be1cf85b70a2e 0x7ec10b827b0295 0x52e0f9816f01fe)))))) (q (q (q (q (q (w 0x9f4332800f0279 0x16c4220853d0242 0x83c510823f0452 0xff401e80ff073e) (w 0x7cc089816f029e 0x85c55c866a807b 0x7ec01e814b073e 0x1a7a01ec1f301fe)) (q (w 0xec10240ff891a 0x5dc24880050227 0x1a7c19982810d22 0x2c2a09ec8af01fe) (w 0x5dc24880050e6e 0x1aa4221869f0502 0x3fc1f68281027a 0x1dbc06a413d826a))) (q (q (w 0x53e15282168297 0x5be1a489890165 0xacc17d8223063d 0x64612e84608303) (w 0x5f20cdc55b0e15 0x22ec11541a18112 0x2a6a0f9c2af0bb6 0x7de404821708d6)) (q (w 0x3a20fac23503e9 0xa9c17b41fb8dca 0x7de404846b03ee 0xffc20f803d1665) (w 0x7dc442825b1036 0x7d440481fb073e 0x7ee1cf81f715aa 0x193421780570465)))) (q (q (q (w 0x7dc56a81fb1012 0x1d2a02bc39f03ea 0x61c4ed41f7889a 0xdd420c86ca830f) (w 0x61e0c3858283f7 0x1411986e501d5 0xa0a102c491091a 0x8bc4794235848a)) (q (w 0x96e61a83f6846f 0x186404f8bf90d45 0x99605785f30d0e 0x6060c0825d078d) (w 0x74c22f8c350101 0xd3423184570e96 0xd1c2278c55073e 0xad40b9806d0836))) (q (q (w 0x99e351868704ca 0x1bdc15884790761 0x9940078267091e 0x3234639806c84cf) (w 0x96c040427d84ca 0x91425c85a50b5e 0xe6c2d4834b069a 0x106c1cf873f08c6)) (q (w 0x115c3a581d304fa 0x315415a8173089e 0x1a1c351826500da 0x24a419e807284b7) (w 0xac440384790632 0x96c2478c6f0dee 0x3c00b826715d2 0x93c2f9425b84fa))))) (q (q (q (q (w 0x6bc03d81e684cb 0x1d2c3a486f703a6 0xe5c1bc84690baa 0x127434386a3002e) (w 0x17441cc825b0c32 0x1c244da868683cf 0x1d2c351861904b6 0xde40f084c684cf)) (q (w 0x25c0db81a504ce 0xb5c04c41b783ce 0x6dc0d9807f00d6 0x6ec0f380970eb6) (w 0x52a04bc1e7012e 0x186412d81a5093a 0x6bc0a540998d46 0x12742e887490367))) (q (q (w 0x7da0dbc25b0c32 0x6dc41181cb03a6 0x96c00b8687093a 0x25c35180d90c32) (w 0x74c34340978132 0x2fbc30c40998d46 0x1a8c343825b0e12 0x7860a58618836f)) (q (w 0x206c0d780730e91 0x1a8c004804503c2 0x174412d8619093a 0xde404b8c73001e) (w 0x123c37b81b70e96 0x6dc3a5875b012e 0x1a8c16188228013 0x186412d8009145e)))) (q (q (q (w 0x25e5f7874a8013 0x1cfa0dbc089063d 0x96c3848057176e 0xefc32141e18c32) (w 0x25c0f3c6dd0b7e 0x1c240dd81a30d0e 0x1a8c0b9861904b6 0x2643a5409780fe)) (q (w 0x2040f08c548133 0x1fc0048719196a 0x71203fc0970d0e 0x159c16284db02da) (w 0xd4c0788561125e 0x1a1c186874b0132 0x96c384804b092a 0xacc004871902e6))) (q (q (w 0x3d2025c54705fa 0xcc4239874b0132 0xacc044804b0e92 0x1a8c0b9825b0e12) (w 0x12e03f80090e32 0x2e5404bc1e70345 0x5642df805f0133 0xd343a58c55061a)) (q (w 0x13a42af838f01e2 0x12c37b8303120a 0x1c240b9807f0ba2 0x2438c861904b6) (w 0x12e001852c8013 0x5fa02fc0030999 0xc2c8407f8006 0x5fe001883c81eb))))))) (q (q (q (q (q (q (w 0x2f4a0f0c0030755 0xc08f41e78006 0x7de001849a823f 0x17e200ec0030039) (w 0xec03940038006 0x9f632883e684cf 0x12053c2d5014d 0x19bc49440418082)) (q (w 0xcc26742a5811a 0x200411887fe8067 0x4d429c423198a6 0x1a8430186710bbe) (w 0x89420280250462 0xd2432e83cb00d2 0xaac142875d08c2 0xae612f80810696))) (q (q (w 0x142f3824f1691 0xb0e00285050a8a 0x12443d485fd0e79 0x2b0c46e80051692) (w 0x10c2162c007050a 0xb0c1b782c5008e 0xa1414482b91586 0xd241a68461000e)) (q (w 0x1a643d2800784be 0x1a9c0ca869e8573 0x4c2ac848b0922 0x97c23080050692) (w 0x2aec04e42b98572 0x12a43d4409d8102 0x114421980f91412 0x2adc1bd84030b62)))) (q (q (q (w 0xdbc2678035013a 0xae400384610026 0x83c12f83490696 0xd455d82c2806b) (w 0x1e3a01ac25f08c2 0x21c461a8c7109ba 0x20412f8349069a 0x85c012827b130a)) (q (w 0x4c01a83e1080a 0xd2c15582b9000e 0x1e4a003c25f0692 0xd942ac82c3044a) (w 0x4c1a48461000e 0x1a12003c03304be 0x19c4343868d09ba 0x185c41186a08067))) (q (q (w 0x2761178aae806b 0x27413dc48f0009 0x1e5415d409d800e 0x1c12f800f05c2) (w 0x97c44984048573 0x18544248822858b 0x1a7c39e81d3058a 0xae4002848d0d06)) (q (w 0x183a04ec09d000e 0x208a15cc6991046 0x93c2fb42c5813e 0x1a8c132868685ab) (w 0x504281828485af 0x97c00780130576 0x1e3ca809d000e 0x3b40038bdf1909))))) (q (q (q (q (w 0xd1a04ec989000e 0x1154250425f855e 0x26140644285874e 0x41c40a40c9883e) (w 0xb6e000868c8577 0x10e19f81330085 0xbe0e1802f0389 0x4ce0ea81450975)) (q (w 0x13420a2c8cd0d41 0x2e140c6405f80be 0x3b452f813e8387 0x170a074c0e903fa) (w 0x1b3a09fc10700ea 0x124424487c9057a 0x75629b81ff0412 0x91a081c103113d))) (q (q (w 0x3a2104c7f106de 0x2b433840e9802e 0xc3c06342bd8d2e 0xbbe05e85c685d7) (w 0x82c17082e50715 0x18615980608607 0xd12159c3a708dd 0x113a185c2b1015e)) (q (w 0x3dc454430f88b2 0xc7e0dd833481ef 0x11c2191c223042d 0x8442aa43258846) (w 0x86a087c2d1021e 0xcc602e871b07b6 0x17aa038c07101e1 0xe7c0c3433586de)))) (q (q (q (w 0xdce1488c8c86cf 0x1ca21bac10d0101 0xb4c000438b8556 0xeae3ba86fe8003) (w 0xb8a12dc25b0b0d 0x5721d8c7071832 0xb8a06fc0e101be 0x1a2c38685f706aa)) (q (w 0x386002848b09e2 0x1eaa0aec72b0ea1 0x1c3434585f70eca 0x17c21aac48708ba) (w 0x54416e87b10eca 0x5462ae84ef0a12 0x24f412281fb0319 0x21340138339053a))) (q (q (w 0x28c0a8839f06ce 0x157427588170102 0x1a5c3b285e8804f 0xa042ae80270cf6) (w 0xe1c3a8402786aa 0x11fc07d816482a3 0x10743098b7d16c2 0x256a0fdc59701f7)) (q (w 0x2b43a1887d0676 0x54216ec0810d16 0x226c29082dd03f6 0x13ac27487db102e) (w 0x1c3438e868b0f56 0xeaa19cc48708ba 0x225c5c2433b8526 0x47c2a5435587c6)))))) (q (q (q (q (q (w 0xf64502821d0506 0x9240ef83e315f2 0x18943ff86850076 0x9c15e80ad0cfe) (w 0xce414083670102 0x2be410e8532877f 0x9240ef83e3114e 0xd9c3ff86850076)) (q (w 0x2edc59643cb8502 0xa041b383bf0796 0xefe0408339004e 0x1a3402b80870099) (w 0x19f4338868b0ffe 0x5760ae86a6809b 0x3c2193c72b064d 0xc9c2dd86a90612))) (q (q (w 0x122c0028057010e 0xbba0aec55f02ba 0x15c4da8087035e 0x1a64278871d0e3e) (w 0x1a12026c04d02ba 0x32ea0aec67d1256 0x1c5c35087431832 0x1340ab815d176e)) (q (w 0x35427584e9102e 0xce404083bf0676 0x57656384c8809b 0x14ac0e58bd50b89) (w 0x85c2bf81c900de 0x574203842907e6 0x24f4502839b0452 0x18dc040813507b2)))) (q (q (q (w 0xd9c0ef83e30e0e 0x1be140803b0d6a 0x1714274852117a9 0x57603a808701ae) (w 0x15c184cc270e0d 0x1c3c0e9808102ba 0x1c3433d86eb00de 0x9c19c804d0d2e)) (q (w 0x136243868a804f 0x226c29081fb05b9 0x13ac27487db102e 0x134243845d0f56) (w 0x1174098875080df 0x13403780ad090e 0x75c4d9822a80df 0xa0c00e822082bb))) (q (q (w 0x20ec2a5852100f2 0x16e42ab811f03de 0x20461c85dd007e 0x92401d815d0d1a) (w 0x1a2c34287ff0916 0x19d433f86250ce2 0x1bc01e8281076e 0x74c01a401d804e)) (q (w 0x1401d815d02ae 0x1a843a186c30916 0x740568081176e 0x9c037803d0502) (w 0x1be0e98646803b 0x1bac01d815d0e1e 0x1a5c33d86b50502 0x1c34243803d0e0e))))) (q (q (q (q (w 0x208a00ec01d004e 0x2b407d80278396 0x3ee02684870d4e 0x32ca0ebc01d0d91) (w 0x3ec0268081090e 0x1c740a8868a809b 0x136026848708ba 0x13ec33481f10781)) (q (w 0x1360eb801d009a 0x1341d28c650cd1 0x8641c9404d83ae 0x1a845f7874481f7) (w 0xa9c4a2847282a3 0xf8c0ef8b8483af 0x1b84271867683e3 0x74026836703f7))) (q (q (w 0xf8c0ef8af88443 0x1dfc14e8cc283bf 0x28c59385dd125e 0x57433e853303be) (w 0x23417e80c3045e 0x1ffc110804d0cea 0x8ae4d9823a83bf 0x8aa124c0e714d9)) (q (w 0x234061c0c30d02 0x23427d80c28457 0xa0e1a788ec8187 0xa0c11283b301c1) (w 0x26cc47640e184d2 0x314c0e88230854f 0x88400e81df0186 0x4d401a4231809a)))) (q (q (q (w 0x85c0e481cb0f7a 0xa9c11282311366 0x30c04080ad01c2 0x884101801d03be) (w 0x122c35340e1809a 0x1442b80e10393 0x884026801d0186 0x1a4c5f786e881c3)) (q (w 0x77e070801d0cee 0x98409586950385 0x12d2095c39f001e 0x130c10b822507ae) (w 0x23409586ed02e6 0x261c525863d08d6 0x592095c39f127a 0xa140d181290382))) (q (q (w 0x1e4c413892d18d6 0x19f4632831718fe 0x20408f856701e2 0x19fc046822f05fa) (w 0x4ac34686710c4a 0x1ffc02680e103be 0x91416789968387 0x8ec3c5820f042a)) (q (w 0xa140d14203845e 0x5940228c6b0382 0x31fc3c98be70252 0x4ac40d8c65062e) (w 0x88609b822f011a 0x70c0408bb702a1 0x13407081df0256 0x386243870c809b))))))))) (q (q (q (q (q (q (q (q (w 0x30c3754151809a 0x7402686d702a2 0x1a5c43880808187 0x4ac3838081026a) (w 0x30c38781d301c2 0x1a5c33d801d0dae 0x136599801d809a 0x7436484871639)) (q (w 0x121c2c08c6e8187 0x119c1d240e1803a 0x23411786a505ca 0x7407084870cd2) (w 0x138c39f40c38186 0x1a1c384804d007a 0x7ec14a80c3003a 0x2cfc061804d007a))) (q (q (w 0xe7c101404d803a 0x3154046822f11e6 0x101c1c840e18d0e 0x7340af8091025a) (w 0x14840f681ef039e 0x13bc27484d70a12 0x192c04087ab076e 0x30c02680e1153a)) (q (w 0x8dc046412b803a 0x4ac245800502a3 0x134061801d073e 0x1342c080e08257) (w 0x120afc01d0186 0x4ac0af848b0406 0x30c00e80e1153a 0x1d428740e1809a)))) (q (q (q (w 0x155c3f5883b020e 0x1ffc04683170102 0x57e27187428257 0x23418b81b30179) (w 0x2b40af848b000a 0x74070803d0256 0x2a3205ec04d0186 0x4d408f878b0afe)) (q (w 0xe6c1cf87070102 0x1bac046822f11e6 0x2f431a87010cf6 0x2f602680c3003a) (w 0x194c0a8839f0b41 0x4ae245800481c3 0x19c434b80c301c2 0x13400e80bd0d4e))) (q (q (w 0x121c52386c8803b 0x13540fb8002809b 0x1ffa001c28d034e 0x19d4026801d04aa) (w 0x288205ec67d17b6 0x282c23682170576 0x74c05a86cf073e 0x95407e87510102)) (q (w 0x82407e40b58d9e 0x2f424580b48187 0x30c31e8255000a 0x155205ac04d003a) (w 0x24c4235812b094e 0x2f600e839f0412 0xe7c157861b0531 0x27ac05ec0bd0256))))) (q (q (q (q (w 0x2d605a804d003a 0x1d404385731075 0x2d438e84f100ae 0x95436a40b5809a) (w 0x193a070c6ad003a 0x67c4fe87211102 0xe7c02b81f50466 0x2d40708b3281fb)) (q (w 0x2af433440b5809a 0x2d437880b5003a 0x38622e80b5803a 0x7407082550255) (w 0x124c05a86a70d22 0xa220a8c0b50d32 0x54412e80e1008e 0x31ea05ac01d016a))) (q (q (w 0x95c13182e5100e 0xbe4050807681c3 0xd8c11485f7004a 0x1a2c00e855906ca) (w 0x1dc5a582d480ef 0x40c4038a510b2a 0x1de00e80b50d16 0xd243a8809f0261)) (q (w 0x38403b865104fa 0x7405a81030d16 0xaea03bc669090e 0x15641b28a21004a) (w 0x30c1cf81030726 0x1dc07e80d10102 0x30e00e80b50206 0xe7c1b189310249)))) (q (q (q (w 0x20c14c40d18206 0x20e1cf835f1396 0x2dac01480f91541 0x95c08a820d1442) (w 0x106c07e8a5f16e2 0x3440418a1d073e 0x40c07e841b0186 0x1dc1cf801d016a)) (q (w 0x1de55d85588053 0x72041c02908b9 0x20c01486a7017a 0x20e43387428053) (w 0x2d6040887d10e1 0x82409c814f1531 0x30e127868a817b 0x261c2ca81a10cd1))) (q (q (w 0xa400e8007074a 0x29b40d080e681a3 0x342070c987000e 0x13602680d1890e) (w 0x86c3778c7d07a5 0x25207cc2af142e 0x2840e889d90fba 0xf8c2fb40958d16)) (q (w 0x10ac39c80950436 0x24f4367822d154a 0x3846358928824b 0x17da09cc007055e) (w 0x1aec2ca414f812a 0x53c1b785a903e2 0x5463678139000e 0x41c1fb857710cd)))))) (q (q (q (q (q (w 0xf5c55d83c9048a 0x11145eb415f844a 0x53c0af833d0343 0x1a2c0a8875103a6) (w 0xe6c36781390e86 0xa400e808110fa 0x106c4c3859482a3 0x92c1fb415f800e)) (q (w 0x2f3c2bf80ab02fe 0xf34448840b023e 0x16a42ca801b1172 0x21f4614875106de) (w 0x1d2406185f70102 0x1c0af839b02a2 0x7419987cf0502 0x1a2c325872f009a))) (q (q (w 0x1f1200dc0290e86 0x91c01480f9004a 0x21aa0a8c01d009a 0x1b8457384d30426) (w 0x546543802902a2 0x9142af89430de5 0xc0406a88a709d2 0x874217809f0036)) (q (w 0xabc0a8807505f6 0x1ef20bfc04d003a 0x134c04081b3826a 0x10bc04f817f0dc2) (w 0x2a1c014815100ea 0x3e20a8c04d003a 0x3b4237417f8412 0x70e37785a904b2)))) (q (q (q (w 0x155403a82fd0ae1 0xcf41b4836d1182 0x5fc31e81c3069a 0x1ba20efc2af0942) (w 0x97c657834d1976 0xa40a881df176a 0xabc2508a870036 0x214a0a8c04d003a)) (q (w 0x17ac050808102ea 0x230409f83c882eb 0xcf409a83d70452 0x1c7c0ba81c30102) (w 0x1c5c35c86d902fe 0xa415784a102a2 0x4ac543804d003a 0xa44132413f8036))) (q (q (w 0x2b9c26981b282a3 0x8ca0a8c1510dc2 0x16a412c80eb01da 0x5440bac2af06de) (w 0x4ac10482af0942 0x5fe014801d0102 0x1d404382010ecd 0x70c1a6833d1182)) (q (w 0x1415784a102a2 0x5fc31e80810916 0x6c026801d0052 0x10ba09fc13f150e) (w 0x2f3c2788075013e 0x1c5c040813504da 0xa400e8a87027e 0x82431e413f809a))))) (q (q (q (q (w 0x6ce09c812a82ff 0x74026813f02fe 0x14e42ef401b8036 0x5fc07c81df004a) (w 0x4d434c801d009a 0x1a4c01486a10ce2 0x1a9c095801b0ca6 0x6c34c84930036)) (q (w 0x74026817f0366 0x2d200dc01b0d4e 0x156405e875103a6 0x1b3c33483a513ea) (w 0x1202026c4870d16 0x2443a88141080e 0x73c0e981cd013e 0x47c4388bcf0b1e))) (q (q (w 0x21f42fb8243010a 0x1343a480c30102 0x1cbc32586cf0d16 0x6c1db84870cd2) (w 0x13622e8029003a 0xfc088823d065d 0x25409285f703e2 0x5741c980050916)) (q (w 0x5fc01483630dde 0x2d600e804d0036 0x1f5c63583bd05f5 0xabc379825908de) (w 0x122c01f814e817b 0xe4c05e8005065e 0x2d451f82a10ab2 0x1340bf801b0052)))) (q (q (q (w 0x7040d140b5803a 0x240c0f1808903b2 0x225c2648317082e 0x964547839302ea) (w 0xabc12f89130942 0x311a044c36302fe 0x25413685f70a26 0x224002848b10fa)) (q (w 0x13400d80290102 0x19442aa4095803a 0x68a05ec35f06c2 0x5cc03081d90f72) (w 0x70c237841718d6 0x2f4377825f04b2 0x2f60bf82af0942 0x25405e85430da9))) (q (q (w 0x13400d8029016a 0x22405e4095803a 0x13404a86a70256 0x13600d8029003a) (w 0x132041c0830d15 0xa3c06d408981a2 0x1c04ac16f04a2 0x3b205ac7e906c6)) (q (w 0x2d42d481f10d76 0x57a05ac363000e 0xd8c1c980b50366 0x134044801b02fe) (w 0xe6c0d040b5803a 0x57c43e81d3017b 0x122c2cf87ff0e86 0x1564068c139000a))))))) (q (q (q (q (q (q (w 0xa405a817f147e 0x13400d801d0112 0x5fc09c80050392 0x2d600e8089009a) (w 0xfc19782251511 0xe4c3f483c3012a 0x1c00d802906c6 0x224026817f0272)) (q (w 0x314a04ac0b5003a 0xd94002848b0186 0x1340bf81390036 0x34200dc01d0112) (w 0x134044801b02fe 0x72404a801d0052 0x1340bf8139000a 0xe1200dc01d0112))) (q (q (w 0x134c3de401d862e 0xf3c0a381708053 0x16d42e681a9035a 0x1360d785d10b92) (w 0x3da044c01b0d39 0x31a204ac6210baa 0x2b464740b58036 0x1ea2061c01b016a)) (q (w 0x1d442fb836f04be 0x2122068c0a1013e 0x1224157873d195e 0x17aa07cc09f0f4e) (w 0xcd2092c27f195e 0x3e4068412b86c6 0x22400d80c3016a 0x34604580388187)))) (q (q (q (w 0x114466240f9885e 0x4fe20e888b0992 0x4fc0a0ca2b07d1 0xee45ba413f883a) (w 0x4fc2b6887d0106 0x13ac277889b0a12 0x1cec373803b0f56 0x1bb2041c0810e1a)) (q (w 0x151c55480630f2a 0x1312031c0c905e6 0xe9c2538a7d0446 0x1c7407b8218828f) (w 0x32409f806305e6 0x1ea43678083028e 0xde447f816880c7 0x208c5d884e7025a))) (q (q (w 0x1c7436780838102 0x18c3868b1f166e 0x1ea438680811966 0x30c044801b0ea2) (w 0xec09f4063816a 0x1224650856c827f 0x61c09f832c829f 0x85a09fc081029e)) (q (w 0x2aa40eb86ed16fe 0x51c06482f30a8e 0x6c09f88570f52 0x1d6c38a413f8112) (w 0x7bc273804d0522 0x33ac1a0848903da 0x13bc27484d70a42 0x2db2026c0d507da))))) (q (q (q (q (w 0x2d4031813f0036 0x1afc04187a6828f 0x15b2041c4890e2a 0x234c0408083176e) (w 0x4fc00d84890e0a 0x51c06180b500c6 0x18e00d80631952 0x8ca041c41d0281)) (q (w 0x20c1d3856d06fe 0xabc06a84eb0fb6 0x8ca041c0810f52 0x1c15787ad01d6) (w 0xd8c0f9413f8836 0x50402687568283 0x21f45e7404d8f52 0xb9c17d41418102))) (q (q (w 0x5d4379808b048a 0x1f6c31585ef06de 0x5ac15780d509d6 0x50424483a70466) (w 0x20c0bf8ceb009a 0x31ac0c0404d8f52 0x1eb409f83a701da 0x1ea4157804d000e)) (q (w 0x12243a8404d82fe 0x6c05a804d0e7a 0x13603180c30112 0xcf410e86670de5) (w 0x18e5a388c105f6 0xabc01c80f901a2 0x1a2c5f7870c8107 0x2b466040c3809a)))) (q (q (q (w 0x4c463440d198d2 0x6c02680c301a2 0xda413182b28187 0x1cb2068c5f70b2a) (w 0x12244248715012a 0x97c04580d101f2 0xabc036842f08c2 0x2843d4809f02fe)) (q (w 0x30c04484b30036 0x34a036c04d016a 0x18c50f40d1935e 0xa040688075085e) (w 0x284a031c2af02fe 0x1841a682fd08c6 0x16540c88787070a 0x4fc3d683a718d6))) (q (q (w 0x5fc03186e7000e 0x12e2030c2af03a6 0xe9c23181f3069a 0x7140b58233089e) (w 0x18e15787db0ff2 0x5fc030871d0c46 0x20c675406183a6 0xabc0bf80390f5a)) (q (w 0x1d400e82ee8073 0x13ac3db80d3035e 0xe438a80630a46 0x1840e9817f0912) (w 0x6c05a806d0f52 0x76061804d0112 0x157c19b87e301e1 0xd4c27584e9102e)))))) (q (q (q (q (q (w 0x2fac0ed83888073 0x3c326842d082e 0xd4c4ab404d855e 0x18e023893a80c3) (w 0x2841a383650bbd 0x740bb406d813e 0x2154577401b8036 0x24642c5841f05a2)) (q (w 0x1400ec38300fa 0x592041c01b091e 0x2a8c03e8919108a 0x20e00d8083074a) (w 0x2134012880509f1 0x48c21086488113 0x1c840f4846b0092 0xe0c1ea802b073e))) (q (q (w 0x213401284c08057 0x6240f780cf0a46 0xfec0a984ab034a 0x16404480808093) (w 0x1a406e8049030a 0x8542c5840716ee 0xf54093802b10ba 0x12aa024c1f905fa)) (q (w 0x68a02cc3fb037a 0xbc41d4808988a6 0x6fc09481210b56 0x12418e80590182) (w 0x28fc48c81f9165e 0x49c01583d500fa 0x47a015c0830036 0x1c7a024c50d01be)))) (q (q (q (w 0x19f402cc3ab0262 0xae0158b328107 0x1ac205ac48d0d05 0x123439e40c38526) (w 0x222c1d3819a819f 0x2d24171834d00ba 0x115c05b8113000a 0x30c580872b1632)) (q (w 0x34659a801b0056 0xac358829118e5 0x1cac37440dd81a2 0xc94168805c81bf) (w 0xa44363874b01f3 0x3e406f41238e56 0x37e01d81230d5a 0x1b7a091c2d319f1))) (q (q (w 0x37c00283730922 0x344015801b180e 0x2edc39a40df81ba 0x1f340b083d10776) (w 0x2043d584ef0a12 0x2fec2ce4141980e 0x149a0a3c6e90b12 0x101c0e581b9095a)) (q (w 0x51c18986570af6 0x197c01d81410dc6 0x1720a0cc07074e 0x48c37441478336) (w 0xb4c171834d028e 0xe9c6038141000a 0x34400d802b01be 0x3460688b2501ba))))) (q (q (q (q (w 0x20a06ec48d0e29 0x1244002803b01f2 0x1c5435c801b091a 0x1c5a015c0d10056) (w 0x19f437f802b09c6 0x1074238402b81a2 0xa7c18c82be8107 0x37e12b82d081a3)) (q (w 0x3441a383490316 0x50608a8bc68247 0x86c1e982ed14c9 0xd0a0a7c9f7043a) (w 0x299417681538fae 0xf140a780d107aa 0xf120aec3d5074a 0x5720a7c3a5029e))) (q (q (w 0xac13d8383003a 0x2e64168401d8036 0x2ed20aec3830016 0xe0c1ea81230282) (w 0x20409a8a8a82bf 0xe943708aa3020e 0x74c41b8c4f02be 0x7413d815d0dd2)) (q (w 0x76580801b0056 0x2d4a0aec26314b9 0x57e16884a30846 0x664076815d1709) (w 0x86c0af8a51100e 0x2cca0aec3db07ba 0x5c1ba401d803a 0x37c4c4415f8026)))) (q (q (q (w 0x67c41c40df900e 0x15c07e839f050e 0xc841984057855e 0x2a3c2c540fd8412) (w 0xabc50b82a302d3 0x89c0a8808082d7 0x96a0a8c01b00ae 0x5ac0a882590522)) (q (w 0x6c02b82af0942 0x128402b80fd02be 0x154202bc01b055e 0x83451082170556) (w 0xcc427a8b71022a 0x63412b826308d6 0xe7c4b8841b0cbe 0x2b2c0dd85aa81fb))) (q (q (w 0xadc10b81f908a2 0x49c03481530dde 0x49c51f80fd07aa 0x15c00d8b3301fa) (w 0x15e0158b01003a 0xe0c10485b106e9 0x4c00b81fd0416 0x12845da4069801a)) (q (w 0xea208ac2af04be 0x45451f81d3017a 0x20dc09a834d189e 0x1b8409386e90102) (w 0x134c40240bd81fa 0x149a08ac34d06de 0x72c2038a67079a 0x56432b84711736)))))))) (q (q (q (q (q (q (w 0xcc423e82fd022a 0xbc1f8411588ae 0x15ac29f817b073a 0xd640f3804b01ea) (w 0x1fe462b84b706b6 0x148429185150b5e 0x1ba40e98bfb03da 0x1b6c05e86e3022a)) (q (w 0x1a407e80570dc2 0x12541db8b01003a 0x7601583330036 0xbe2f7884917f1) (w 0x352025c3190621 0x740614057921a 0x22c26f819280d3 0xabc217864f1196))) (q (q (w 0x115c190838c817b 0x87428e40c3855e 0x1d404584df07de 0xd2c21788cb048a) (w 0x8d43794115855e 0x2920a8c36d043a 0x54e1a6833d0b4e 0x8cc317804d074d)) (q (w 0x6dc21780bd0116 0x74c16286ad0186 0x19dc35680c30dd2 0x5ae28084a882bf) (w 0x5c615784570642 0x13ac21687f918ad 0x22c1a680d70c5e 0x2b9c217825f00ea)))) (q (q (q (w 0x1ba40e98823013e 0x6dc0af81710cee 0x120afc6ad0036 0x1a40af81758922) (w 0x7414986df0056 0x37c5a580f2803b 0x504164836f06aa 0xf5435c8149083a)) (q (w 0xf5436c86b9029e 0x27c15c40698036 0x48e35c812301e7 0x2040918c270e2d) (w 0xac034871f03a6 0x1a600e867d0036 0x4ac1588b4b0c75 0x27c05081250bd6))) (q (q (w 0x161413587548247 0x12c426a809105a2 0x4bc0d281a70356 0x5040918bcf0296) (w 0xedc31c86b9092a 0x1c44024858f0966 0xb02048c3ed0102 0x57421c8931080e)) (q (w 0x1ae404883cd07b6 0x20438880490b1e 0x2a403c805e8093 0x69c0d581cf0156) (w 0x90c4388bcf04da 0x171c0248717026a 0x1c4431c80810286 0x9cc38b40498e32))))) (q (q (q (q (w 0x1ec403a809f0bd6 0x20406b80d513b2 0x7b429084e90ef6 0x1a4024871f03a6) (w 0x1ae433e802b0036 0x7406e827b003a 0x49c037871e8093 0x220c35c80fd0e2e)) (q (w 0x5d202fc6d90cfa 0x452034c6b90186 0x1b6435c81b701e6 0x1c54034871f03a6) (w 0x6c015804900be 0x1c540ba801d0cfa 0x6c015804900be 0x7436c8883003a))) (q (q (w 0xd5c2238370803b 0x1494087402b9382 0x3b41244049855e 0x17e003817d1012) (w 0x1a600f89fd050d 0x19b2037c4670ac9 0xd941a240798706 0x2b405086b50bc6)) (q (w 0x2460fe81ff013e 0x28607a80ef03c1 0x2a6204835d0cc5 0xc5407b80310725) (w 0x1c276816e8157 0x554591803081df 0x10c2018c47b072e 0x32c163839307be)))) (q (q (q (w 0x3400980e881e7 0x3be077839281d3 0x85a015c4130055 0x43e2d182d11556) (w 0xc542d1853112d9 0x4965f787088247 0x2de41408933093d 0x14842d281ea8257)) (q (w 0x4be28d85150ac6 0x29a0a1c1e100fd 0x38c04141498096 0x1de03b809c8107) (w 0x1ca20a7c353106d 0x19ac10b415d855a 0x58a0aec00f02ba 0xc8c17a415f8422))) (q (q (w 0xf1a0afc2d102be 0x57e0af820f04a2 0xc2061c0c30225 0x190456b40318c0e) (w 0x39c55141138716 0x168c07d416381da 0x3ee24a8303062a 0x5be06b87ab0a81)) (q (w 0x12c16880e5042d 0x181c1c386b481cb 0xc3a0bbc6910da6 0x6c606417b855a) (w 0x209c2f6850e82fb 0x2004117808d125a 0x32ea0bfc61d090e 0x4e4115861f1436)))))) (q (q (q (q (q (w 0x181c30e84871002 0x5f4300860302fe 0x8ac11041818036 0x183c24388010272) (w 0x18740be817f0302 0x1a2209cc01b0c0e 0x4e44998b79021e 0x1cf2087c3a3156e)) (q (w 0x2adc2468705070e 0x123430a417f8746 0x6040bf80dc8303 0x37605a80ff021e) (w 0xb441c086f50bc9 0x2e54120417f81f2 0x87c04e85d3131a 0x4e40108ab704ba))) (q (q (w 0x1eec0f1418596f2 0x5fc47f80bb06fa 0x115c5bc80f905d6 0x2b241fc40f98272) (w 0xd3402e8471028e 0x30fc248871505c6 0x61407c80050a8a 0x37409c80210906)) (q (w 0x1ef402340f98f46 0x2a3c2018289025a 0x27c05780250712 0x5cc15a817b1142) (w 0x1c12e809d16e2 0x11e5bc81390042 0x18403a80390f55 0xaf434b80410046)))) (q (q (q (w 0x8e30186990d52 0x11c011829b00b1 0xe606e80f90f46 0x1c643a5872b0e11) (w 0x37402380230072 0x8e4e980f90f46 0x159440d876b11fd 0x4e4010827b16f2)) (q (w 0x1e2c13d40398046 0x1ae2023c02304ba 0x14117806f02ee 0xe40118139091e) (w 0x199201cc7a3008e 0x94c130856501d6 0x15a432f815d031a 0xe7c3788b7912e2))) (q (q (w 0x4e401080230072 0x4e409186888047 0x8c1d18ab7021e 0x30fc05185528073) (w 0x22a4186829d0a8a 0xd341bc818f032e 0xa2c02e84fd006e 0x8c22b8185075a)) (q (w 0xde01c8b790272 0x112c02d82a902e9 0x18c04e80ed06c2 0x8455b800704ba) (w 0x11e01c80230272 0x189c02cc1b50545 0xc542a380f70726 0x4e401180210cc2))))) (q (q (q (q (w 0x11c01b803916f2 0xe4c02c8b7080b7 0x10418a854701ee 0x2de401b804700b6) (w 0x4e401180210072 0xe637c827a806f 0x40c03b40478272 0x16609c802104ba)) (q (w 0xf40118047006d 0x8e011803700b2 0x12340af82b10a6d 0x8c00380210d12) (w 0x123404d40378272 0x20407f80371876 0x82408640378046 0x1c01b80170cea))) (q (q (w 0x8c09c80210102 0x30ec2468ca0806f 0x2d40408023008f 0x81201bc181006e) (w 0x189c29b810d0412 0x8404080070836 0xdc01183a70272 0x33a43ec83e480b3)) (q (w 0x1a5c3388051009e 0x1543ed83e4809f 0x13c0698ced09d6 0x13e34b82bd0ce2) (w 0x1643d1829b1881 0x932028c0810046 0x14840b382970faa 0x21dc0e9802d015a)))) (q (q (q (w 0x1d1400c8c190e0e 0x3114040402d8e2e 0x1e8c0288c9a80ab 0x274c011808100b2) (w 0x3543cf886680a3 0x38453682bd020e 0x19c404083a508b6 0x16a202dc6a10d22)) (q (w 0x2a44f785df069a 0x118c2c985af0b4a 0xe6c186844f0d52 0x18a40b9841b056a) (w 0x1a5a030c021000e 0x16c0308063976e 0x19c435186a10d32 0x14404080230272))) (q (q (w 0xa94007804480b7 0x136406b807500be 0x206c08381610a16 0xe94247800514da) (w 0x14404081390042 0x5641bb400f8046 0x17202fc475069a 0xc3202ec95d162a)) (q (w 0x10f2030c173056a 0x184037c0ed01d6 0x115c05b8021000e 0x17402f82e280c3) (w 0x1c1c00c811d000a 0x11f401180210e2e 0x3c030805108ae 0x198272)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,563003285842878495),(1,479138343840596640478417246265181223534617),(2,1753174),(3,14698537099),(4,1080944732324888602),(5,1139547611097399374),(7,1080987069763706911),(8,9335174030109896728654),(10,1080987620459036702),(12,626470203692652967265646895135),(13,2031647),(14,123159127269407),(15,14161666199),(16,16711803015),(17,16108052687),(18,16912711741),(19,103908211154970),(20,62265435445620908900040730),(21,563013181447299101),(22,2810212436533102323025537382174983325502365727),(23,8486204891527719116831),(24,1135044010395828254),(25,9298240005709217890362),(26,128649974480922),(27,131956832067699),(28,1121523315909451891),(29,995415378846400626),(30,1058472921126355058),(31,123708078530713),(32,1135033564566044731),(33,72544183234957690098016286),(35,70730646931577657759227935),(36,75264155680203047049904242),(37,9298280541962410467443),(38,41875570509840670012926415618123587698),(39,70730203642238297329360915),(40,131956832207055),(42,9298140866045282836511),(43,270248416054075418),(44,131956832166095),(45,1080987069763289119),(46,76473745551076383328977010),(48,1139547609620930674),(49,8043262336485825044511),(52,68311946634054414225162354),(54,68010157973018285940400155),(55,9002884886571582013554),(56,37782510941183410327478328),(57,1121528263376298190),(60,1121528813870309583),(62,136905372786861),(63,7707625170669437038700102800842828),(64,46),(65,9335174030111171944562),(66,69823768112991732306780275),(68,9039927014399304450162),(70,127008090284239),(72,1013417122501746715),(73,1121528813870030962),(74,8302030246898340216989),(75,76473745650139080242151538),(76,626472924366133000129159020658),(80,297140974715077105773691174988),(81,119857236664347),(82,136905372827849),(83,9187514500331140137160),(85,1121520016703479838),(90,15435980858),(91,16376160370),(92,76170960693801026524143647),(93,1139547608681250930),(94,616560336185717026286522744946),(95,76473745654662473360932978),(96,9187564043223227007144),(97,76473745654659724179161202),(98,136904768757913),(99,1121515068901204082),(100,132506923425997),(101,75264524637605818181296335),(102,9187514494833447780466),(103,138553901154419),(104,623997044324473765767675396211),(111,75264303231637638589464723),(112,8523413695980551921858),(113,9335174030110500823154),(114,623997044324401698826378961011),(115,873790146729820294),(116,1597611),(117,873796743799586950),(118,124804368777350),(119,9187491979584492658844),(120,1585335794821455960),(121,5111783787106199810171134986019010),(122,4427745561524495286324),(123,1013428677844263113),(125,76473745582603780012761203),(126,9187537021628080210034),(127,15435980864),(128,752136875925692458),(129,15101288643),(130,9187518997882849403052),(132,11585037196439035723823),(133,75264524660124915628327026),(134,76170960369549554968125487),(137,343046002966314916617637407994388227309682),(138,5050862274033393766744803448053791),(139,126455112851590),(140,136904701452441),(141,37783175050993310567456799),(143,15975330763532491046943),(146,72543592520305418281902111),(147,1139547611097522290),(148,127006882013353),(149,9335174030111171952847),(151,779977484994183502027458879547),(152,562985691508891674),(153,114859537981668596111482906),(155,1040449725315309682),(156,2031823),(157,9187577558973267247304),(158,69517182640943952485113903),(159,8338914727846504579186),(160,127558852731015),(161,4237311748845011274922681567000504553160933420),(162,128647155802155),(163,76473745587108479353143410),(164,623997044324469264367071379571),(165,35737886253082),(166,9187446939189165703303),(167,616566985867709923647195455547),(168,827010142864281223610592280655),(169,5050916745209433570252561396015163),(170,1121520016971808928),(171,1135035763588562991),(172,1139547609687761010),(173,76473745654659724246352066),(177,75264524642092370478841990),(179,4612208489316584267836),(180,9187564043225844564173),(181,75264635318065312367788238),(182,4427745561524495081490),(183,10552519478449352957983),(184,626472923997162110201196200050),(185,12013690994),(186,1753191),(190,2031846),(192,15435980830),(193,118207634554944),(195,9335137998015014060238),(202,1121523315909451977),(216,75264118746180301880623254),(219,1035946125620830322),(234,69521536590523082264887430),(238,9187564034427402395801),(242,76473745609629226134683762),(252,1121528813870317682),(259,1049465722005741770),(281,1017933926738837618),(284,569518312498392242719450267763),(288,626472923665098192828168077426),(301,1080984316354281584),(307,9187559532479123144818),(308,9335106470618532126927),(310,25841342078998),(312,481918149437284378),(316,75264635363109005894017224),(317,1753203),(321,1053963823470993606),(323,124258908258418),(325,1121520016837673154),(337,9187446934790850756722),(343,120410953375858),(346,120410684416114),(350,119851062648859),(353,15436791964),(355,616566985831266862540508430530),(360,1121515618656944322),(361,4612122917624860860447),(363,131951865233439),(364,70428231022799047699742834),(365,138544572719162),(367,1035947225468428422),(372,1139547610090717298),(376,119310837670039),(383,117657945956491),(385,123709488128120),(386,75264524660127115255603394),(388,70730203633231648703078447),(389,8117553798961654112403),(390,1139547609016713330),(392,9298280541962477576307),(397,68010046828697926813081626),(399,1121523315305537689),(405,562985691509022762),(415,1053962164874338334),(424,9187451442237694853270),(437,9335174030110098137293),(443,9335173996571838972018),(445,8670956122272788218050),(449,136905372786883),(450,986407080079573106),(464,136905574064281),(465,15436898419),(466,15705333875),(467,15705358563),(471,1013428676837523613),(472,623992510003536965385897599007),(474,98968060395688),(481,9335133493865563725938),(512,1035948325248549011),(518,4612122917624927969311),(535,986406526230118514),(542,134155586650226),(549,8486515705333284651073),(551,134154512908402),(553,134705409581170),(555,139104933027954),(556,136905641074802),(570,136903292002418),(574,136905574113449),(578,8043753311868605218931),(587,194072191443003),(590,1080983764852793371),(591,76473745654670719161221198),(622,4612194984015327404092),(624,6368958896100940945220405467365416),(626,8486186877130686038047),(628,3383583),(633,1135030266030170142),(634,9187564045425673175154),(635,8560329705974532849870),(639,9298280537015010918515),(640,8597218685024632193230),(642,15435751488),(648,83017490464799),(650,3383611),(652,8523377665534265466995),(663,8634004010904221769771),(666,80273610948638),(667,1035908187906162790),(669,157244793028667),(670,9003029041347177382002),(674,15436791838),(675,118761685409906),(678,136903694655602),(681,414381199000330266),(684,1013431426891710658),(685,124259378307186),(690,9187518998432672481474),(707,1080944184179867760),(709,136905372827879),(717,1878069771875614780),(718,563009333223759931),(724,990912325082046578),(725,1121530463808970936),(727,3383659),(767,1116976274834137118),(784,1013431425616593053),(788,80273610948672),(790,8043744285425212391538),(792,37782916774041237999403034),(799,1121522766153744414),(801,1139547610493157490),(802,1139547611097038878),(811,1139547609687883890),(814,1058472919582457970),(816,138553901924566),(832,72846451641946876092629106),(836,15436791923),(846,16644882547),(856,126457662562382),(892,1121523315909517519),(893,9187491978484712587378),(894,138553901891708),(901,76473745587107379573063794),(918,8302030246898272804978),(940,2629919),(943,157236001497113),(953,27808651491857247890653210),(958,1035947767907999771),(962,2629935),(985,20268793886),(990,292766965087682586),(998,3481935),(1005,3416379),(1020,3416445),(1026,436899747295928380),(1031,9335137988668561154249),(1036,76473745654665222408388792),(1041,35738154688538),(1043,13893156998),(1044,1035945575462789254),(1051,75264524642054433703206971),(1065,94905289007684416478355482),(1067,1695939),(1068,4612208486566060326968),(1080,35738154819626),(1083,175930249584699),(1096,508966138500472874),(1108,1013428127551529110),(1127,76171181577315914944430106),(1135,136904298913952),(1164,136905372786864),(1170,1121531012893655225),(1182,132506655146153),(1192,4612172457769041354808),(1206,136904298954967),(1225,75263897389754469116870841),(1228,1058466873409683661),(1240,1044962122311327951),(1251,157784281153592),(1270,16107814976),(1293,1135026959375114270),(1328,129208119345182),(1331,139104932921525),(1334,1040455773166624934),(1338,8043708243427744768027),(1349,292766964282376230),(1353,15771574302),(1358,15033311290),(1361,1121528813870399654),(1365,9335174029561080512725),(1371,129207784661199),(1379,103908211286058),(1380,1035947225669755014),(1387,76171514199766512648683714),(1390,16107814970),(1409,13825351710),(1411,16107814942),(1414,15034073152),(1433,16107962574),(1440,13826023521),(1443,10470252679),(1445,1058466873409249419),(1452,3947895998738931843119),(1453,136905372663977),(1471,118211393167499),(1478,15033032734),(1479,118207633670168),(1481,127001244287006),(1484,1139547611097522381),(1511,25841342079002),(1520,698126666081722410),(1530,34458075608699324796076050),(1555,481920898283561007),(1556,563008781655957551),(1560,157245868032106),(1562,1080992560945946667),(1565,128658296430698),(1567,126458468679770),(1585,1135026961186545691),(1592,1135035757279698987),(1601,127008761061545),(1603,14362239006),(1606,131956832125040),(1612,72543592461755873944264735),(1638,8634116679520659103951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400950 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2ea02fc0b700dd 0x81a037c565158e 0x564321824104ea 0x11d41868377031e) (w 0x4d4037805d05d2 0x2a74040805b0032 0x14422b847d016e 0x6609c800f00c2)) (q (w 0x6ec0f7875902dd 0xc3400f8097034a 0x6409b8173000a 0x16c028813900c2) (w 0x17c200cca9d001e 0x12e41a6835d0b52 0x74c43b85230ff2 0x175a03bc7170e8a))) (q (q (w 0x74c04f806700d6 0x2f3c03a807b004a 0x1dc09a826d10e2 0xad4002844f08c6) (w 0x1c086813702e6 0x19e04081390042 0x4d45e78c2918c5 0x84140802d00d7)) (q (w 0x6403380810272 0x14402d800f153a 0xec438b402d8046 0x4dc002806b00ef) (w 0x2a7400c8067005a 0x16c02880810046 0x18464c4019801e 0x1cfc34380810272)))) (q (q (q (w 0x1c092402d8046 0x127400440678d0e 0x1d2c033858704b6 0x16c0078019005a) (w 0x132a004c1390042 0x22440e58407199a 0x41c1e684a31516 0x29b44d8808d01c2)) (q (w 0x3e30383a5190e 0x190c0ac83bd0505 0xc3423a818f076a 0x115c23e806105d2) (w 0xb63c287b28033 0x5cc04b81a503de 0x18400c801f00ba 0x4d430f800f00de))) (q (q (w 0x181c30c86171852 0x14400486010c06 0x2604080230272 0xda007c0231861) (w 0xde00481390072 0x14f400f88a904f1 0x115c1e183a705d2 0x1940ac80988073)) (q (w 0x9a4385801f00ba 0x18401c86f90032 0x9431840398786 0xc541c9834d012a) (w 0x1aa415e84090cc2 0x1a4435186a1028a 0xdc01c80810ce2 0x16409c80230012))))) (q (q (q (q (w 0x148c2cd8c7080a3 0x28c01981ed0f7a 0xd3404a8463004a 0xc0c07b83930276) (w 0x20409c8495062a 0x2401b80390cc2 0x14402c81390046 0x4e42d480ee8067)) (q (w 0x1a449281a280a3 0x3b402f80eb01ce 0x1c081855900a2 0x14609c81950042) (w 0x8c01c82db0cf5 0x14409c86f9000a 0x16600480370066 0x20402dc0630d41))) (q (q (w 0xdc01980510046 0x20202ec0590012 0x144007405f8172 0x3e00480370066) (w 0x9bc0bc82cb01e9 0x4245ac83f5096e 0x3c09a840909ba 0x13a428a85af0ff2)) (q (w 0x74c43b85210a46 0x8c01c849500be 0xdc01980510272 0x20402e80590012) (w 0x30d424e88ce801f 0x14402c805d001e 0x4e401b80390066 0x3e00480810046)))) (q (q (q (w 0xe4019c32b0c3d 0x180c30b8135006e 0x4e4004800f0c02 0x33a004c0810046) (w 0x4e41d180090256 0x1c5408d8704801f 0x3c07f81d3091a 0x3e1d18ab7016a)) (q (w 0x215c344836b02b5 0xa0409c80090022 0x3c04080b5008e 0xbc0a9830a8047) (w 0x1a7c29b80e504a2 0x123434486830e7a 0x215c09c8021000e 0x71a017c0230012))) (q (q (w 0x4d40e98353025e 0x1cf43be87150e0a 0x3fc2468c3b0d06 0x2040078023005e) (w 0x1e413d400f8272 0x3e0048139001e 0x215c14080c9093d 0x2fa011c1390012)) (q (w 0xba42ad82df0506 0x1844078023074e 0x4e401082810022 0x97408540238012) (w 0x4e442b837b156e 0x1a417c402f8012 0x151c5bf822301da 0x215c01082d10546)))))) (q (q (q (q (q (w 0x8c33080378272 0x2401cc0c9005e 0x4fc0894047801e 0xb440634051874e) (w 0xd4417b405995ae 0x7c0ce828680bb 0x63c252843c803f 0x45c21d801f00ba)) (q (w 0xbf403f8b5b080e 0x47c2b385ad01e2 0xd4c330805904d6 0x19c433e868d0cf6) (w 0x8424a86250cfe 0x215c0118051074e 0x4e4023800f0102 0x2fd42a9401f8012))) (q (q (w 0x1a5c1a9804f081a 0xb8434d8699057a 0x10402c80b904d6 0x11c42b8051003e) (w 0x4e4004800f0046 0x4d402b404f8102 0xc2202bc1d3006a 0x13c0e98057015a)) (q (w 0x11c028801f0172 0x20442b81390046 0x13d200fc00f0012 0x5a456b40478d02) (w 0x5cc15a844f08b2 0x840038163024e 0x203c1668992800f 0xa0400880190c86)))) (q (q (q (w 0x66003807907aa 0x19f434680010cf5 0x402a80768003 0x1a641698696809f) (w 0x1dc09a804f0656 0x11c00380190002 0x3c00f8079000a 0x4e4004808110ae)) (q (w 0xe4007c1810003 0x8c019401f8012 0x7c30b8135001e 0x430186010102) (w 0x7e03c8c86801f 0x64306814f0c3d 0x3c00f8a61000e 0x430086030c1e))) (q (q (w 0x600488570272 0x32c163800b0621 0x320c0b240078502 0x1f41828919074a) (w 0x1e42b80070017 0x4407d8ac9104d 0xebc2f7400f8502 0x1cf418a804b0056)) (q (w 0x2d424686890e0a 0x1c42b8021001e 0x2c09c80090002 0x24000813910ae) (w 0x2944148826800f 0x2d6c2a6862d0842 0x324145802f006e 0x2409c88570042))))) (q (q (q (q (w 0x9405188228017 0x198418a80f7075e 0x4e400580f30ce2 0x215c00380230002) (w 0x9c401a400f8012 0x3dc1d780250146 0x3cc0078041062a 0x20442b80230016)) (q (w 0x1c00480010272 0x11417f80888017 0x24f40dc811108fa 0xa2c13b82890182) (w 0x7e42c58093018a 0x2c1ea807900fa 0x4e442b8021000e 0x1512003c0090002))) (q (q (w 0x4e400080070156 0x185c614861e8017 0x2c03e83050c8a 0x400386010c06) (w 0x2404088570272 0x1e1c181628003 0x19da004c0011665 0xa4005c0010a5e)) (q (w 0x3e000867714ea 0x4600d8001160d 0x27b200cc00115b9 0x437d401f8002) (w 0xa5464640218012 0x8e00284910dbe 0xa634f844b12d9 0x2434e848d0d12)))) (q (q (q (w 0x13ac012859a8057 0x25b406a80b1069a 0x1b4354818308c6 0x5c41c2811502d6) (w 0x1418a82af0802 0x180c349869f0922 0xbe0be80010ce2 0x140e5849109c9)) (q (w 0x115c0b886570742 0xd60be83650002 0x5f41b2896d0045 0x1442011c0090002) (w 0xc540b88385004a 0xbc0be82c30002 0x8e01180090056 0x5f401180150c7d))) (q (q (w 0x19c200ac0090056 0x8fc11c40238a76 0x2aac25884850a02 0x4c40a5873d034a) (w 0x1a24341877d062a 0xae0048001091a 0x115c1bc8027098d 0x5f461f8041015a)) (q (w 0x7c0158020804f 0xb0a010c01502fa 0xac00c8021004e 0x7c0be80150012) (w 0x151424682668033 0x540be80190c2a 0x5c0ea40158002 0x400a800d0026))))))) (q (q (q (q (q (q (w 0xa5400740158012 0x36c0428072801f 0x1418a831f11be 0x4400a8001091e) (w 0x12437d40198012 0x2400880150002 0x3f401e401f8032 0x156408c80da8043)) (q (w 0x541cc839306ca 0x9b2013c0090022 0x400585c100f6 0xca4581800b852a) (w 0x7c0028001004e 0x4404080190042 0x180a015c009002a 0x84007867100b6))) (q (q (w 0x2400a80110032 0xe52007c02b0102 0xde08c80d90c42 0xdc00580430c11) (w 0x140f28157001e 0x44010802b003e 0x20400a80190012 0x4581400f8002)) (q (w 0x8400783290016 0x20400c801f000a 0x2e00880150012 0x1ec0108c3504d9) (w 0xca400285d1091e 0x4400a8009062a 0x3e00580810c32 0x1428c83af05ad)))) (q (q (q (w 0xc6c39f803d091e 0x3c0138709093a 0x400586e30c32 0x1b0a005c009002a) (w 0x2f3c24781350cba 0x3a40fe86070122 0x4424a8303000a 0x5400586750102)) (q (w 0xfc5c640098012 0x2e00d80010c12 0x17fc0f78a930059 0x6c301861d0016) (w 0x121c6138b928017 0x180c2ec81d10c3a 0x2040be801b0c02 0x400e400b8016))) (q (q (w 0xc740ee81b0801f 0x4200ac1bb0023 0x6ec2488005010e 0x46004800f0d3e) (w 0x1400cc0870361 0x240dd8b5b0a0a 0x660dd8018803b 0x1984248844b0725)) (q (w 0x2d6c40c8019000a 0x44194801d0376 0x2c32008c0090016 0xf7c27f40198002) (w 0x25b4053872d06f2 0x7618a80090002 0x60c0a6815105f5 0x7e15780b10c52))))) (q (q (q (q (w 0x2cc429804d0d41 0x1f6c3e6801f0bbe 0x27c06a84eb09de 0x3343498671022a) (w 0x123406186a9036e 0x20400780090d3e 0x50a00fc00b0002 0xe3c099828d060e)) (q (w 0xd4c3ed87f90abe 0x1a5c27584e9027a 0x1aa400f8023057a 0x2421a848d0186) (w 0x1a4c34d8671092a 0x1a7c00885bb0d32 0x2c0008081001e 0x7e007869f02ea))) (q (q (w 0xc6c39a81870291 0x123401487050efa 0x2400083a30d62 0x271c06b4021862a) (w 0x12c403a802f034a 0xec16c8025070a 0x840618393003a 0x4004800b062a)) (q (w 0x8e3448021803e 0x8c01a88770df9 0x1d7c27485210d06 0x7c248869f0b9a) (w 0x36c01080050022 0x4400f800b02aa 0x38c1d38146800b 0x8c00286610106)))) (q (q (q (w 0x2c004801f0042 0x16cc5c78014800b 0x26641b68b468023 0x14d4045814d085e) (w 0x33400480c3009a 0xabc00081b70016 0x4d45f080bc802b 0x541d386170466)) (q (w 0x30c30f81b70102 0x240008615091a 0x1430186010016 0xc1c14680a0802b) (w 0x74c038895110b2 0xc1c20a80f4803f 0x74c402859d02ce 0x8424b80028043))) (q (q (w 0xfb400f81ab034e 0xe30885fb086a 0x1c442c830702d9 0x84270401f83a6) (w 0x14c00f81ab034e 0xcfc09a81090ee6 0x286c09780030c2e 0x187c0e980150c1a)) (q (w 0x1254307848d0186 0x182430186110c02 0x20400886150002 0xe004800b000a) (w 0x30c018801d01b5 0x4404780030302 0x2c00280090002 0x62001c0050a8a)))))) (q (q (q (w 0x10ac0604005801e 0x2e641458b5b0b16 0x25b2007c3d514ce 0x24002800f01a2) (w 0x3e13d800b0006 0x4a422982f10345 0x41406085ab0242 0x7e418a84f70126)) (q (w 0x14007807d0882 0xc00583d50002 0x1f432240058012 0x1a008c009001f) (w 0xf540a080df1696 0x4d40808aa2800f 0x187c0e98617074a 0x13cc00385d8802b))) (q (q (w 0x187c307883706ba 0x321c00a80d112da 0xc00480810022 0x1430186010016) (w 0x4d40078032800f 0x180c0038b930102 0x2400180050c02 0x45a040038016)) (q (w 0x5c0ea80030d72 0x40018013001a 0xe0c00d86068003 0x480030002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h59 h91 h95 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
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
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have good : Claims4 f s2400950 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u98 (R u65 Z1695 65) 98),(R (R Z2748 u119 119) u125 125),(R (R Z3965 u79 79) u93 93)⟩,⟨Z542,Z1958,Z3015,(R Z4058 u93 93)⟩,⟨(R u82 Z912 82),Z2229,Z3500,Z4125⟩,⟨(R u82 Z1316 82),Z2377,Z3813,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1770 u36 36),Z2783,(R Z3981 u87 87)⟩,⟨Z621,Z2076,(R Z3097 u64 64),(R Z4074 u96 96)⟩,⟨(R u82 Z997 82),Z2262,Z3614,Z4141⟩,⟨(R u95 (R u91 Z1384 91) 95),Z2537,Z3866,(R u95 (R u91 Z1384 91) 95)⟩⟩,⟨⟨Z282,(R u98 Z1839 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4006⟩,⟨Z710,Z2117,Z3223,Z4093⟩,⟨Z1076,Z2320,Z3670,Z4159⟩,⟨(R Z1446 u96 96),Z2630,Z3928,(R Z1446 u96 96)⟩⟩,⟨⟨(R u65 Z449 65),Z1894,(R (R Z2964 u123 123) u125 125),(R Z4026 u87 87)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2170,Z3427,Z4109⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2357,Z3759,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩,⟨Z1546,Z2691,Z3947,Z1546⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u98 Z1730 98),Z2755,(R Z3969 u79 79)⟩,⟨(R u91 Z554 91),(R (R (R Z2008 u104 104) u111 111) u119 119),(R u63 (R u59 Z3023 59) 63),(R Z4062 u93 93)⟩,⟨Z924,Z2242,Z3540,Z4129⟩,⟨(R u82 Z1328 82),Z2381,Z3826,(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1780,Z2793,(R Z3988 u96 96)⟩,⟨Z630,Z2094,(R (R Z3118 u123 123) u128 128),(R Z4078 u96 96)⟩,⟨(R u82 Z1009 82),Z2268,Z3618,Z4146⟩,⟨Z1407,(R u34 (R u18 Z2557 18) 34),Z3875,Z1407⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z1866,Z2922,Z4012⟩,⟨Z720,(R u34 Z2131 34),(R (R Z3227 u125 125) u128 128),Z4097⟩,⟨(R u82 Z1103 82),(R (R Z2326 u111 111) u125 125),Z3686,Z4163⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3932,(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨Z460,Z1903,Z2978,(R Z4030 u87 87)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u59 Z2190 59),Z3460,Z4113⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),Z2362,Z3765,(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z2697,Z3951,(R (R (R Z1628 u24 24) u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1736 98),Z2767,(R Z3973 u79 79)⟩,⟨(R u4 Z585 4),(R u40 Z2019 40),(R u63 (R u59 Z3035 59) 63),(R Z4066 u96 96)⟩,⟨(R u91 Z952 91),Z2253,Z3561,Z4133⟩,⟨(R u91 Z1369 91),Z2474,Z3848,(R u91 Z1369 91)⟩⟩,⟨⟨(R u65 Z226 65),Z1790,Z2804,Z3995⟩,⟨Z653,Z2103,(R (R Z3122 u123 123) u128 128),Z4082⟩,⟨Z1032,Z2275,Z3633,Z4150⟩,⟨(R Z1418 u27 27),(R u98 (R u82 Z2583 82) 98),Z3918,(R Z1418 u27 27)⟩⟩,⟨⟨(R u1 Z421 1),Z1880,Z2946,(R (R Z4018 u87 87) u93 93)⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u98 Z2151 98),Z3323,Z4101⟩,⟨(R u82 Z1113 82),Z2331,Z3729,Z4167⟩,⟨Z1503,Z2665,Z3936,Z1503⟩⟩,⟨⟨(R Z509 u66 66),(R u34 Z1911 34),Z2995,(R (R Z4050 u93 93) u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2205,Z3465,Z4117⟩,⟨Z1271,Z2367,Z3794,Z1271⟩,⟨Z1659,(R (R Z2721 u55 55) u61 61),Z3956,Z1659⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1742 98),Z2778,(R Z3977 u79 79)⟩,⟨(R Z613 u68 68),(R u40 (R u8 Z2026 8) 40),(R u59 Z3074 59),(R Z4070 u96 96)⟩,⟨Z970,Z2257,Z3594,Z4137⟩,⟨(R u91 Z1375 91),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3856,(R u91 Z1375 91)⟩⟩,⟨⟨(R u65 Z237 65),Z1795,(R (R (R Z2881 u24 24) u55 55) u64 64),Z3999⟩,⟨(R (R Z695 u6 6) u16 16),Z2112,(R (R Z3200 u61 61) u64 64),Z4086⟩,⟨Z1048,(R (R Z2300 u47 47) u61 61),Z3641,Z4155⟩,⟨(R u91 Z1429 91),(R u59 Z2609 59),(R Z3924 u93 93),(R u91 Z1429 91)⟩⟩,⟨⟨(R u65 Z437 65),Z1887,(R (R Z2959 u123 123) u125 125),(R Z4022 u87 87)⟩,⟨Z816,(R u98 Z2158 98),Z3337,Z4105⟩,⟨(R u82 Z1120 82),Z2341,Z3739,(R u82 Z1120 82)⟩,⟨Z1513,Z2680,(R Z3940 u79 79),Z1513⟩⟩,⟨⟨Z517,(R u98 Z1938 98),Z3003,(R Z4054 u93 93)⟩,⟨(R u82 Z906 82),(R (R Z2221 u111 111) u123 123),Z3491,Z4121⟩,⟨(R u18 Z1290 18),Z2371,Z3805,(R u18 Z1290 18)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z2732,Z3960,(R u34 (R u1 Z1669 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u34 Z1715 34),(R (R Z2750 u119 119) u125 125),(R (R Z3966 u79 79) u96 96)⟩,⟨(R u91 Z546 91),(R (R (R Z1984 u7 7) u47 47) u55 55),Z3016,(R Z4059 u93 93)⟩,⟨(R u82 Z914 82),Z2230,Z3521,Z4126⟩,⟨(R u82 Z1319 82),Z2378,Z3816,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1777,Z2787,(R Z3982 u87 87)⟩,⟨Z622,Z2088,Z3111,(R Z4075 u96 96)⟩,⟨(R u82 Z998 82),Z2265,Z3615,Z4142⟩,⟨(R (R u91 Z1391 91) u123 123),Z2538,Z3868,(R (R u91 Z1391 91) u123 123)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R (R Z1850 u68 68) u104 104),Z2912,Z4008⟩,⟨Z712,(R u34 Z2119 34),(R (R Z3224 u125 125) u128 128),Z4094⟩,⟨(R u18 Z1081 18),(R (R Z2323 u111 111) u125 125),Z3680,Z4160⟩,⟨(R (R Z1469 u31 31) u61 61),Z2636,Z3929,(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z450 65),Z1898,Z2965,(R Z4027 u87 87)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u59 Z2173 59),Z3451,Z4110⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2358,Z3762,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨(R (R Z1547 u93 93) u96 96),Z2692,Z3948,(R (R Z1547 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u98 Z1731 98),Z2756,(R Z3970 u79 79)⟩,⟨(R u91 Z558 91),(R (R (R Z2009 u104 104) u111 111) u119 119),(R u63 (R u59 Z3024 59) 63),(R Z4063 u93 93)⟩,⟨Z936,(R Z2247 u36 36),Z3542,Z4130⟩,⟨(R u82 Z1329 82),Z2435,Z3829,(R u82 Z1329 82)⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),Z1781,Z2794,Z3991⟩,⟨Z632,Z2096,(R (R Z3119 u123 123) u128 128),Z4079⟩,⟨(R u82 Z1011 82),Z2269,Z3619,Z4147⟩,⟨Z1411,(R u34 (R u18 Z2560 18) 34),Z3878,Z1411⟩⟩,⟨⟨Z406,Z1874,(R u59 Z2926 59),Z4013⟩,⟨Z721,(R u34 Z2134 34),(R Z3229 u128 128),Z4098⟩,⟨(R u82 Z1107 82),(R (R Z2328 u111 111) u125 125),Z3688,Z4164⟩,⟨Z1500,(R (R Z2646 u119 119) u123 123),Z3933,Z1500⟩⟩,⟨⟨Z486,Z1905,Z2989,(R Z4031 u87 87)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2192 u47 47),Z3462,Z4114⟩,⟨Z1235,Z2363,Z3773,Z1235⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z2699,Z3952,(R (R (R Z1629 u16 16) u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1737 98),Z2768,(R Z3974 u79 79)⟩,⟨Z595,(R u40 (R u8 Z2020 8) 40),(R u59 (R Z3042 u27 27) 59),(R Z4067 u96 96)⟩,⟨Z953,Z2254,Z3582,Z4134⟩,⟨(R u91 Z1370 91),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3849,(R u91 Z1370 91)⟩⟩,⟨⟨(R u65 Z231 65),Z1791,Z2805,Z3996⟩,⟨(R (R Z665 u79 79) u93 93),Z2106,Z3177,Z4083⟩,⟨Z1037,Z2276,Z3635,Z4152⟩,⟨(R u91 Z1423 91),(R u98 (R u82 Z2586 82) 98),(R Z3919 u79 79),(R u91 Z1423 91)⟩⟩,⟨⟨(R u1 Z423 1),Z1881,Z2947,(R (R Z4019 u87 87) u96 96)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z2152 98),Z3327,Z4102⟩,⟨(R u82 Z1114 82),Z2332,Z3733,(R u82 Z1114 82)⟩,⟨Z1504,(R Z2671 u36 36),Z3937,Z1504⟩⟩,⟨⟨(R Z510 u66 66),(R u40 (R u34 Z1917 34) 40),Z2997,(R Z4051 u93 93)⟩,⟨(R u82 Z901 82),Z2211,Z3467,Z4118⟩,⟨(R u91 Z1277 91),Z2368,Z3800,(R u91 Z1277 91)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R (R Z2722 u55 55) u61 61),Z3957,(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨Z88,(R u98 (R Z1745 u66 66) 98),Z2779,(R Z3978 u79 79)⟩,⟨(R Z615 u68 68),(R u40 (R u8 Z2031 8) 40),(R u59 Z3075 59),(R Z4071 u96 96)⟩,⟨(R u18 Z972 18),Z2258,Z3595,Z4138⟩,⟨(R u95 (R u91 Z1378 91) 95),Z2488,Z3857,(R u95 (R u91 Z1378 91) 95)⟩⟩,⟨⟨(R u65 Z238 65),Z1796,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4000⟩,⟨Z698,Z2114,(R (R Z3201 u61 61) u64 64),Z4090⟩,⟨Z1059,(R (R Z2302 u47 47) u61 61),Z3651,Z4156⟩,⟨(R u91 Z1430 91),(R u59 Z2614 59),(R Z3925 u96 96),(R u91 Z1430 91)⟩⟩,⟨⟨(R u65 Z443 65),Z1888,(R (R Z2960 u123 123) u125 125),(R Z4023 u87 87)⟩,⟨(R (R (R Z824 u72 72) u79 79) u96 96),(R u98 Z2160 98),Z3339,Z4106⟩,⟨(R u82 Z1121 82),Z2343,Z3741,(R u82 Z1121 82)⟩,⟨Z1515,Z2681,(R Z3943 u87 87),Z1515⟩⟩,⟨⟨Z519,(R u98 Z1948 98),Z3004,(R Z4055 u93 93)⟩,⟨(R u82 Z907 82),(R (R Z2222 u111 111) u123 123),Z3495,Z4122⟩,⟨(R u18 Z1297 18),Z2374,Z3806,(R u18 Z1297 18)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z2733,(R Z3961 u79 79),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 Z1716 34),(R (R Z2752 u119 119) u125 125),(R Z3967 u79 79)⟩,⟨Z547,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3017,(R Z4060 u93 93)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2235,Z3536,Z4127⟩,⟨(R u82 Z1323 82),Z2379,Z3817,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1778,Z2788,(R Z3985 u93 93)⟩,⟨Z625,Z2091,Z3112,(R Z4076 u96 96)⟩,⟨(R u82 Z1000 82),Z2266,Z3616,Z4144⟩,⟨Z1394,Z2539,Z3873,Z1394⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z1852,(R u59 Z2915 59),Z4010⟩,⟨Z718,(R u34 Z2125 34),(R (R Z3225 u125 125) u128 128),Z4095⟩,⟨(R u18 Z1083 18),(R Z2324 u111 111),Z3682,Z4161⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3930,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z452 65),Z1900,Z2966,(R Z4028 u87 87)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u59 Z2180 59),Z3452,Z4111⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),Z2359,Z3763,(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨(R (R Z1548 u93 93) u96 96),Z2693,Z3949,(R (R Z1548 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 Z1732 98),Z2757,(R Z3971 u79 79)⟩,⟨(R Z560 u79 79),(R u40 Z2013 40),(R u63 (R u59 Z3029 59) 63),(R Z4064 u93 93)⟩,⟨(R Z941 u27 27),Z2250,Z3543,Z4131⟩,⟨(R u82 Z1332 82),(R u40 Z2446 40),Z3830,(R u82 Z1332 82)⟩⟩,⟨⟨Z194,Z1782,Z2800,Z3992⟩,⟨Z634,Z2100,(R (R Z3120 u123 123) u128 128),Z4080⟩,⟨Z1023,Z2271,Z3620,Z4148⟩,⟨Z1412,(R u34 (R u18 Z2561 18) 34),Z3879,Z1412⟩⟩,⟨⟨(R u1 Z417 1),Z1875,(R u59 Z2928 59),Z4014⟩,⟨Z722,(R u98 Z2145 98),Z3317,Z4099⟩,⟨(R u82 Z1108 82),Z2329,Z3697,Z4165⟩,⟨Z1501,Z2647,Z3934,Z1501⟩⟩,⟨⟨Z488,(R u40 (R u34 Z1906 34) 40),Z2992,(R Z4032 u87 87)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2198,Z3463,Z4115⟩,⟨(R Z1259 u27 27),Z2364,Z3774,(R Z1259 u27 27)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z2700,Z3954,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1739 98),Z2773,(R Z3975 u79 79)⟩,⟨Z598,(R u40 (R u8 Z2021 8) 40),Z3071,(R Z4068 u96 96)⟩,⟨(R u91 Z963 91),Z2255,Z3589,Z4135⟩,⟨(R u95 (R u91 Z1372 91) 95),(R (R Z2484 u111 111) u128 128),Z3854,(R u95 (R u91 Z1372 91) 95)⟩⟩,⟨⟨(R u65 Z232 65),Z1792,Z2859,Z3997⟩,⟨(R (R Z670 u79 79) u93 93),Z2109,(R (R Z3198 u61 61) u64 64),Z4084⟩,⟨Z1038,(R (R Z2297 u47 47) u61 61),Z3637,Z4153⟩,⟨(R u91 Z1424 91),(R u98 (R u82 Z2587 82) 98),Z3920,(R u91 Z1424 91)⟩⟩,⟨⟨(R u1 Z426 1),Z1882,Z2948,(R Z4020 u87 87)⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u98 Z2154 98),Z3328,Z4103⟩,⟨(R u82 Z1115 82),Z2333,Z3735,(R u82 Z1115 82)⟩,⟨Z1509,Z2678,Z3938,Z1509⟩⟩,⟨⟨Z512,(R u98 Z1936 98),Z2998,(R Z4052 u93 93)⟩,⟨(R u82 Z902 82),(R (R Z2217 u111 111) u123 123),Z3488,Z4119⟩,⟨(R Z1286 u93 93),Z2369,Z3801,(R Z1286 u93 93)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R (R Z2724 u55 55) u61 61),Z3958,(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1746,Z2781,(R Z3979 u79 79)⟩,⟨(R Z616 u68 68),Z2064,(R u59 Z3080 59),(R Z4072 u96 96)⟩,⟨(R u18 Z974 18),Z2259,Z3596,Z4139⟩,⟨(R u95 (R u91 Z1379 91) 95),Z2512,Z3860,(R u95 (R u91 Z1379 91) 95)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1827 98),(R (R Z2907 u119 119) u128 128),Z4004⟩,⟨Z700,Z2115,Z3220,Z4091⟩,⟨(R (R Z1070 u87 87) u93 93),Z2307,Z3661,Z4157⟩,⟨Z1436,Z2623,Z3926,Z1436⟩⟩,⟨⟨(R u65 Z446 65),Z1892,(R (R Z2961 u123 123) u125 125),(R Z4024 u87 87)⟩,⟨(R (R (R Z828 u72 72) u79 79) u96 96),(R u98 Z2163 98),Z3341,Z4107⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2345,Z3756,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩,⟨Z1516,Z2682,(R Z3945 u93 93),Z1516⟩⟩,⟨⟨(R Z536 u27 27),(R u98 Z1950 98),Z3007,(R Z4056 u93 93)⟩,⟨(R u82 Z909 82),Z2223,Z3496,Z4123⟩,⟨(R u18 Z1299 18),Z2375,Z3808,(R u18 Z1299 18)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z2736,(R Z3962 u79 79),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z2753,(R Z3968 u79 79)⟩,⟨(R u91 Z548 91),(R (R Z2006 u104 104) u111 111),(R u63 (R u59 Z3019 59) 63),(R Z4061 u93 93)⟩,⟨Z917,Z2236,Z3538,Z4128⟩,⟨(R u82 Z1325 82),Z2380,Z3823,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1779,Z2789,(R Z3986 u93 93)⟩,⟨Z628,Z2093,Z3117,(R Z4077 u96 96)⟩,⟨(R u82 Z1007 82),Z2267,Z3617,Z4145⟩,⟨Z1406,(R u34 (R u18 Z2551 18) 34),Z3874,Z1406⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z1854,(R u59 Z2916 59),Z4011⟩,⟨Z719,(R u34 Z2126 34),(R (R Z3226 u125 125) u128 128),Z4096⟩,⟨(R u18 Z1094 18),(R (R Z2325 u111 111) u125 125),Z3684,Z4162⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3931,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨Z455,Z1901,Z2977,(R Z4029 u87 87)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u59 Z2186 59),Z3458,Z4112⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z2361,Z3764,(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),Z2696,Z3950,(R (R (R Z1627 u16 16) u24 24) u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1735 98),Z2761,(R Z3972 u79 79)⟩,⟨Z565,(R u40 Z2014 40),(R u63 (R u59 Z3030 59) 63),(R Z4065 u96 96)⟩,⟨(R u91 Z951 91),Z2252,Z3553,Z4132⟩,⟨(R u95 (R u91 Z1368 91) 95),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3832,(R u95 (R u91 Z1368 91) 95)⟩⟩,⟨⟨(R u1 Z211 1),Z1789,Z2802,Z3994⟩,⟨Z651,Z2102,(R Z3121 u123 123),Z4081⟩,⟨Z1025,Z2273,Z3632,Z4149⟩,⟨Z1413,(R u98 (R u82 Z2577 82) 98),Z3881,Z1413⟩⟩,⟨⟨(R u1 Z420 1),Z1877,Z2932,Z4016⟩,⟨Z723,(R u98 Z2148 98),Z3318,Z4100⟩,⟨(R u82 Z1109 82),Z2330,Z3719,Z4166⟩,⟨Z1502,Z2652,Z3935,Z1502⟩⟩,⟨⟨Z498,(R u34 Z1910 34),Z2994,(R Z4033 u87 87)⟩,⟨(R u18 Z894 18),Z2200,Z3464,Z4116⟩,⟨(R u91 Z1265 91),Z2365,Z3793,(R u91 Z1265 91)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z2710,Z3955,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1740 98),Z2776,(R Z3976 u79 79)⟩,⟨(R Z612 u68 68),(R u40 Z2025 40),(R u59 Z3073 59),(R Z4069 u96 96)⟩,⟨(R Z966 u87 87),Z2256,Z3591,Z4136⟩,⟨(R u95 (R u91 Z1373 91) 95),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3855,(R u95 (R u91 Z1373 91) 95)⟩⟩,⟨⟨(R u65 Z233 65),Z1794,(R u40 Z2871 40),Z3998⟩,⟨(R Z694 u16 16),Z2111,(R (R Z3199 u61 61) u64 64),Z4085⟩,⟨Z1039,(R (R Z2299 u47 47) u61 61),Z3639,Z4154⟩,⟨(R u91 Z1428 91),Z2594,(R Z3922 u87 87),(R u91 Z1428 91)⟩⟩,⟨⟨(R u65 Z434 65),Z1886,Z2958,(R Z4021 u87 87)⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u98 Z2157 98),Z3335,Z4104⟩,⟨(R u82 Z1119 82),Z2339,Z3738,(R u82 Z1119 82)⟩,⟨Z1510,Z2679,Z3939,Z1510⟩⟩,⟨⟨Z513,(R u98 Z1937 98),Z3001,(R Z4053 u93 93)⟩,⟨(R u82 Z903 82),(R (R Z2219 u111 111) u123 123),Z3489,Z4120⟩,⟨Z1288,Z2370,Z3803,Z1288⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z2726 u55 55) u61 61),Z3959,(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1764,Z2782,(R Z3980 u79 79)⟩,⟨Z618,Z2065,(R u59 Z3081 59),(R Z4073 u96 96)⟩,⟨(R u18 Z985 18),Z2261,Z3613,Z4140⟩,⟨(R u91 Z1381 91),Z2525,Z3861,(R u91 Z1381 91)⟩⟩,⟨⟨Z244,(R u98 Z1828 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4005⟩,⟨Z701,Z2116,Z3221,Z4092⟩,⟨(R (R Z1075 u87 87) u93 93),Z2311,Z3665,Z4158⟩,⟨Z1440,Z2624,Z3927,Z1440⟩⟩,⟨⟨(R u65 Z447 65),Z1893,(R Z2962 u123 123),(R Z4025 u87 87)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2166,Z3422,Z4108⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2356,Z3758,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩,⟨Z1545,Z2690,(R Z3946 u96 96),Z1545⟩⟩,⟨⟨(R u91 Z541 91),(R Z1955 u104 104),Z3013,(R Z4057 u93 93)⟩,⟨(R u82 Z910 82),Z2227,Z3498,Z4124⟩,⟨(R u18 Z1306 18),Z2376,Z3809,(R u18 Z1306 18)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z2747 u119 119) u125 125),(R (R Z3963 u79 79) u87 87),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
