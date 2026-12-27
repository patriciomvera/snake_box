import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2400950 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 7449960495) (lf 141838208024582) (lf 141838208024582)) (node (lf 106113677910169) (lf 3309861) (lf 106113677910169) (lf 106113677910169)) (node (lf 532543) (lf 123154966773776) (lf 532543) (lf 532543)) (node (lf 1794139) (lf 136354475212896) (lf 1794139) (lf 1794139))) (node (node (lf 113261375783055) (lf 1693419988264484952) (lf 113261375783055) (lf 113261375783055)) (node (lf 7181033515) (lf 3506497) (lf 7181033515) (lf 7181033515)) (node (lf 12175256455500821782538) (lf 126454307012636) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 138553499295900)) (node (node (lf 14631026843) (lf 1007711) (lf 14631026843) (lf 14631026843)) (node (lf 1450033) (lf 3514795) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 131954281152576) (lf 62128917192783) (lf 62128917192783)) (lf 12986944728738332016672)) (node (node (lf 35736342749213) (lf 1974465) (lf 35736342749213) (lf 35736342749213)) (node (lf 66524816023605) (lf 3187075) (lf 66524816023605) (lf 66524816023605)) (node (lf 103367511432038389123694614) (lf 128656685744206) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 109412288176133265261412394))) (node (node (node (lf 5033287691) (lf 62129722499121) (lf 5033287691) (lf 5033287691)) (node (lf 160532187676712) (lf 3408175) (lf 160532187676712) (lf 160532187676712)) (node (lf 516127) (lf 105563317338136) (lf 516127) (lf 516127)) (node (lf 1794202) (lf 136354877866086) (lf 1794202) (lf 1794202))) (node (node (lf 47830836371463) (lf 8389615723) (lf 47830836371463) (lf 47830836371463)) (node (lf 7315365933) (lf 3162443) (lf 7315365933) (lf 7315365933)) (node (lf 7315628109) (lf 123155906297886) (lf 7315628109) (lf 7315628109)) (lf 6510338079)) (node (node (lf 17044242358287) (lf 909407) (lf 17044242358287) (lf 17044242358287)) (node (lf 62126769446959) (lf 3457383) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 1753174) (lf 62128917192777) (lf 62128917192777)) (lf 1900775)) (node (node (lf 53330676293663) (lf 3326211) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953526425) (lf 3416479) (lf 12953526425) (lf 12953526425)) (node (lf 1761430) (lf 119861129461846) (lf 1761430) (lf 1761430)) (lf 1941613))) (node (node (node (lf 43432789794827) (lf 13577312605488242360368) (lf 43432789794827) (lf 43432789794827)) (node (lf 11745435815) (lf 3359035) (lf 11745435815) (lf 11745435815)) (node (lf 11806208975238779568160) (lf 123155503644696) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 53332555816989) (lf 138555109113976) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 84628054252200188107210772) (lf 1007723) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 15906218155) (lf 3342675) (lf 15906218155) (lf 15906218155)) (node (lf 100949364644899552838074382) (lf 138549069316126) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 6376054863)) (node (node (lf 88521357582479) (lf 2072825) (lf 88521357582479) (lf 88521357582479)) (node (lf 106114751783081) (lf 3375473) (lf 106114751783081) (lf 106114751783081)) (node (lf 132505178595473) (lf 1917034) (lf 132505178595473) (lf 132505178595473)) (lf 66528037642343)) (node (node (lf 35736342700049) (lf 3547567) (lf 35736342700049) (lf 35736342700049)) (node (lf 11585104751533024952346) (lf 3441023) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 66526963769431) (lf 136353804124246) (lf 66526963769431) (lf 66526963769431)) (lf 139104396091627))) (node (node (node (lf 113810124972175) (lf 8121147495) (lf 113810124972175) (lf 113810124972175)) (node (lf 15637749927) (lf 3375425) (lf 15637749927) (lf 15637749927)) (node (lf 178126521466952) (lf 113260167282716) (lf 178126521466952) (lf 178126521466952)) (lf 68725987057693)) (node (node (lf 6107160603) (lf 1711436586065690684) (lf 6107160603) (lf 6107160603)) (node (lf 96768768688294) (lf 3375457) (lf 96768768688294) (lf 96768768688294)) (node (lf 1695886) (lf 131953073193006) (lf 1695886) (lf 1695886)) (lf 53332287299617)) (node (node (lf 87971601793166) (lf 2040049) (lf 87971601793166) (lf 87971601793166)) (node (lf 12416508055) (lf 3252619) (lf 12416508055) (lf 12416508055)) (node (lf 6241820693) (lf 117661569302606) (lf 6241820693) (lf 6241820693)) (lf 136904835915945)) (node (node (lf 88521357631641) (lf 3408159) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362575901) (lf 95667175669776) (lf 4362575901) (lf 4362575901)) (node (lf 66526963769369) (lf 128657491050586) (lf 66526963769369) (lf 66526963769369)) (lf 7584211023)))) (node (node (node (node (lf 10201727113) (lf 7449927759) (lf 10201727113) (lf 10201727113)) (node (lf 123705863954585) (lf 3326245) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592303) (lf 126453501706256) (lf 4362592303) (lf 4362592303)) (node (lf 50033349713947) (lf 138553498501216) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 5570256915) (lf 1693419988264484920) (lf 5570256915) (lf 5570256915)) (node (lf 129204361732267) (lf 3178821) (lf 129204361732267) (lf 129204361732267)) (node (lf 12175328519691929477130) (lf 138548935098396) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 6510338139)) (node (node (lf 8117414157133615939724) (lf 974959) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35737416622125) (lf 3342691) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412305) (lf 136352327729216) (lf 53331750412305) (lf 53331750412305)) (lf 23757406307)) (node (node (lf 35736342749209) (lf 1843393) (lf 35736342749209) (lf 35736342749209)) (node (lf 66524816023593) (lf 3219847) (lf 66524816023593) (lf 66524816023593)) (node (lf 1769687) (lf 131955220676686) (lf 1769687) (lf 1769687)) (lf 1933547))) (node (node (node (lf 1171471) (lf 13577312605488510992464) (lf 1171471) (lf 1171471)) (node (lf 1409192) (lf 3457327) (lf 1409192) (lf 1409192)) (node (lf 35738222010417) (lf 1245208) (lf 35738222010417) (lf 35738222010417)) (node (lf 1810525) (lf 138553901154406) (lf 1810525) (lf 1810525))) (node (node (lf 10671562903) (lf 8389615707) (lf 10671562903) (lf 10671562903)) (node (lf 11879686315) (lf 3359055) (lf 11879686315) (lf 11879686315)) (node (lf 1695823) (lf 126454441230366) (lf 1695823) (lf 1695823)) (lf 6376087639)) (node (node (lf 86441664369572614550798358) (lf 909375) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 62125695688721) (lf 3342697) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192721) (lf 1785946) (lf 62128917192721) (lf 62128917192721)) (lf 15571148966)) (node (node (lf 35736342732825) (lf 3350935) (lf 35736342732825) (lf 35736342732825)) (node (lf 16711622809) (lf 3359103) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 123159664394326) (lf 1777753) (lf 1777753)) (lf 68727060930667))) (node (node (node (lf 43432789794823) (lf 16175177937) (lf 43432789794823) (lf 43432789794823)) (node (lf 15503532199) (lf 3391803) (lf 15503532199) (lf 15503532199)) (node (lf 11806208975238779502624) (lf 136349643374616) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 68725718605853)) (node (node (lf 7969822190145161576584) (lf 1007707) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1433647) (lf 3490135) (lf 1433647) (lf 1433647)) (node (lf 1704143) (lf 105564793733166) (lf 1704143) (lf 1704143)) (lf 6376054815)) (node (node (lf 87421577519247) (lf 2072817) (lf 87421577519247) (lf 87421577519247)) (node (lf 97318524493969) (lf 3457393) (lf 97318524493969) (lf 97318524493969)) (node (lf 131956429430928) (lf 1966192) (lf 131956429430928) (lf 131956429430928)) (lf 62129454243881)) (node (node (lf 53328528744465) (lf 3383707) (lf 53328528744465) (lf 53328528744465)) (node (lf 1414197357364723738) (lf 3473791) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 53332287348761) (lf 138552827412566) (lf 53332287348761) (lf 53332287348761)) (lf 138554573168812))) (node (node (node (lf 113811198713999) (lf 8121147479) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416589993) (lf 3408193) (lf 12416589993) (lf 12416589993)) (node (lf 56630687948871) (lf 117658213859356) (lf 56630687948871) (lf 56630687948871)) (lf 139103322218715)) (node (node (lf 120407194837147) (lf 14020088513050138345532) (lf 120407194837147) (lf 120407194837147)) (node (lf 96768768688270) (lf 3408225) (lf 96768768688270) (lf 96768768688270)) (node (lf 1712209) (lf 1572928) (lf 1712209) (lf 1712209)) (lf 12986944728738600517712)) (node (node (lf 87971601760398) (lf 2040033) (lf 87971601760398) (lf 87971601760398)) (node (lf 12349390998) (lf 3375481) (lf 12349390998) (lf 12349390998)) (node (lf 1761367) (lf 119860592590926) (lf 1761367) (lf 1761367)) (lf 136355549880550)) (node (node (lf 88521357631633) (lf 3490079) (lf 88521357631633) (lf 88521357631633)) (node (lf 8389140541) (lf 105562780467216) (lf 8389140541) (lf 8389140541)) (node (lf 136904298930391) (lf 138553095848026) (lf 136904298930391) (lf 136904298930391)) (lf 7584210991)))) (node (node (node (node (lf 11275468937) (lf 7449927727) (lf 11275468937) (lf 11275468937)) (node (lf 106113677910161) (lf 3211559) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362592287) (lf 131951059927056) (lf 4362592287) (lf 4362592287)) (node (lf 104576584825608357357895706) (lf 128658296356966) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 1237015) (lf 13872496543862660726840) (lf 1237015) (lf 1237015)) (node (lf 11678351531) (lf 3293509) (lf 11678351531) (lf 11678351531)) (node (lf 6241755211) (lf 105563719991326) (lf 6241755211) (lf 6241755211)) (lf 6510338135)) (node (node (lf 1302559) (lf 974943) (lf 1302559) (lf 1302559)) (node (lf 35737416622121) (lf 3359079) (lf 35737416622121) (lf 35737416622121)) (node (lf 62127843434513) (lf 138551351017536) (lf 62127843434513) (lf 62127843434513)) (lf 108203214782563847118798918)) (node (node (lf 35736342749201) (lf 1135043461647171776) (lf 35736342749201) (lf 35736342749201)) (node (lf 66524816023577) (lf 3375485) (lf 66524816023577) (lf 66524816023577)) (node (lf 14497276054) (lf 136353267253326) (lf 14497276054) (lf 14497276054)) (lf 15839617194))) (node (node (node (lf 43432789811215) (lf 13577312605488510992432) (lf 43432789811215) (lf 43432789811215)) (node (lf 1368103) (lf 3522863) (lf 1368103) (lf 1368103)) (node (lf 35738222010401) (lf 113259898847256) (lf 35738222010401) (lf 35738222010401)) (node (lf 53332555817037) (lf 131957099724906) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 14429659287) (lf 1024123) (lf 14429659287) (lf 14429659287)) (node (lf 12684992683) (lf 3457359) (lf 12684992683) (lf 12684992683)) (node (lf 100949364644900102929465414) (lf 131951999451166) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 6376087631)) (node (node (lf 86441664369572614550798350) (lf 778303) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 62126769446929) (lf 3359083) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353743) (lf 1835104) (lf 132506252353743) (lf 132506252353743)) (lf 1892518)) (node (node (lf 35736342732817) (lf 3482023) (lf 35736342732817) (lf 35736342732817)) (node (lf 1414197357364871210) (lf 3383707) (lf 1414197357364871210) (lf 1414197357364871210)) (node (lf 53332287348821) (lf 126458199326806) (lf 53332287348821) (lf 53332287348821)) (lf 68727060930637))) (node (node (node (lf 43433863667727) (lf 2072825) (lf 43433863667727) (lf 43433863667727)) (node (lf 15503581351) (lf 3522875) (lf 15503581351) (lf 15503581351)) (node (lf 11806208975238511067168) (lf 138548666662936) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 68725987057749)) (node (node (lf 1269787) (lf 2072701) (lf 1269787) (lf 1269787)) (node (lf 91277957943850287122169870) (lf 3490139) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13960339598) (lf 1425454) (lf 13960339598) (lf 13960339598)) (lf 6375989279)) (node (node (lf 720663361889681550) (lf 2072801) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 132503030849681) (lf 3482023) (lf 132503030849681) (lf 132503030849681)) (node (lf 1522266157712302098) (lf 2031736) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 13282196222757367775272)) (node (node (lf 53330676293657) (lf 3375385) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362575925) (lf 3506559) (lf 4362575925) (lf 4362575925)) (node (lf 66526426882073) (lf 123159932829786) (lf 66526426882073) (lf 66526426882073)) (lf 7584211051))) (node (node (node (lf 113811198828687) (lf 7986798679) (lf 113811198828687) (lf 113811198828687)) (node (lf 8560118009301034123400) (lf 3440961) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7047159881) (lf 119857237147676) (lf 7047159881) (lf 7047159881)) (lf 123709890977949)) (node (node (lf 10604478619) (lf 2072813) (lf 10604478619) (lf 10604478619)) (node (lf 96768768655502) (lf 3440993) (lf 96768768655502) (lf 96768768655502)) (node (lf 53331750412365) (lf 117660629778496) (lf 53331750412365) (lf 53331750412365)) (lf 12986944728738600517664)) (node (node (lf 87421510402190) (lf 2040001) (lf 87421510402190) (lf 87421510402190)) (node (lf 1515577) (lf 3424633) (lf 1515577) (lf 1515577)) (node (lf 65426915254343) (lf 123159127523406) (lf 65426915254343) (lf 65426915254343)) (lf 136355549880488)) (node (node (lf 123705863954589) (lf 3522847) (lf 123705863954589) (lf 123705863954589)) (node (lf 8389107741) (lf 1179664) (lf 8389107741) (lf 8389107741)) (node (lf 123709622509721) (lf 126458870415456) (lf 123709622509721) (lf 123709622509721)) (lf 7449960551)))) (node (node (node (node (lf 1812062219) (lf 7449731119) (lf 1812062219) (lf 1812062219)) (node (lf 123708011454623) (lf 3359023) (lf 123708011454623) (lf 123708011454623)) (node (lf 516143) (lf 86871619387416) (lf 516143) (lf 516143)) (node (lf 1802459) (lf 131956831289446) (lf 1802459) (lf 1802459))) (node (node (lf 47830836371475) (lf 2040025) (lf 47830836371475) (lf 47830836371475)) (node (lf 15704899755) (lf 3342661) (lf 15704899755) (lf 15704899755)) (node (lf 7315529805) (lf 1294366) (lf 7315529805) (lf 7315529805)) (lf 6510338127)) (node (node (lf 18144022454287) (lf 974911) (lf 18144022454287) (lf 18144022454287)) (node (lf 35737416622097) (lf 3424615) (lf 35737416622097) (lf 35737416622097)) (node (lf 62128917192781) (lf 1687630) (lf 62128917192781) (lf 62128917192781)) (lf 108203214782563847118569510)) (node (node (lf 53328528793617) (lf 3195139) (lf 53328528793617) (lf 53328528793617)) (node (lf 11511308765289616048152) (lf 3391869) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14497276054) (lf 138552290541646) (lf 14497276054) (lf 14497276054)) (lf 1925290))) (node (node (node (lf 43433863553039) (lf 13577312605488510795824) (lf 43433863553039) (lf 43433863553039)) (node (lf 1324083581899038726) (lf 3326265) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 11806208975238779568176) (lf 117657945423896) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 68725987057755) (lf 136355146301546) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 14429708439) (lf 8255266907) (lf 14429708439) (lf 14429708439)) (node (lf 11611234445) (lf 3490127) (lf 11611234445) (lf 11611234445)) (node (lf 100949364644900102929432590) (lf 136350046027806) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 6376087583)) (node (node (lf 86441664369572614550765582) (lf 14093861976347205419070) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 106114751783085) (lf 3244397) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085573265) (lf 1884262) (lf 123709085573265) (lf 123709085573265)) (lf 1908841)) (node (node (lf 53330676293661) (lf 3514795) (lf 53330676293661) (lf 53330676293661)) (node (lf 1414197357364871194) (lf 3408255) (lf 1414197357364871194) (lf 1414197357364871194)) (node (lf 53332287348809) (lf 128657222615126) (lf 53332287348809) (lf 53332287348809)) (lf 13429788191944845393964))) (node (node (node (lf 96217938927759) (lf 2064632) (lf 96217938927759) (lf 96217938927759)) (node (lf 7046897705) (lf 3350935) (lf 7046897705) (lf 7046897705)) (node (lf 869298094524989600) (lf 1277980) (lf 869298094524989600) (lf 869298094524989600)) (lf 68725987057741)) (node (node (lf 6107144219) (lf 1711436586065690716) (lf 6107144219) (lf 6107144219)) (node (lf 91277957943850287122137102) (lf 3318163) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13960339598) (lf 126455514972206) (lf 13960339598) (lf 13960339598)) (lf 1843297)) (node (node (lf 87971601793174) (lf 2072769) (lf 87971601793174) (lf 87971601793174)) (node (lf 4094107701) (lf 3506545) (lf 4094107701) (lf 4094107701)) (node (lf 5973385299) (lf 2064508) (lf 5973385299) (lf 5973385299)) (lf 136905372803303)) (node (node (lf 53330676293649) (lf 3359007) (lf 53330676293649) (lf 53330676293649)) (node (lf 4362575917) (lf 3539327) (lf 4362575917) (lf 4362575917)) (node (lf 66526963769417) (lf 126458467762266) (lf 66526963769417) (lf 66526963769417)) (lf 7584211047))) (node (node (node (lf 95668115996815) (lf 2039929) (lf 95668115996815) (lf 95668115996815)) (node (lf 1400875) (lf 3473729) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 123155772080156) (lf 58829979639883) (lf 58829979639883)) (lf 139103053766813)) (node (node (lf 14631010459) (lf 16980484317) (lf 14631010459) (lf 14631010459)) (node (lf 96218677297294) (lf 3490145) (lf 96218677297294) (lf 96218677297294)) (node (lf 53331750412361) (lf 123158187999296) (lf 53331750412361) (lf 53331750412361)) (lf 12986944728738600452128)) (node (node (lf 1318945) (lf 1974497) (lf 1318945) (lf 1318945)) (node (lf 35737953542169) (lf 3449251) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038939215052822) (lf 126457662455886) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1925227)) (node (node (lf 88521357598865) (lf 3227941) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115557073053) (lf 113259361976336) (lf 106115557073053) (lf 106115557073053)) (node (lf 136354476007576) (lf 131956428636256) (lf 136354476007576) (lf 136354476007576)) (lf 7449960527)))))
set_option maxRecDepth 65536 in
private def p2400950 : Prog := (q (q (q (q (q (q (q (q (w 0xe4e06580cd0665 0xe4c17c80c905f5 0x7dc0fc835e85f3 0x71610c81c485f7) (w 0xcde1c381fb066d 0xcdc0fb82050671 0xb1617682c4866f 0xa6413bc2ed04ed)) (q (w 0xe5617682988727 0xa741cbc2df05b9 0xa1e1768286853b 0x70416e82df0579) (w 0x74410c822085bb 0x9cc175824e8733 0xae417682ea84e7 0xe760e0839b849e))) (q (q (w 0xb22148c2ed0521 0x8f40f142c984da 0x26604c81dc847b 0x9f20eec23d06a1) (w 0xb64167423d84e2 0x4520f7c1ef04fe 0xbd4127427f8192 0x93c13882f6859f)) (q (w 0x41c199427d84fa 0x86410d836c85b3 0xe2410e837085eb 0xe402642f585ea) (w 0x2d21b6c0690667 0xbc02e43898142 0xe861488298873f 0x78a1d1c08700b5)))) (q (q (q (w 0xba415d41f183e2 0xac02b43a585ce 0xea60808112874f 0xa841d5c2c1057d) (w 0xb5415643ad837e 0xabe16082ae855b 0x9e416ac2e90525 0xbc6178824e875f)) (q (w 0xd22145c26d0515 0xb921d8c34d034a 0x6c41a443b3850e 0xa36138828c876b) (w 0x9ea1dbc2e905cd 0x86c1c0427b84de 0xafc0df43b986d6 0x33c045426f84de))) (q (q (w 0xeee1518118819f 0x9ae044826b0505 0x222067c0d1019d 0xbb415540d183de) (w 0x8c4119837883df 0xd3c0fb83528507 0xc9c0d983488557 0x3ec07c83228367)) (q (w 0x44c1ca82ea86f3 0x7440e342eb849e 0x13e13e804e838f 0xdd213ec26d05a5) (w 0x64e18f83830326 0x15a166c2ed0599 0xb6c112407980f2 0xc7e1d080ee85db))))) (q (q (q (q (w 0xa4e14982e90511 0xa521cac3a101e1 0x9b414f427184e2 0xb84154426d85a6) (w 0x46409082a3052b 0xce406383048243 0x8ea063c0b30192 0x7ac10742a383d6)) (q (w 0xb1e16f82c68553 0x4e209bc01d026d 0x8ea029c18900a6 0x2840f580b50766) (w 0x92612682490482 0x78c0f380b103e5 0x32c124835103e7 0x3f4099814d06a6))) (q (q (w 0x61c0c5819b06ae 0xec19a82fd062e 0x15c005801d0032 0x14e04380530746) (w 0x32e0a780190269 0x4ca00ec01d0271 0xbc0b44135829a 0x6ac124c349029b)) (q (w 0x6ac1a442d38696 0x5ec0b141ab8696 0xb7e1da834682f7 0xb7a170c19b030d) (w 0x14e1698053029a 0xb5a169c14b0381 0xc7c1d442d78582 0xce61cd81bc863f)))) (q (q (q (w 0x7440bc82dd0449 0x1fe03f805a85bb 0x16215fc2d7057d 0x50410542d78076) (w 0x4fe09f81c08737 0xbba1d0c2ef049d 0x8dc12782e705d2 0xa9e1538118846f)) (q (w 0xaca172c2e50471 0x9c417b42b38582 0xba612780f305cf 0x712177c141041d) (w 0x2640e641c583a2 0xe407940998392 0x5a4016817e8747 0xa9408c417f82c6))) (q (q (w 0xa9616082b48233 0x54a15ac2e7049d 0xad407741538032 0xb060d4836c856b) (w 0x2134c2690001 0xa04044400184ce 0x99e17b824e8113 0x2127c2f3049d)) (q (w 0xadc08c400185c6 0xa0614b828e8233 0xb02134c29704d1 0x86416e428f8212) (w 0xade13482c2852f 0xa7608a829d0449 0x12a134c2690561 0x59a158c2cf04f6)))))) (q (q (q (q (q (w 0x2409142c1805a 0xb2a004c12f025a 0xa6408a412384d6 0xb0e07d82ea84d7) (w 0x2600482950775 0x8ea137c26f059d 0x66407e81bf074a 0x6540b681ba852b)) (q (w 0xb7607d81108597 0x292171c0fb0751 0xafc10840a58162 0x3c2169c14b05a6) (w 0xac02d42e784e2 0xbde0f7812e85e7 0xdb60c783ad05c5 0xa8a154c1f50551))) (q (q (w 0x9b415442a38452 0x8b41ca82e2874b 0x37c088439581f6 0x31404440df81ea) (w 0x8b416140898186 0x3240e8829c8187 0xc9c0d4834c818b 0x3341d282e281eb)) (q (w 0x29605281e28223 0x5a41d841a983ce 0x3d401783b0853b 0x6640de40f5853a) (w 0x3a6074833a853b 0xb0e0a1814b06c5 0x6460c781910645 0x3a2041c08300b5)))) (q (q (q (w 0x40416c40e98202 0x1cc0a5829685b3 0xc8e00b82fc80e7 0x64418e819906f5) (w 0x86413941918326 0xc760fd82108327 0x8321d2c141037d 0x814064820d83a2)) (q (w 0x61608f8184840b 0xa4405a800701e1 0x2841008231050e 0xc2c0ba8354816b) (w 0x5c40ba8310850f 0xc4c0b983808523 0x5e418742918522 0x40419d430f86d6))) (q (q (w 0xa4418783708623 0xc340b983588523 0xc3e0b48348861b 0xca2189c109064d) (w 0x974131832f02f2 0xa42183c325060e 0x59a148c25d029a 0xcfc0b9833d005e)) (q (w 0x59e0b582910612 0x59c148c2630675 0x59e0848101060e 0xcc02d80170009) (w 0x20419d400581d2 0xac06d8091000a 0xcd4074810102d6 0x424193810702ce))))) (q (q (q (q (w 0xce00e8346800b 0xe640fb819305b5 0x59e10083888103 0xe6a029c05301e9) (w 0x694165419383f2 0xb2e0d78332834b 0xe5206fc10101bd 0x8b414a43078202)) (q (w 0x68e0d1836c852b 0x312061c1010185 0x42416540c58206 0xcce0d383a48597) (w 0xcea19ec1070669 0x7321acc10104c2 0x97419d436b812a 0xedc15141018202))) (q (q (w 0x6840c3436d8576 0x274056808a86e3 0x1440ed8003022e 0x36c19380170056) (w 0xb6a001c0b9017a 0x8940a2811b05ee 0xc8c0e883470692 0xd4c1a7801d029a)) (q (w 0x92c1238355064e 0xd640028109049a 0xc06e800b0202 0x2f408083590212) (w 0xd4a001c311039a 0xe5c1cc405186b2 0x4040028355057a 0x2760018095069e)))) (q (q (q (w 0x6ec0c581870321 0x98c002824d013a 0x22a04ec31104ae 0x2741a640b981fe) (w 0x45c13180b906a6 0xc048831106b2 0xd54039830a813b 0x16c1918353069e)) (q (w 0x98c1a64073849a 0x37407480d900e6 0xc440808359013a 0x1ce1898003012a) (w 0xd4c019c1410065 0xc4c0398263069a 0xd72039c31106b2 0x21c1808145003a))) (q (q (w 0x2760398311010a 0x5040a5801d05fd 0x1cc1888085013a 0xc1409b82c2813b) (w 0xd6409d809d06fe 0x1cc1888085010e 0x92c12381c6810b 0x27408d8346813b)) (q (w 0x70415c82c5069e 0x234002824d069a 0x21c028808500be 0x7404a831100e6) (w 0x92408083550006 0x41c19a8109064e 0x1609181d48007 0x146180814506b9))))))) (q (q (q (q (q (q (w 0xc4400180cf0679 0x1ce0e882228007 0x2ea042c36d0665 0x75c0e4408781aa) (w 0x2e611880f0813b 0x44a067c0030569 0xbe41a040d58192 0x5c04340c7818e)) (q (w 0x46c101812e810f 0x3760bb813e81b3 0x702002c0970009 0x90c0a4820b023a) (w 0x5040904097848a 0x25c0c78197032a 0x9f41d582a30552 0xa6c14f82a1076e))) (q (q (w 0x16204bc1eb0226 0xb9c13340e9802e 0xc01c80ee81ff 0x25c0f04101845a) (w 0xc05081eb016a 0xea414c82cd045a 0x3b204bc0fb0192 0xd407940b58006)) (q (w 0xc0b3800b00aa 0xa3413880a10462 0x7ec06480c280ab 0x3ce00a82ca81db) (w 0x2e2041c02b0105 0x2e605081670526 0x41e0ff81f506c5 0xb0c17f81410609)))) (q (q (q (w 0x34c04880bc8213 0x34e06482ea8123 0x44e10381fb06c5 0xcea08bc0c905dd) (w 0xafc0c941218206 0x8b41bd41238666 0x8cc1a5412f8466 0xcbc10c832a826f)) (q (w 0x52607d8356827f 0x22a0bbc0a10745 0x8c41a840ab8156 0x61611781848323) (w 0x64e18a81790721 0x65618c819906cd 0x65e1b4821d06ed 0x6661b9821d0715))) (q (q (w 0x85a0ddc18b030d 0x5041ce41d584ba 0x76e012816883af 0x7520f0c27305d9) (w 0x7640e541d584ae 0x19c17e40938126 0x72e0f5823680cf 0x7661c2821d06dd)) (q (w 0x7fe190821d0635 0xe3a0b2c16b02c9 0xc0f0416b8432 0xd3c1aa835303a2) (w 0x31e05980c68417 0x3ba111c02b0615 0xc07840ef8006 0x59e001816681e3))))) (q (q (q (q (w 0x37206cc1b101b1 0xc05c40dd834e 0x31610c80c48173 0x5da08bc207022d) (w 0xc1744177845e 0x3fe00180fe834f 0x71204bc201012d 0x40c13f41b183ee)) (q (w 0x8360fb820c838b 0x5da0c2c1ad0309 0x2c404541778006 0x5160a280d88163) (w 0xbec1c3820306c5 0x8961b58334835b 0xb02117c219069d 0xb540bb417d82fa))) (q (q (w 0x7c09c417784f2 0x8de1178354803f 0x90e1bf81f706f9 0x85a0bbc17701e5) (w 0x394062424584ae 0xd3c19d83530616 0x91e072830a818b 0x1dc19142578676)) (q (w 0x1d4185425d8676 0x91416c42638676 0x6dc122826484ff 0xa4e116835684cb) (w 0x17c015825d00b5 0xcec034832684bb 0x1fe00b807e80d3 0x95c1a78033052d)))) (q (q (q (w 0x33416940338616 0x1fc1a782fd03a2 0xc9c12580330056 0x5c41a44033820a) (w 0x97413140cd829a 0x41419380cd0066 0xd4c122827f0676 0x33601683488067)) (q (w 0x2040b8817f0691 0xce019834f036e 0x994019823103b9 0xd42019c35506a6) (w 0x85a040c34f03fa 0x5fe019810584a6 0xc7a037c06f062d 0x7761bc8241049a))) (q (q (w 0xbf40ee806d062d 0x32c01a803b0336 0xd4c0648189030e 0x14c19d80f5066a) (w 0x14e16f81b3003a 0x32e0c3819d0079 0x3d4017819b8312 0x6d41a3419d82d2)) (q (w 0x67402941b3864e 0xc9c0d7834a80a7 0x5a402981ab005e 0x3d2017c0530356) (w 0xb7c017c02f026a 0x92401781b280a7 0xe32017c05302b6 0xd7a029c10703f2)))))) (q (q (q (q (q (w 0xb7207ac3650432 0x9c405a415b8006 0x41c0298360816b 0x41e01781ca80a7) (w 0x9e4080c2d50201 0x5ae0b58384833b 0xc2a087c0c9021d 0x352035c31700d6)) (q (w 0xbc02540d58206 0x6ae01781c08097 0x1320d7c02f0379 0xbc0df404d805e) (w 0x57e017815e8367 0x4b20b0c02f02c1 0xbc098412d805e 0x13e017804e8263))) (q (q (w 0x9ca0dac02f0671 0xbc13341bd805e 0x70601782f0837f 0xb3a0e5c02f0741) (w 0xbc12741dd805e 0x69e01781a683fb 0xa52120c02f0561 0xbc0044245805e)) (q (w 0x30e01780c28013 0x9ba125c02f0739 0xbc067424d805e 0x3b601780ec819f) (w 0x3fa127c02f05d5 0xbc06940ff805e 0x82e017820a81a7 0x78212ec02f0539)))) (q (q (q (w 0xbc0bf41e1805e 0xce017803282ff 0xcd2017c02f03ad 0x3e005800f0176) (w 0x62205dc2b302bd 0x1ec16b403d807a 0xb2c1c9815a82bf 0x6cc094820e82b7)) (q (w 0x4a60a382b905a2 0x4f609e818d0365 0x72a0a3c23d037d 0x40c069418d876e) (w 0x40e05081a681a7 0x612069c1fb01a5 0x58c1a441858316 0x75e0f1835082c7))) (q (q (w 0x3c211ec1bd04d5 0x9f40fe40f1875e 0x586159816084c7 0xb92132c18f035d) (w 0x8a611481eb037a 0x772133c1410355 0x63411d426b855e 0x5b40b782a6831b)) (q (w 0x26e04d80aa8477 0x80c08d80bb03b9 0xbe0fc802e8157 0x2ee07d822d0319) (w 0x45e06a826d022d 0xdfa090c12103b9 0xb2a028c10900a2 0x4cc1a34109828e))))) (q (q (q (q (w 0x6360fb81c6828f 0x2ea055c21d0155 0x25c07640bb8006 0x71e155820a812f) (w 0x5fa0c6c2190319 0x7d4114420b843e 0x41e0fc810683eb 0x51203cc03b00f1)) (q (w 0xc5a0a2c21d04d6 0xcea114c35704ba 0x80c1a7422d83aa 0x3ec0ce828e84bb) (w 0x9ae01c8374833b 0x132084c2330211 0x63c1b3423384f6 0xcb400a836284db))) (q (q (w 0x9b6136835a84df 0x2c60f180b103cd 0xa4a081c2010205 0x4940044201842a) (w 0x18419d4125825a 0x28407f4061862e 0x9e601c834a84e7 0x3fa020c0410085)) (q (w 0x4c201bc03701f2 0x98c18e4043855e 0x8fc0eb426383f6 0x85c0c381d78462) (w 0x2ea118c201026e 0x2ee061824d0412 0x30e06481fb0479 0xd4c1a880970675)))) (q (q (q (w 0x1f402c41fb86ae 0x34609380d08413 0x59a093c0950415 0x4d41a340c7818e) (w 0x59e11981dc826b 0x59a119c25d068d 0x3ba0b3c207002a 0x93211ec03901f6)) (q (w 0xcea115c18f0456 0x1a41a6406b80d6 0x19e033834c847f 0xcea12ec1d5047d) (w 0x1bc19d427f8192 0xd3403b833a80df 0x5840ee407785fa 0x8c134815482c3))) (q (q (w 0x46c055816102ae 0x13c12080070026 0x4e0158078800f 0x8e0e680950351) (w 0xc9a025c0f10095 0x13e185833b00c6 0x6aa025c0390095 0x1ec074406382e6)) (q (w 0x6b4011805280f7 0x14e00180b68047 0x13204ac0030229 0xc0da404d8006) (w 0x3a600181bc816f 0x702078c003037d 0xc0e541158006 0x55e00181dc82ab)))))))) (q (q (q (q (q (q (q (w 0x9020b9c00303f9 0xc12541a98006 0x6d6001824c8357 0x7820dec003049d) (w 0xc01741bf8006 0x41e0018106805f 0x7d2055c0030155 0xc0a241c18006)) (q (w 0x4260018108828b 0x2ea061c0030185 0xc13140bb8006 0x59e00181668397) (w 0x582087c003021d 0xc11541618006 0x1e001800683bb 0x1ca001c0030095))) (q (q (w 0x80c0a2404b8432 0x51607e80fe80e7 0x94066804f0005 0x754124830f064e) (w 0x29605280a6819b 0x4d41a940a786d6 0x19c032829083c3 0xd52032c2fd0212)) (q (w 0x87410c8163044e 0x19c14981b48213 0x32c0c5819f069a 0xd2c0c48187007a) (w 0x29c1a7810900ca 0x6c005801d064e 0x51c09d80a50272 0x84c0a34065868e)))) (q (q (q (w 0x19404082ab03c6 0x2c09c4065814e 0x27c01c81a680cf 0x29c1a780650406) (w 0xd240bd83548103 0x32e1a7821d0432 0x20609b80810695 0x941ab80fb0005)) (q (w 0xd540b4822d042a 0x20410e82190692 0xd2c053834f013e 0x3ec05a4003826e) (w 0xcec1aa821506ae 0x3c404f81d50416 0x80c0a68349043a 0x4dc053834f00ca))) (q (q (w 0xd5a040c003064e 0x3fc07d80b584aa 0xdc18b8209006a 0xd3406581d50676) (w 0x194101809f0102 0xd2c00580a7069e 0xe0018327026e 0x82409681b90699)) (q (w 0xabc0d380350306 0x46c055815702c2 0x27c0a68349043a 0x29c1a780650406) (w 0xc09b834b0016 0x1ac041834c8103 0x2c04081d500de 0x9402d40818006))))) (q (q (q (q (w 0xc02f800b0102 0xd440c280408103 0x29405180af015a 0x184045834b00ca) (w 0x55c15281d50122 0x194101825d0196 0x29409b80a7069e 0x11c17e832700be)) (q (w 0xc0408327001a 0xcea001c00b00ca 0x75414980ff01f6 0x97417080cb06ae) (w 0x69a006c327008e 0x60410180070092 0x27c0018327001a 0x29c1a780650406))) (q (q (w 0x2dc0128164800f 0x61c01a818b0352 0x3400383490312 0xd3c1018003064e) (w 0x1e04f80a700ca 0xd32020c109069d 0xc02080070336 0x6ec0914007814e)) (q (w 0xd340f4835303a2 0x66c0f181f106aa 0x1c0c882930402 0x194101809f001a) (w 0x1e00180a7069e 0x75c07f80f90459 0xd401d83170342 0x27c006c189030e)))) (q (q (q (w 0x1041a780650406 0x6dc0538003000e 0xd5c1498144808f 0xec1a6831705c2) (w 0x1040c48047006a 0x80c04f8003000e 0xe053834f00ca 0xec07f80fd062d)) (q (w 0xd5c1498189006a 0x194101809f05c2 0x340538041069e 0x194101809f0082) (w 0xf2003c0a7069e 0x1c006c187033e 0x7cc0838350807b 0x134034826106a6))) (q (q (w 0x6240c380350316 0x55c13d803d06ae 0xc1a780650406 0xd340538041064e) (w 0xa4a003c0070336 0x55a003c007007a 0x80c10e811b0086 0x10e10a8148807b)) (q (w 0x8641aa80cd045a 0x22a023c34f043a 0xbf419180a30122 0x36408f814306a2) (w 0xa3c1938249007a 0x9ec00181d50676 0xd2c0238157055e 0x2940038137013e)))))) (q (q (q (q (q (w 0x29c1a780650406 0xf40c18160808f 0x940a683490236 0xe4193807d00ae) (w 0x32c07d80ff006a 0xc5c05a834f0406 0x80c065833b006e 0x11c1a681d5069e)) (q (w 0xc003834b026e 0xe04f80a700ca 0x99c06b811d0009 0xa6415c83a9012a) (w 0x84410780a9000b 0xf60448224806f 0x11e05e809b017d 0x13a024c0870669))) (q (q (w 0x8fc0a681d502fa 0xcd2027c1d5029a 0x3dc1d4401b8036 0xf40ac811880af) (w 0x25401881af027a 0xa6413a82b901be 0x9ac18383828063 0x18600181e6807b)) (q (w 0x70a032c21506ad 0x5dc1a84069856e 0x1f61b5833503e2 0x2061a1819d0721) (w 0x64c18a80e50061 0xc615c80dd033a 0xc241a2817904c9 0x5a4012802d0062)))) (q (q (q (w 0xae4040821b0692 0x56c01682468063 0xee41c0838302d2 0x9dc00a8031067e) (w 0x5403e8039009a 0xcd200ac36b066a 0x55c13d836b01e6 0x5600a8253025e)) (q (w 0xd2c00a804504b9 0x81c112401584be 0x7a00ac347002a 0xdac016c13302a2) (w 0x84200ac015008a 0x262002c141000a 0xb440024015802a 0x1614c805703f2))) (q (q (w 0x54018c00d042d 0x2a40684015808a 0x38c085820d0422 0x30c01cc1d101c2) (w 0x49c06d405781a6 0xd40c4827880fb 0x5ac0bb83768103 0xd82041c21901ea)) (q (w 0x20e04181670206 0x3540e2803906bd 0xa64022826f02ce 0x11a01cc0e905a2) (w 0x6a2023c07d024e 0xd5400a822f03b6 0x1a40d8407d8102 0xdf41ae811b0022))))) (q (q (q (q (w 0xcd412a804706fe 0x45416381df0072 0x6a40138029004a 0x55c13d804d0016) (w 0x38c047818c804b 0xd4c1a7804b0236 0x540088001050a 0x45416380e905b6)) (q (w 0x1340d480270052 0x20c1a3815704f6 0x1f41a482f5004a 0x2041aa8253002a) (w 0x9ec033804c8003 0xd5400a822f02ae 0x8c41ab80010102 0x402280308003))) (q (q (w 0x4611a82168003 0x3ec13c8237019d 0x411a812f002a 0x90a000c0450062) (w 0xd5412a82530416 0x441ab80150002 0x4ac0f040018676 0x11411f80008023)) (q (w 0x8f2013c0b5004b 0x13c17a80f104e2 0xd2c00a8001004e 0xd3c0fb80108003) (w 0x9409b80010466 0x1140cd4001802a 0x619d80250002 0x3ec0e0401184b2)))) (q (q (q (w 0x960a08352802b 0x63c08082bb0365 0xd1c012806501f6 0xd341a580110002) (w 0x3ec04283508023 0xd5c00381e70316 0x9640c3800d06a6 0xd1c0088001008a)) (q (w 0x6f2008c34d000f 0x9607482d1006e 0x504199811b0249 0x4e2013c16f02da) (w 0xdc2014c13302a6 0x82018c1890076 0x2fc19a40218166 0xe60598336806f))) (q (q (w 0xcd200bc0170669 0x1fc19a401d803a 0x7e059801e808b 0xb2023c07b0669) (w 0x13c1a4402d8166 0xc02480768097 0xcb40768330809b 0x19e00181e480cb)) (q (w 0xd3201dc03b008d 0x442023c0990066 0xd3417e833b0296 0xd4c030835106ae) (w 0x4e400d825103aa 0x7411f401b808e 0x85a00dc01b03aa 0x6e00d825504b6))))))) (q (q (q (q (q (q (w 0x1a60ea8001064d 0x964034407784b6 0x15a00dc01d0036 0xcc194401d81da) (w 0xc9409f806504aa 0x15e00d81d50002 0xb441c6801d0709 0x31200ec03901d2)) (q (w 0xd40814065850e 0x17203dc39f00d3 0x64063405d80d2 0x5ac00e40198016) (w 0x754032401d871e 0x174015807b0692 0x8c4030822d003a 0x641aa80570036))) (q (q (w 0xe40ea80f1051a 0x8c4116801d00ae 0xbd200ec01b00c2 0x15c00e805d829a) (w 0xd540ba81c6803b 0xd4139810d0446 0x8c401c805b00b2 0x13c17a804b00be)) (q (w 0x4193822d06a2 0x18400e81d50036 0x3c414683510032 0x8c401c804f05ea) (w 0x4030801d064e 0xd3200cc1d50036 0x64095817f026a 0x51a00cc1050132)))) (q (q (q (w 0x6200ec01f029e 0x340fd401f842a 0x18400d81d5069a 0x6c0ea81fa801b) (w 0x7c1a880a1007a 0x34116801b0192 0x36193835300c2 0x7200fc1fb0699)) (q (w 0x974006801b0256 0x6c016801904b6 0x75400f400d8052 0x3412c80188037) (w 0xcea006c01904b6 0xc9c0ea800d0022 0x9b400981948023 0x9c1a74013861a))) (q (q (w 0x6d4009835703ba 0xabc07482b90356 0x57c0ca401382ae 0xd9c05d801704da) (w 0x44006814100a2 0x660158044802f 0x8ec0e9828101cd 0xbc0e58063004a)) (q (w 0x34c06b81290282 0x7606480e90186 0xca00fc14d0021 0x541ab40258132) (w 0xd2411680170026 0x85400681ad0402 0x4e008801f004a 0x4440ff803b0605))))) (q (q (q (q (w 0xd7c0f58141048a 0x4c10e81d90332 0x8541a4822d001a 0x184008801f004a) (w 0x3ec0c780848023 0x7640cc819706be 0x1840088013043a 0x8541a4822d001a)) (q (w 0x46112801f004a 0x72009c00d068d 0x44c0ea81210756 0x5740044015801a) (w 0xeac13381a502de 0x7bc08b82a103da 0x68c00280fb05c6 0x5410e8199012e))) (q (q (w 0x324009814104a2 0xcc10f8201045a 0x44089801f0692 0x2604c8005801a) (w 0x6a009c0930161 0x14004801304a2 0x161a683530022 0x96c000400980ee)) (q (w 0x1417082168003 0xda008c00504b6 0x4c40c6800b011a 0xd2c1a8811b023e) (w 0xd4c1aa8347069e 0xab416480030492 0x6b4030828302e6 0x1740088009001a)))) (q (q (q (w 0x26002825b0012 0xd4c06580ed0169 0x140ea80090676 0x16002825b0132) (w 0x75411f8001064d 0x8141a74001800a 0x23403381cd03d2 0xa2c02a805306a2)) (q (w 0x4dc0b980f104fa 0xbcc13f80790016 0xcec02f802b0032 0x34011835303aa) (w 0x14025821b0002 0xa6408782248013 0xd5c07481c701f6 0xa1c12b82550526))) (q (q (w 0x8c1a9833b0012 0x11c02583550436 0x260ea8005001a 0x19c1db81e90471) (w 0xa4c1ab835102aa 0xfc00582e10172 0xbcc13f80f9006a 0x1ac18b8019074e)) (q (w 0xd4c19d805f0012 0x12c1aa821b0046 0x140068001008e 0x8941a7400983aa) (w 0x2c010813700e6 0x88c18b82f300f2 0xbf4038806d0616 0x461a3804b00be)))))) (q (q (q (q (w 0xa2416a804301dd 0xd4005808d00a6 0xe9c179827f01b6 0xcec075802b0032) (w 0x1d412d834c8017 0x24100800b0616 0x3401180010022 0x75419d805f06a6)) (q (w 0x1c1934001800a 0x75419d800d047e 0x3c06c4005869a 0x6f417e80c10286) (w 0x1402680490492 0x94c156835701f6 0x80c1aa820102e6 0x8941a7820b0082))) (q (q (w 0x75419d80030002 0xe1a6800d068e 0x82c1aa82150061 0x8a2003c005069a) (w 0xae4111807900de 0x6fc07480e504ae 0x73c149821b02e2 0x2740e4825306aa)) (q (w 0x140a68349000e 0xcec0008003040e 0xd34006834703aa 0xd5412c80008007) (w 0x882003c34d0416 0x89410380e905b6 0x73c0018137068e 0xd340b8800d0392)))) (w 0x1c04e83550436 0x140a683490002 0x104be 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2400950 : (runProg 5 (evenMask 217) (s2400950,get4 s2400950 0) p2400950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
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
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h29 h57 h95 h97 h105 h113 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u91 := (R u97 (R Z4037 u27 27) 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u121 := (R u97 (R Z4098 u57 57) 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u122 := (R (R (R u121 (R (R Z2959 u105 105) u113 113) 121) u123 123) u125 125)
  have u89 := (R (R (R u121 (R (R Z2964 u105 105) u113 113) 121) u123 123) u125 125)
  have u58 := (R u122 Z2965 122)
  have u25 := (R u89 Z1235 89)
  have u90 := (R u121 (R u91 (R u89 Z1265 89) 91) 121)
  have good : Claims4 f s2400950 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u63 Z2821 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z809,Z3495,Z809,Z809⟩,⟨(R u63 (R u29 Z1557 29) 63),Z3909,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2276,Z4139,Z2276,Z2276⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z3092 u58 58) u64 64),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u29 Z1038 29),Z3618,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R Z1874 u33 33),Z3955,(R Z1874 u33 33),(R Z1874 u33 33)⟩,(R (R Z2381 u102 102) u106 106)⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u93 93),(R u63 Z3239 63),(R (R (R Z670 u69 69) u73 73) u93 93),(R (R (R Z670 u69 69) u73 73) u93 93)⟩,⟨Z1182,Z3763,Z1182,Z1182⟩,⟨Z2019,Z4075,Z2019,Z2019⟩,(R Z2460 u64 64)⟩,⟨⟨Z780,(R u128 (R u127 Z3299 127) 128),Z780,Z780⟩,⟨Z1407,Z3866,Z1407,Z1407⟩,⟨Z2196,Z4109,Z2196,Z2196⟩,Z2724⟩⟩,⟨⟨⟨(R u1 Z207 1),Z2875,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3538,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z3925,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),Z4156,(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125)⟩⟩,⟨⟨Z530,(R u63 Z3126 63),Z530,Z530⟩,⟨(R u18 Z1094 18),Z3661,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u34 Z1922 34),Z3972,(R u34 Z1922 34),(R u34 Z1922 34)⟩,(R u63 Z2392 63)⟩,⟨⟨Z735,(R u63 Z3244 63),Z735,Z735⟩,⟨Z1191,Z3789,Z1191,Z1191⟩,⟨Z2028,(R u97 Z4082 97),Z2028,Z2028⟩,(R (R (R (R Z2641 u99 99) u113 113) u119 119) u123 123)⟩,⟨⟨Z787,Z3327,Z787,Z787⟩,⟨(R u91 Z1426 91),Z3875,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),Z4114,(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123)⟩,Z2753⟩⟩,⟨⟨⟨Z315,(R Z2884 u64 64),Z315,Z315⟩,⟨(R u91 Z948 91),Z3589,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1629 u64 64),Z3931,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2333,Z4167,Z2333,Z2333⟩⟩,⟨⟨Z588,(R u63 (R u29 Z3139 29) 63),Z588,Z588⟩,⟨(R u82 Z1109 82),Z3706,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1984,Z3980,Z1984,Z1984⟩,(R u63 Z2399 63)⟩,⟨⟨Z755,(R u128 (R u127 Z3291 127) 128),Z755,Z755⟩,⟨Z1213,Z3826,Z1213,Z1213⟩,⟨Z2047,(R u97 Z4094 97),Z2047,Z2047⟩,Z2652⟩,⟨⟨Z794,Z3339,Z794,Z794⟩,⟨(R u29 Z1471 29),Z3883,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2229,Z4122,Z2229,Z2229⟩,Z2781⟩⟩,⟨⟨⟨Z335,(R u63 Z3023 63),Z335,Z335⟩,⟨(R u82 Z1000 82),Z3614,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3949,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,Z2345⟩,⟨⟨(R u29 Z634 29),(R (R Z3199 u58 58) u64 64),(R u29 Z634 29),(R u29 Z634 29)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3758,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),Z4030,(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119)⟩,Z2453⟩,⟨⟨(R (R Z774 u95 95) u111 111),(R u128 (R u127 Z3295 127) 128),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u91 Z1375 91),Z3854,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u34 Z2135 34),Z4103,(R u34 Z2135 34),(R u34 Z2135 34)⟩,Z2682⟩,⟨⟨Z804,Z3462,Z804,Z804⟩,⟨(R u29 Z1503 29),Z3900,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2242,Z4128,Z2242,Z2242⟩,(R u63 Z2814 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R u63 Z2823 63),(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨Z810,Z3496,Z810,Z810⟩,⟨(R u63 Z1562 63),Z3912,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2294,Z4140,Z2294,Z2294⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z3093 u58 58) u64 64),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1053,Z3632,Z1053,Z1053⟩,⟨(R Z1877 u33 33),Z3960,(R Z1877 u33 33),(R Z1877 u33 33)⟩,(R u63 Z2385 63)⟩,⟨⟨Z721,(R u63 Z3241 63),Z721,Z721⟩,⟨Z1184,Z3774,Z1184,Z1184⟩,⟨Z2020,Z4077,Z2020,Z2020⟩,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u57 57)⟩,⟨⟨Z783,(R u128 (R u127 Z3300 127) 128),Z783,Z783⟩,⟨Z1412,Z3868,Z1412,Z1412⟩,⟨(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),Z4110,(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123)⟩,(R (R (R (R Z2747 u101 101) u113 113) u119 119) u125 125)⟩⟩,⟨⟨⟨Z300,(R Z2880 u64 64),Z300,Z300⟩,⟨(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u90 90) u114 114),Z3540,(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u90 90) u114 114),(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u90 90) u114 114)⟩,⟨Z1617,(R u97 Z3927 97),Z1617,Z1617⟩,⟨Z2329,Z4157,Z2329,Z2329⟩⟩,⟨⟨(R u91 Z544 91),(R u63 Z3127 63),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u82 Z1103 82),Z3680,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1958,Z3975,Z1958,Z1958⟩,(R u63 Z2394 63)⟩,⟨⟨Z747,(R u63 Z3245 63),Z747,Z747⟩,⟨Z1192,Z3800,Z1192,Z1192⟩,⟨Z2031,(R u97 Z4084 97),Z2031,Z2031⟩,(R (R (R Z2644 u99 99) u113 113) u123 123)⟩,⟨⟨Z789,Z3328,Z789,Z789⟩,⟨(R u91 Z1430 91),Z3880,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2223,Z4115,Z2223,Z2223⟩,Z2755⟩⟩,⟨⟨⟨Z318,(R u128 Z2899 128),Z318,Z318⟩,⟨(R u91 Z952 91),Z3591,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1630 u64 64),Z3938,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2339⟩,⟨⟨Z616,(R u63 (R u29 Z3140 29) 63),Z616,Z616⟩,⟨Z1129,Z3722,Z1129,Z1129⟩,⟨(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),Z4019,(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119)⟩,(R u63 Z2401 63)⟩,⟨⟨Z761,(R u128 (R u127 Z3292 127) 128),Z761,Z761⟩,⟨Z1214,Z3829,Z1214,Z1214⟩,⟨(R (R Z2063 u100 100) u102 102),(R u97 Z4096 97),(R (R Z2063 u100 100) u102 102),(R (R Z2063 u100 100) u102 102)⟩,Z2654⟩,⟨⟨Z795,Z3341,Z795,Z795⟩,⟨(R u29 (R Z1473 u25 25) 29),Z3884,(R u29 (R Z1473 u25 25) 29),(R u29 (R Z1473 u25 25) 29)⟩,⟨Z2230,Z4123,Z2230,Z2230⟩,(R (R Z2805 u102 102) u114 114)⟩⟩,⟨⟨⟨Z336,(R u63 Z3024 63),Z336,Z336⟩,⟨(R u82 Z1007 82),Z3615,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1763,Z3950,Z1763,Z1763⟩,Z2358⟩,⟨⟨Z648,(R Z3201 u64 64),Z648,Z648⟩,⟨(R (R Z1179 u95 95) u119 119),Z3759,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z2011,(R u97 Z4066 97),Z2011,Z2011⟩,(R Z2456 u64 64)⟩,⟨⟨(R (R Z775 u95 95) u111 111),(R u128 (R u127 Z3296 127) 128),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),Z3858,(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩,⟨Z2170,Z4104,Z2170,Z2170⟩,(R (R Z2694 u100 100) u114 114)⟩,⟨⟨Z805,Z3465,Z805,Z805⟩,⟨(R u29 Z1504 29),Z3903,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2255,Z4132,Z2255,Z2255⟩,(R u63 Z2815 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R u63 Z2824 63),(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z811,Z3500,Z811,Z811⟩,⟨(R u63 Z1563 63),Z3914,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2300,Z4153,Z2300,Z2300⟩⟩,⟨⟨Z512,(R Z3096 u64 64),Z512,Z512⟩,⟨(R (R (R Z1070 u69 69) u81 81) u93 93),Z3639,(R (R (R Z1070 u69 69) u81 81) u93 93),(R (R (R Z1070 u69 69) u81 81) u93 93)⟩,⟨(R u34 Z1910 34),Z3966,(R u34 Z1910 34),(R u34 Z1910 34)⟩,(R u63 Z2388 63)⟩,⟨⟨Z724,(R u63 Z3242 63),Z724,Z724⟩,⟨Z1187,Z3784,Z1187,Z1187⟩,⟨Z2021,Z4078,Z2021,Z2021⟩,Z2615⟩,⟨⟨Z785,(R u128 Z3316 128),Z785,Z785⟩,⟨Z1413,Z3873,Z1413,Z1413⟩,⟨(R (R (R Z2219 u105 105) u111 111) u123 123),Z4112,(R (R (R Z2219 u105 105) u111 111) u123 123),(R (R (R Z2219 u105 105) u111 111) u123 123)⟩,(R (R (R Z2749 u101 101) u113 113) u119 119)⟩⟩,⟨⟨⟨Z309,(R Z2881 u64 64),Z309,Z309⟩,⟨Z917,Z3543,Z917,Z917⟩,⟨Z1618,Z3928,Z1618,Z1618⟩,⟨Z2331,Z4158,Z2331,Z2331⟩⟩,⟨⟨(R u91 Z548 91),(R u63 (R u29 Z3128 29) 63),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u82 Z1107 82),Z3684,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1979,Z3977,Z1979,Z1979⟩,(R u63 Z2396 63)⟩,⟨⟨Z748,(R u63 Z3246 63),Z748,Z748⟩,⟨Z1202,Z3801,Z1202,Z1202⟩,⟨Z2045,(R u97 Z4086 97),Z2045,Z2045⟩,(R (R (R (R Z2646 u99 99) u113 113) u119 119) u123 123)⟩,⟨⟨Z791,Z3335,Z791,Z791⟩,⟨(R u29 (R Z1469 u25 25) 29),Z3881,(R u29 (R Z1469 u25 25) 29),(R u29 (R Z1469 u25 25) 29)⟩,⟨Z2224,Z4118,Z2224,Z2224⟩,Z2767⟩⟩,⟨⟨⟨Z320,(R u122 (R u121 Z2992 121) 122),Z320,Z320⟩,⟨(R u91 Z961 91),Z3596,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1631 u64 64),Z3939,(R Z1631 u64 64),(R Z1631 u64 64)⟩,Z2341⟩,⟨⟨Z618,Z3177,Z618,Z618⟩,⟨Z1153,Z3739,Z1153,Z1153⟩,⟨(R (R (R Z2006 u99 99) u101 101) u111 111),(R u97 Z4021 97),(R (R (R Z2006 u99 99) u101 101) u111 111),(R (R (R Z2006 u99 99) u101 101) u111 111)⟩,(R u63 Z2402 63)⟩,⟨⟨(R Z771 u95 95),(R u128 (R u127 Z3293 127) 128),(R Z771 u95 95),(R Z771 u95 95)⟩,⟨Z1218,Z3830,Z1218,Z1218⟩,⟨(R (R Z2089 u33 33) u57 57),(R u97 Z4100 97),(R (R Z2089 u33 33) u57 57),(R (R Z2089 u33 33) u57 57)⟩,(R Z2671 u50 50)⟩,⟨⟨Z796,Z3432,Z796,Z796⟩,⟨(R u29 Z1501 29),Z3885,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2233,Z4124,Z2233,Z2233⟩,(R u63 Z2808 63)⟩⟩,⟨⟨⟨Z346,(R u63 Z3035 63),Z346,Z346⟩,⟨Z1021,Z3616,Z1021,Z1021⟩,⟨(R u34 Z1813 34),Z3951,(R u34 Z1813 34),(R u34 Z1813 34)⟩,Z2359⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u93 93),(R u128 (R u122 Z3214 122) 128),(R (R (R Z665 u69 69) u73 73) u93 93),(R (R (R Z665 u69 69) u73 73) u93 93)⟩,⟨(R (R Z1180 u95 95) u119 119),Z3760,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z2013,Z4068,Z2013,Z2013⟩,(R Z2458 u64 64)⟩,⟨⟨(R (R Z776 u95 95) u111 111),(R u128 (R u127 Z3297 127) 128),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1394,Z3860,Z1394,Z1394⟩,⟨Z2178,Z4105,Z2178,Z2178⟩,(R (R Z2699 u100 100) u114 114)⟩,⟨⟨Z807,Z3467,Z807,Z807⟩,⟨(R u29 Z1510 29),(R u97 Z3905 97),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2256,Z4135,Z2256,Z2256⟩,(R u63 Z2817 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),(R u63 Z2826 63),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z813,Z3536,Z813,Z813⟩,⟨(R u63 (R u29 Z1568 29) 63),Z3919,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),Z4154,(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125)⟩⟩,⟨⟨Z525,(R u128 (R u122 Z3109 122) 128),Z525,Z525⟩,⟨(R (R (R Z1075 u69 69) u81 81) u93 93),Z3641,(R (R (R Z1075 u69 69) u81 81) u93 93),(R (R (R Z1075 u69 69) u81 81) u93 93)⟩,⟨(R u34 Z1917 34),(R u97 Z3968 97),(R u34 Z1917 34),(R u34 Z1917 34)⟩,(R u63 Z2390 63)⟩,⟨⟨Z726,(R u63 Z3243 63),Z726,Z726⟩,⟨Z1190,Z3787,Z1190,Z1190⟩,⟨Z2025,(R u97 Z4080 97),Z2025,Z2025⟩,Z2619⟩,⟨⟨Z786,Z3319,Z786,Z786⟩,⟨(R Z1418 u27 27),Z3874,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R (R Z2221 u99 99) u111 111) u123 123),Z4113,(R (R (R Z2221 u99 99) u111 111) u123 123),(R (R (R Z2221 u99 99) u111 111) u123 123)⟩,(R (R (R (R Z2752 u101 101) u113 113) u119 119) u125 125)⟩⟩,⟨⟨⟨Z310,(R Z2883 u64 64),Z310,Z310⟩,⟨(R (R Z938 u17 17) u27 27),Z3587,(R (R Z938 u17 17) u27 27),(R (R Z938 u17 17) u27 27)⟩,⟨(R Z1628 u64 64),Z3929,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2332,Z4160,Z2332,Z2332⟩⟩,⟨⟨(R u91 Z557 91),(R u63 Z3138 63),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u82 Z1108 82),Z3686,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1983,Z3979,Z1983,Z1983⟩,(R u63 Z2398 63)⟩,⟨⟨Z749,(R (R u63 Z3247 63) u64 64),Z749,Z749⟩,⟨Z1210,Z3813,Z1210,Z1210⟩,⟨Z2046,(R u97 Z4092 97),Z2046,Z2046⟩,Z2647⟩,⟨⟨Z793,Z3337,Z793,Z793⟩,⟨(R u29 (R Z1470 u25 25) 29),Z3882,(R u29 (R Z1470 u25 25) 29),(R u29 (R Z1470 u25 25) 29)⟩,⟨Z2228,Z4119,Z2228,Z2228⟩,(R Z2778 u50 50)⟩⟩,⟨⟨⟨Z334,(R u122 (R (R (R Z3017 u90 90) u106 106) u114 114) 122),Z334,Z334⟩,⟨(R u18 Z985 18),Z3613,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z1653 u95 95),(R u97 Z3948 97),(R Z1653 u95 95),(R Z1653 u95 95)⟩,Z2343⟩,⟨⟨(R u29 Z628 29),(R (R Z3198 u58 58) u64 64),(R u29 Z628 29),(R u29 Z628 29)⟩,⟨Z1154,Z3756,Z1154,Z1154⟩,⟨(R (R (R Z2008 u101 101) u111 111) u119 119),Z4028,(R (R (R Z2008 u101 101) u111 111) u119 119),(R (R (R Z2008 u101 101) u111 111) u119 119)⟩,Z2435⟩,⟨⟨(R (R Z773 u95 95) u111 111),(R u128 (R u127 Z3294 127) 128),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u18 Z1299 18),Z3831,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u34 Z2119 34),(R u97 Z4102 97),(R u34 Z2119 34),(R u34 Z2119 34)⟩,Z2678⟩,⟨⟨Z797,Z3460,Z797,Z797⟩,⟨(R u29 Z1502 29),Z3886,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2240,Z4127,Z2240,Z2240⟩,(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3071,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1023,Z3617,Z1023,Z1023⟩,⟨Z1866,Z3952,Z1866,Z1866⟩,Z2365⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u93 93),(R u122 Z3220 122),(R (R (R Z669 u69 69) u73 73) u93 93),(R (R (R Z669 u69 69) u73 73) u93 93)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3762,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z2016,Z4070,Z2016,Z2016⟩,(R Z2459 u64 64)⟩,⟨⟨Z777,(R u128 (R u127 Z3298 127) 128),Z777,Z777⟩,⟨Z1406,Z3861,Z1406,Z1406⟩,⟨Z2195,Z4108,Z2195,Z2195⟩,Z2700⟩,⟨⟨Z808,Z3491,Z808,Z808⟩,⟨Z1540,Z3906,Z1540,Z1540⟩,⟨(R (R Z2275 u100 100) u106 106),Z4137,(R (R Z2275 u100 100) u106 106),(R (R Z2275 u100 100) u106 106)⟩,(R u63 Z2820 63)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2400950 ok2400950)
