import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s2536394 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 123159664394326) (lf 141838208024582) (lf 141838208024582)) (lf 123705863954577) (lf 7315496973) (lf 647215)) (node (lf 43432789794827) (lf 8707709976289488486540) (lf 133605361377491) (lf 2072801)) (node (lf 117108525703317) (lf 9002857885867424759956) (lf 9150593986187843141784) (lf 3162439)) (node (lf 120409073868947) (lf 869298094524989600) (lf 16242262243) (lf 85772107743256))) (node (node (node (lf 11208351879) (lf 131956831289446) (lf 11208351879) (lf 11208351879)) (lf 95668787273862) (lf 5436465167) (lf 16174948529)) (node (lf 96217938911367) (lf 62126769446959) (lf 16443416787) (lf 3449251)) (node (lf 963857191877664914) (lf 33539064422427) (lf 1810525) (lf 3539291)) (node (lf 103914386137229) (lf 118210990497927) (lf 13282160193960348811304) (lf 138548935098396))) (node (node (lf 5033271307) (lf 15637881001) (lf 62128917192781) (lf 68727597867123)) (node (lf 114908697043081) (lf 132503030849681) (lf 118211661586583) (lf 3490079)) (node (lf 119309428007049) (lf 68723570860061) (lf 123709890977949) (lf 3285391)) (node (lf 720663361889681550) (lf 15638012103) (lf 130307900137643) (lf 1523770))) (node (node (lf 13624500363) (lf 3020251149) (lf 123709085524113) (lf 16712114393)) (node (lf 5570453523) (lf 3825639475) (lf 103972048106303450790821912) (lf 3391803)) (node (lf 50029859659787) (lf 106115557073053) (lf 1843297) (lf 3441021)) (node (lf 35736342732825) (lf 129206509478091) (lf 139104127639757) (lf 131953878499386)))) (node (node (node (node (lf 9799024774) (lf 123159932829786) (lf 9799024774) (lf 9799024774)) (lf 106113677861009) (lf 15906480331) (lf 7584194609)) (node (lf 87420906365067) (lf 3154468879) (lf 981902380739747986) (lf 2040001)) (node (lf 17044108140551) (lf 35737953443865) (lf 12765561280206010400794) (lf 3342667)) (node (lf 8043618172539944263826) (lf 1745097) (lf 128108608643239) (lf 117657945423896))) (node (node (node (lf 13356032135) (lf 136355146301546) (lf 13356032135) (lf 13356032135)) (lf 3825606697) (lf 114912858300559) (lf 1666395641519816786)) (node (lf 6420178585566483398790) (lf 35737416572945) (lf 14564368533) (lf 3211529)) (node (lf 1253401) (lf 1414162721943142426) (lf 53332555816989) (lf 3408225)) (node (lf 6936696433977169445004) (lf 127008023044231) (lf 136904835915977) (lf 119857371365406))) (node (node (lf 2885902347) (lf 102816082665643) (lf 123709085573325) (lf 136905641320629)) (node (lf 6493974569610265067656) (lf 8855301943827497320616) (lf 118761685827734) (lf 3227941)) (node (lf 7969822186296669536392) (lf 68723570810909) (lf 121510733389981) (lf 3252619)) (node (lf 87421510402190) (lf 15638143177) (lf 1062978719843958954) (lf 1785946))) (node (node (lf 42333143965709) (lf 4094009357) (lf 1728595) (lf 1711436585663037532)) (node (lf 10403111059) (lf 7852204085) (lf 123709622509769) (lf 3350935)) (node (lf 102815008792731) (lf 9298023808194401697964) (lf 1585320401054597152) (lf 83572547584016)) (node (lf 35736342700049) (lf 129207314800843) (lf 1135039063399415980) (lf 123158187999296)))) (node (node (node (node (lf 1543626759) (lf 136354072559706) (lf 1543626759) (lf 1543626759)) (lf 8265006124671490523280) (lf 14027432077) (lf 62129722499121)) (node (lf 96216999387271) (lf 96768768688294) (lf 1744981) (lf 1135043461647171776)) (node (lf 87421443301523) (lf 11511056563710483300376) (lf 121510733439179) (lf 3359063)) (node (lf 1286173) (lf 47834058006599) (lf 127558852821158) (lf 136349643374616))) (node (node (lf 84122371432583) (lf 7046766601) (lf 114363102478478) (lf 134706483716307)) (node (lf 82209907429036952849072140) (lf 106114751783085) (lf 1761367) (lf 3424537)) (node (lf 84628054252200188107210760) (lf 103366643826842) (lf 68725718605853) (lf 3539297)) (node (lf 8117414155484147122316) (lf 1646665) (lf 1925227) (lf 131951999451166))) (node (node (lf 10403029131) (lf 102816082649227) (lf 132505178595529) (lf 1135041812513849524)) (node (lf 7674638256168252850312) (lf 1378133375302656018) (lf 66526963769431) (lf 3244331)) (node (lf 17044376608787) (lf 106115557187757) (lf 123709890863261) (lf 3449251)) (node (lf 35736342749213) (lf 1663051) (lf 68727060930667) (lf 1966192))) (node (node (lf 112711552966797) (lf 12684992683) (lf 12470404365078758055954) (lf 16980549869)) (node (lf 14161240211) (lf 12685058227) (lf 119311441666201) (lf 3506497)) (node (lf 102814874558603) (lf 1581121) (lf 15101272273) (lf 1179664)) (node (lf 88521357631641) (lf 981897982156300426) (lf 925799) (lf 136352327729216)))) (node (node (node (node (lf 10134560903) (lf 131956428636256) (lf 10134560903) (lf 10134560903)) (lf 1482925) (lf 8707854109071898132620) (lf 132507057660081)) (node (lf 113811198713999) (lf 1450033) (lf 5973385237) (lf 3285391)) (node (lf 118207768879239) (lf 1116998273120764056) (lf 120960977617098) (lf 3211609)) (node (lf 103914386186389) (lf 118211393167559) (lf 1908841) (lf 105563585773596))) (node (node (lf 900812294115631238) (lf 15637749927) (lf 53331750412365) (lf 134156727894194)) (node (lf 97316511015053) (lf 97318524493969) (lf 1540278906820018198) (lf 3522845)) (node (lf 119307817394327) (lf 35738222026805) (lf 105181121531399715324264476) (lf 3342697)) (node (lf 1288047087694594070) (lf 7047094345) (lf 7181262891) (lf 105564793733166))) (node (node (lf 11476787339) (lf 837765199746654346) (lf 132505178595473) (lf 1693419988130267224)) (node (lf 5570207763) (lf 133602810945683) (lf 53332287332377) (lf 3162419)) (node (lf 50031738724379) (lf 103916399599773) (lf 9298167940976811344028) (lf 3219847)) (node (lf 53328528793625) (lf 50033081278475) (lf 13429734148749316948012) (lf 119859250413626))) (node (node (lf 17043571204107) (lf 15906250925) (lf 118211795902611) (lf 139104664395965)) (node (lf 10182981059645284720658) (lf 12416622741) (lf 136903762026649) (lf 3195205)) (node (lf 120407194820755) (lf 1441187618644951072) (lf 194620672491619) (lf 123154966773776)) (node (lf 88521357598865) (lf 6241755211) (lf 876623) (lf 126457662455886))))) (node (node (node (node (node (lf 1138823) (lf 126458199326806) (lf 1138823) (lf 1138823)) (lf 88521223381137) (lf 100344827939109294114947084) (lf 1974385)) (node (lf 25840603750407) (lf 1433647) (lf 120410953375891) (lf 2072769)) (node (lf 954862087519248530) (lf 1515577) (lf 9150593986187708924056) (lf 3342663)) (node (lf 120409073868939) (lf 630857) (lf 1892455) (lf 86871619387416))) (node (node (node (lf 13355835527) (lf 136354877866086) (lf 13355835527) (lf 13355835527)) (lf 126455112851590) (lf 5302214727) (lf 1085497268139327664)) (node (lf 113810124955783) (lf 62125695688721) (lf 14295916693) (lf 3514795)) (node (lf 963853893275631750) (lf 1414163272303001642) (lf 53332555817045) (lf 3277149)) (node (lf 121506572181645) (lf 127008023109831) (lf 136905372803303) (lf 1294366))) (node (node (lf 1812062219) (lf 15637749897) (lf 62128917192777) (lf 68727597867093)) (node (lf 114910844559501) (lf 106114751766673) (lf 118761685926086) (lf 3522847)) (node (lf 6789122479188201341064) (lf 68723839311925) (lf 139103053766869) (lf 3359091)) (node (lf 87971601793174) (lf 13490512009) (lf 129207851638955) (lf 1572928))) (node (node (lf 15944059559947) (lf 4094042157) (lf 132505178546321) (lf 16712016089)) (node (lf 10134659219) (lf 7852171315) (lf 123709622509781) (lf 3506491)) (node (lf 50031738740763) (lf 139101174472861) (lf 1585320401323098192) (lf 3506557)) (node (lf 35736342732817) (lf 113813212455051) (lf 139104127639725) (lf 136351925076026)))) (node (node (node (node (lf 1105927) (lf 126458467762266) (lf 1105927) (lf 1105927)) (lf 123705863905425) (lf 13758980237) (lf 7584161873)) (node (lf 96216999387275) (lf 11142049619144025096206) (lf 1089988771796639890) (lf 1974497)) (node (lf 47830836387863) (lf 66524816023593) (lf 1558296054712647706) (lf 3391821)) (node (lf 8043618172539944263818) (lf 1745101) (lf 128108608413863) (lf 123155503644696))) (node (node (node (lf 22541666230281) (lf 133057014022256) (lf 22541666230281) (lf 22541666230281)) (lf 3288670217) (lf 114912858267791) (lf 1666395641519816754)) (node (lf 7600770206283894702214) (lf 62126769446953) (lf 16443482325) (lf 3522833)) (node (lf 48932092846101) (lf 103916399583387) (lf 68725718605909) (lf 3440993)) (node (lf 8117288054694580748428) (lf 963883583378350214) (lf 136904835915945) (lf 123155906297886))) (node (node (lf 5033385995) (lf 96218878664843) (lf 132505178595533) (lf 139104664576213)) (node (lf 7674566190327676371080) (lf 8855301943827363070096) (lf 118211594469526) (lf 3260709)) (node (lf 7969822190145161576584) (lf 68723570745373) (lf 139103053766813) (lf 3375481)) (node (lf 1318945) (lf 14564270217) (lf 129758144315562) (lf 1835104))) (node (node (lf 86321394720907) (lf 7315365933) (lf 50033618231379) (lf 1711436585663037500)) (node (lf 12013723795) (lf 4094074901) (lf 136904298930391) (lf 3375425)) (node (lf 120407194837147) (lf 9298023808194401697948) (lf 12986944727638820388896) (lf 85771570872336)) (node (lf 53328528744465) (lf 120410416439435) (lf 1135037413930401964) (lf 126456722931776)))) (node (node (node (node (lf 2617434119) (lf 138553095848026) (lf 2617434119) (lf 2617434119)) (lf 160532187676712) (lf 15906611405) (lf 16175177961)) (node (lf 113809185431687) (lf 96768768688270) (lf 5973385299) (lf 3162371)) (node (lf 118207768879251) (lf 106115288703129) (lf 121510733439131) (lf 3408215)) (node (lf 85837127663781805736280084) (lf 56629748359175) (lf 1044962122311188646) (lf 86871887822876))) (node (node (lf 92919001391241) (lf 11879653543) (lf 114363102445710) (lf 134706483585203)) (node (lf 82209907429036952849072136) (lf 97318524526737) (lf 1540279456911474758) (lf 3522841)) (node (lf 84122774184073) (lf 103366643761306) (lf 68725987057749) (lf 3309923)) (node (lf 8117414157133615890572) (lf 7047028807) (lf 7315742795) (lf 136350046027806))) (node (node (lf 11476770955) (lf 129205167055019) (lf 114912858284177) (lf 1135043461982617780)) (node (lf 7674638256168252833928) (lf 1378164161628233746) (lf 53332287348761) (lf 3326251)) (node (lf 17044376608779) (lf 106115557187741) (lf 139103053717661) (lf 3506553)) (node (lf 53328528793629) (lf 50033081294923) (lf 68727060930637) (lf 1982578))) (node (node (lf 918828891648401546) (lf 15906218155) (lf 12470512453668838203410) (lf 16980549853)) (node (lf 14161436819) (lf 12148170901) (lf 136903762043033) (lf 3522881)) (node (lf 120407060603019) (lf 1441187618913452080) (lf 15101206689) (lf 102264245534736)) (node (lf 88521357631633) (lf 1053962173263995018) (lf 925775) (lf 138551351017536)))) (node (node (node (node (lf 11208302727) (lf 136354475212896) (lf 11208302727) (lf 11208302727)) (lf 12081004712) (lf 1695823) (lf 16175145169)) (node (lf 96217938911371) (lf 35737416622125) (lf 7852433429) (lf 3293443)) (node (lf 118208171532435) (lf 1116994424494424216) (lf 120960977617050) (lf 3359067)) (node (lf 121506572230805) (lf 127007486189767) (lf 66528037642343) (lf 119857237147676))) (node (node (lf 900812294652502150) (lf 12416589993) (lf 53331750412361) (lf 134156727763122)) (node (lf 97316511015049) (lf 132503030849705) (lf 119311441748167) (lf 3359007)) (node (lf 101715094462601) (lf 35738222026797) (lf 123709890978005) (lf 3359083)) (node (lf 1288047087694594062) (lf 99135754527527676485877768) (lf 13355929156955920744490) (lf 126455514972206))) (node (node (lf 13624270987) (lf 1053937981860438154) (lf 132506252353741) (lf 1693419988130136120)) (node (lf 1812127763) (lf 133603213598867) (lf 66526963769417) (lf 3277107)) (node (lf 32437673615379) (lf 139100906021037) (lf 9298167940976811278492) (lf 3375485)) (node (lf 35736342749201) (lf 58829979607051) (lf 139104396091627) (lf 123157785346106))) (node (node (lf 17043571204103) (lf 12684992653) (lf 133605361361107) (lf 1139544861982818492)) (node (lf 10182981059645553156114) (lf 16443187381) (lf 136904298930377) (lf 3260741)) (node (lf 102815008776331) (lf 11806208974138999439392) (lf 133606435250403) (lf 126453501706256)) (node (lf 106113677910169) (lf 6241787981) (lf 876591) (lf 128656685744206))))) (node (node (node (node (node (lf 1204359) (lf 131955757547606) (lf 1204359) (lf 1204359)) (lf 106113677893785) (lf 14027432139) (lf 7584194665)) (node (lf 43432789794823) (lf 3288719403) (lf 133605092909203) (lf 2040049)) (node (lf 1237015) (lf 35737953542169) (lf 1794139) (lf 3424585)) (node (lf 6862900449933387776138) (lf 178126521466952) (lf 6913024071) (lf 1245208))) (node (node (node (lf 11208417415) (lf 138553901154406) (lf 11208417415) (lf 11208417415)) (lf 126455515504774) (lf 5302214671) (lf 1990771)) (node (lf 113811198697607) (lf 35737416605713) (lf 14832836821) (lf 3547567)) (node (lf 963857191877664902) (lf 1414163272303001626) (lf 53332555817037) (lf 3318163)) (node (lf 121508719730837) (lf 118211393151111) (lf 132506789404873) (lf 105563719991326))) (node (node (lf 2885804043) (lf 1400875) (lf 53331750363153) (lf 68727597867061)) (node (lf 114910844559497) (lf 106114751733905) (lf 118761685926038) (lf 3178789)) (node (lf 7969714099905612644488) (lf 68723839311917) (lf 121510733455517) (lf 3391859)) (node (lf 87971601793166) (lf 14564335817) (lf 129758144512202) (lf 1687630))) (node (node (lf 42332338626571) (lf 3288702989) (lf 8265082710607389065360) (lf 1121530463204868280)) (node (lf 10403094675) (lf 4094107701) (lf 136903762043093) (lf 3522875)) (node (lf 87421711769747) (lf 139100905971869) (lf 1585320401323098144) (lf 3539325)) (node (lf 53328528777233) (lf 129207314784459) (lf 130307900154029) (lf 113262583201856)))) (node (node (node (node (lf 1006706695) (lf 128657491050586) (lf 1006706695) (lf 1006706695)) (lf 8265006124671624773784) (lf 14832771277) (lf 7584161841)) (node (lf 113809185431691) (lf 97318524477583) (lf 1089990970819895442) (lf 1974465)) (node (lf 47830836371475) (lf 66524816023577) (lf 1558296054712582170) (lf 3162451)) (node (lf 8043618171440365453450) (lf 14228750536) (lf 127008828350631) (lf 126454038577176))) (node (node (node (lf 40133852274697) (lf 136355548954736) (lf 40133852274697) (lf 40133852274697)) (lf 3825541129) (lf 113813078204559) (lf 1666395641519685682)) (node (lf 1187857) (lf 62126769446929) (lf 14832803989) (lf 3178773)) (node (lf 84628054144109948558278664) (lf 102816351084699) (lf 68725718605901) (lf 3490145)) (node (lf 8117414157133615939732) (lf 1035941177416278150) (lf 1117020816129196200) (lf 126454441230366))) (node (node (lf 5033517067) (lf 129204361732267) (lf 114912858316945) (lf 139104664576181)) (node (lf 7674638247921714299016) (lf 1466419) (lf 1777753) (lf 3309861)) (node (lf 7969822190145161560200) (lf 95509714816837451367415836) (lf 123709890928797) (lf 3408249)) (node (lf 18144022470681) (lf 15638012041) (lf 129207784521898) (lf 1884262))) (node (node (lf 95118293082253) (lf 7315234829) (lf 63228026216531) (lf 1711436585662906428)) (node (lf 14161207443) (lf 7852171285) (lf 123709622509721) (lf 3408193)) (node (lf 102814874558611) (lf 9298023808194401632412) (lf 15101305049) (lf 86871082516496)) (node (lf 53330676293657) (lf 129206509461643) (lf 1135039063399170220) (lf 128655746220096)))) (node (node (node (node (lf 4764917767) (lf 126458870415456) (lf 4764917767) (lf 4764917767)) (lf 1417385) (lf 14832738445) (lf 16175177937)) (node (lf 96217938927759) (lf 96768768655502) (lf 7852433491) (lf 3187075)) (node (lf 87421443301511) (lf 106115288604825) (lf 121510733373595) (lf 3424599)) (node (lf 85837127663781805736280076) (lf 56630687948871) (lf 127558852591782) (lf 1277980))) (node (node (lf 110511187435657) (lf 12416524455) (lf 113813011087502) (lf 133605898215603)) (node (lf 82209907429036952849055752) (lf 132503030849709) (lf 1540279456911474710) (lf 3375389)) (node (lf 101715094462613) (lf 102816283967642) (lf 68725987057741) (lf 3211625)) (node (lf 1302559) (lf 4899528713) (lf 7315742763) (lf 138549069316126))) (node (node (lf 13624254603) (lf 129204361715851) (lf 132506252353743) (lf 2039929)) (node (lf 1204243) (lf 102816485367955) (lf 66526426882073) (lf 3522863)) (node (lf 32437673631771) (lf 103916399665309) (lf 139103053652125) (lf 3539321)) (node (lf 18144022437905) (lf 50032947060747) (lf 68727060930605) (lf 2031736))) (node (node (lf 918828892453707914) (lf 12685025453) (lf 120410953392339) (lf 16980549821)) (node (lf 7748434236364146507923) (lf 16443154611) (lf 136904298930389) (lf 3547567)) (node (lf 120409073885339) (lf 1441187618913452064) (lf 1013430876934635680) (lf 105562780467216)) (node (lf 106113677910173) (lf 1679437) (lf 925743) (lf 119860592590926)))) (node (node (node (node (lf 13355786375) (lf 138553498501216) (lf 13355786375) (lf 13355786375)) (lf 127005338443943) (lf 5436465227) (lf 16175145137)) (node (lf 113810124955787) (lf 35737416622121) (lf 14564368595) (lf 3326211)) (node (lf 118208171532423) (lf 1116998273120665752) (lf 120960977551514) (lf 3391835)) (node (lf 121506572230797) (lf 113812943986823) (lf 66528037642313) (lf 123155772080156))) (node (node (lf 1138699) (lf 11879653513) (lf 62128917192783) (lf 133605831098546)) (node (lf 114908697059465) (lf 106114751783057) (lf 119311441748119) (lf 3408159)) (node (lf 101715094446217) (lf 35738222026781) (lf 123709890977997) (lf 3244397)) (node (lf 1288047087694561294) (lf 14027399367) (lf 130307900334283) (lf 128654538260526))) (node (node (lf 11476885643) (lf 1053944578930204810) (lf 123709085556881) (lf 1693419987324829752)) (node (lf 5570224147) (lf 102266662445202) (lf 53332287234073) (lf 3211577)) (node (lf 50029859659795) (lf 139100906021021) (lf 9298154428528259072156) (lf 3391869)) (node (lf 53328528793617) (lf 12175328513094859710474) (lf 132507057873101) (lf 126456320278586))) (node (node (lf 25840603766799) (lf 15906349229) (lf 120410819158163) (lf 2072825)) (node (lf 86321931657363) (lf 12685058197) (lf 123709622395033) (lf 3293509)) (node (lf 120407194820747) (lf 12953559201) (lf 15705358563) (lf 131951059927056)) (node (lf 123705863954585) (lf 5436448781) (lf 843855) (lf 131955220676686))))) (node (node (node (node (node (lf 1204363) (lf 136353804124246) (lf 1204363) (lf 1204363)) (lf 123705863938201) (lf 14832738507) (lf 7584194641)) (node (lf 43433863667727) (lf 3288719375) (lf 133605361344659) (lf 2040033)) (node (lf 17044108140563) (lf 66524816023605) (lf 1558296054712647754) (lf 3260747)) (node (lf 8043492070650799079562) (lf 1679561) (lf 128108608643271) (lf 105563317338136))) (node (node (node (lf 13355901063) (lf 131957099724906) (lf 13355901063) (lf 13355901063)) (lf 3825541159) (lf 5302181903) (lf 64329148424243)) (node (lf 113811198828687) (lf 62126769446957) (lf 16443449557) (lf 3383707)) (node (lf 963857191810515078) (lf 1414163272302936090) (lf 68725987057755) (lf 3375457)) (node (lf 121508719730829) (lf 127007486173319) (lf 132506789404841) (lf 113260301500446))) (node (node (lf 5033287691) (lf 10994736874783114616842) (lf 62128917192721) (lf 136905641320661)) (node (lf 114910844690577) (lf 132504104607889) (lf 972895731106496662) (lf 3195173)) (node (lf 7969822190145161576596) (lf 68723839311901) (lf 139103053766861) (lf 3539315)) (node (lf 87971601760398) (lf 15638077641) (lf 129758144512170) (lf 1753174))) (node (node (lf 24740957921293) (lf 7315267629) (lf 8855446076609772716176) (lf 2072701)) (node (lf 12013707411) (lf 3825639445) (lf 119311441764505) (lf 3326269)) (node (lf 87421711769739) (lf 139100905906333) (lf 1585320401323032608) (lf 3383707)) (node (lf 53330676293661) (lf 129206375243915) (lf 132507057627309) (lf 119859653066816)))) (node (node (node (node (lf 1543577607) (lf 131956025983066) (lf 1543577607) (lf 1543577607)) (lf 8265006124671624773776) (lf 15906513101) (lf 7583965233)) (node (lf 87420906365063) (lf 96218744414351) (lf 1089990970954113170) (lf 1843393)) (node (lf 47830836371463) (lf 66524279021593) (lf 1558295504352788506) (lf 3277139)) (node (lf 8043618172539877081226) (lf 1630279) (lf 127558852821190) (lf 131951596797976))) (node (node (node (lf 9740205152083120300038) (lf 138554572243056) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7046897705) (lf 114363102478534) (lf 1666395090623021106)) (node (lf 44533509398543) (lf 91882494582086001678942224) (lf 9003002018649834406036) (lf 3277077)) (node (lf 84628054252200188107210772) (lf 103366643826858) (lf 51133398229021) (lf 3514795)) (node (lf 8117414157133615939724) (lf 1035945575462789254) (lf 1117024664621220008) (lf 128653464518686))) (node (node (lf 9597722763) (lf 129205167038635) (lf 123709085573321) (lf 134706483601589)) (node (lf 7674638256168252850316) (lf 63225878437907) (lf 53332287348809) (lf 3326245)) (node (lf 1269787) (lf 106115557187765) (lf 139103322218701) (lf 3424633)) (node (lf 18144022470673) (lf 8560262142083443769480) (lf 1941613) (lf 1917034))) (node (node (lf 112710479126669) (lf 11879686315) (lf 50033618214931) (lf 1711436585126035516)) (node (lf 12013756563) (lf 12416622771) (lf 136903762043081) (lf 3440961)) (node (lf 120407060603027) (lf 9298023808193998979228) (lf 15101304993) (lf 95667175669776)) (node (lf 53330676293649) (lf 129207314768011) (lf 925803) (lf 131954281152576)))) (node (node (node (node (lf 9597689991) (lf 128657893703776) (lf 9597689991) (lf 9597689991)) (lf 1482921) (lf 15906480269) (lf 16175177905)) (node (lf 113810124972175) (lf 96218677297294) (lf 5704933397) (lf 3260675)) (node (lf 118208171548823) (lf 1116998273120764072) (lf 120410684874907) (lf 3539287)) (node (lf 86322065875085) (lf 12027736546106405347334) (lf 127008761233574) (lf 102265050841116))) (node (node (lf 110512261243017) (lf 11342766217) (lf 1712209) (lf 134156727894226)) (node (lf 79724190736521) (lf 106114751783081) (lf 1540279456911376406) (lf 3391773)) (node (lf 119307280507029) (lf 1548349) (lf 68725987057693) (lf 3309929)) (node (lf 18144022454295) (lf 5973352521) (lf 7181459531) (lf 1425454))) (node (node (lf 10403045515) (lf 129205167022219) (lf 123709085573265) (lf 66528305946681)) (node (lf 1812111379) (lf 133603213615283) (lf 66526963769429) (lf 3211569)) (node (lf 50029859676187) (lf 139100906021045) (lf 9298167940976811344076) (lf 3187075)) (node (lf 35736342749209) (lf 58829979639883) (lf 68726792233005) (lf 2064508))) (node (node (lf 1171471) (lf 11879686285) (lf 133605092925651) (lf 16980484317)) (node (lf 15944596496403) (lf 12685090997) (lf 123709622493337) (lf 3178821)) (node (lf 102815008776339) (lf 1441187618913386528) (lf 1859683) (lf 119856431841296)) (node (lf 123705863954589) (lf 5436448843) (lf 876647) (lf 123159127523406)))) (node (node (node (node (lf 10134610055) (lf 128658296356966) (lf 10134610055) (lf 10134610055)) (lf 127005338427527) (lf 5436465223) (lf 132506789224625)) (node (lf 113811198697611) (lf 35737416622097) (lf 14832804051) (lf 3350935)) (node (lf 711652314142883974) (lf 1531963) (lf 120410617757850) (lf 3490139)) (node (lf 121508719730843) (lf 127008023060679) (lf 66528037642281) (lf 131951865233436))) (node (node (lf 2885787659) (lf 15637815465) (lf 53331750412305) (lf 2007157)) (node (lf 97316510998665) (lf 132504104607919) (lf 119311441649815) (lf 3440927)) (node (lf 119307280490633) (lf 68723839311931) (lf 139103322218715) (lf 3309933)) (node (lf 88521357615255) (lf 14564270279) (lf 130307900334251) (lf 131953073193006))) (node (node (lf 13624369291) (lf 3288703019) (lf 132505178579089) (lf 13872496542763149099064)) (node (lf 3422773267) (lf 133052988022930) (lf 66526963769369) (lf 3359035)) (node (lf 32437673615371) (lf 106115557138589) (lf 9298167940976408625308) (lf 3416479)) (node (lf 53330676293663) (lf 120410416455883) (lf 132507057873069) (lf 128655343566906))) (node (node (lf 43432789811215) (lf 15906218125) (lf 133604958691475) (lf 2072817)) (node (lf 99516339658901) (lf 16443220149) (lf 9150593986187843240136) (lf 3342661)) (node (lf 120409073901723) (lf 12953460897) (lf 16242229475) (lf 138548129792016)) (node (lf 106113677910161) (lf 7315628109) (lf 843823) (lf 136353267253326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ee615182ad0f71 0x1ee43b782a10ee9 0x17c42f987f88edf 0x20c633f87d08f73) (w 0xf84419c3c50719 0x10c241ac4350866 0x2241bc435077a 0x132424288398232)) (q (w 0xf841c683990986 0x17d43dd483b87da 0x17fc3df47bb9042 0x19fc3ddc7bb0be2) (w 0x20fe3b386ba907b 0x95441e48418dd6 0xe941d181130012 0x171431884c50b96))) (q (q (w 0x192c1cc838d07c2 0x1e3241ec4cd0ce2 0x21041bb478d89be 0x206426f878e9087) (w 0x58c0dc478f905a 0x1ecc3f181df108b 0x16405447b39022 0x26422684308fc7)) (q (w 0x1bce35286f2908f 0x137c3c2484986f2 0x2052425c7cb0faa 0x1bc23c6c8230f1a) (w 0x213636083790d46 0x1a0433e883d1095 0x213e3a8874e907b 0x20ec42548518dde)))) (q (q (q (w 0x20f426186310b8a 0x19c4340867d099a 0xab41bc483d8c96 0x130c1e285029097) (w 0x19f42e2842f0c62 0x214e32586710d02 0x2242ac57b0b1d 0x130c264801f090a)) (q (w 0x215e1e383c90866 0x172a42cc6810f95 0x241f0885b80b2 0x20d40898119071a) (w 0x217626184cb09e2 0x20ec278c4f10719 0x217431885c507c2 0x1eea41dc64b0ce2))) (q (q (w 0x1caa42ec835014a 0x15a442fc74f0ea2 0x218e0ef856890c3 0x1cac43185f10f59) (w 0x166c186865e90cb 0x196232fc7ad0f06 0x58c3ee48678b36 0x53c19888671016)) (q (w 0x1c9c35386bb0372 0x1d3c32f81df10c6 0x1f443ea88650d42 0x6408e83cf086e) (w 0x2442e84c9020a 0x19f431f84850c66 0x216441e86750cfe 0xe3442b858f07d2))))) (q (q (q (q (w 0x214c1f6864b07c2 0x7c00443cf9076 0x18f441a80eb0c67 0x192c1e784c30996) (w 0xf3e41d885307da 0x1f5232fc83f0e4d 0x1a9c3a587d110ce 0x1e8c0ef81bd0d76)) (q (w 0x7c004811b0f9a 0x132c41a810500ee 0xf3c2bd86310986 0x20ec429885907da) (w 0x192c33f867d0c7e 0x1d9c36f43cf907a 0x1f3235dc7270c63 0x20d63e886df8be2))) (q (q (w 0x111c3b6483b8cfe 0xe8c41d483d8f62 0x196c428837890a7 0x21662f887d090af) (w 0x8821e7c853079d 0x86c219824d0042 0x165c2c78239078e 0xf3c3e348538736)) (q (w 0x86c1268220879f 0xe6c2cb858f0472 0x219602c863290bb 0x16ba433c3e90a31) (w 0xf3c3e748698472 0x21ae00f8432879f 0x10cc436c4051065 0x1134229838c90df)))) (q (q (q (w 0x21c61f1838c88a7 0xeba439c85f0cb5 0x15ec43ac435106e 0xfb42e585c500b2) (w 0xe9c41a48778006 0x12c443b80090cfe 0x1a9436148778ce2 0x21e60b181bb0d87)) (q (w 0x216243dc253052d 0x214c2d748598cfe 0x163c2cb85c70472 0x19f443b883b0af6) (w 0xf3c3e7864d0cfe 0x21741c643cf8ce2 0x192c2bd85c507c2 0x1f3400286710c9a))) (q (q (w 0x3a40e2485390b2 0x17c43f04859838e 0x17c440a485d8fba 0x15ec41d48779032) (w 0x19c41e788530b8e 0x4540e343cf8f9e 0x1a0c1e787c29077 0x17bc2fb8820879f)) (q (w 0x21f60bc851a90a7 0x77c43fc1630375 0x21be43784349103 0x220e0ef81db0ef1) (w 0x22442c21f0b29 0x115c219488785b6 0x222e10081c69113 0x1b1436cc7570db1)))))) (q (q (q (q (q (w 0x18da446c21305a6 0x223e23b84c5094e 0x194a1b9c33f06e5 0x6c01d42fb85f6) (w 0x224617782dc8077 0x84a449c6310dd5 0x1abc365c6990d96 0x225e24e886c912b)) (q (w 0x22661bb88410379 0x1a6634c86fb0709 0x2237dc3130435 0x1d7c394489b84a2) (w 0x227e2b3889d8eba 0x22450c117038d 0x29c3e248a38136 0xc0c0a648a58f6e))) (q (q (w 0x228e45187b6914f 0x1bc4396c72f0e59 0x159a455c5671153 0x1d7c37648ad8cbe) (w 0x22c61bb88af8eba 0x22ce0b781730011 0x22d60b681710011 0x1c9c45bc7670e35)) (q (w 0x1b8e35186e29173 0x1c7a370c75f0dc1 0x22dc3ad46e38dc6 0x22f645583769177) (w 0x59445fc1670011 0x225644a80f89183 0x1b3c1c2869f0dfd 0x2316227838c9187)))) (q (q (q (w 0x2312463c3a3085d 0xc5437d48c58a7a 0x13c627384f08df7 0x622464c4810985) (w 0xe320c4c18b000e 0x214432d418b8892 0x233616683249197 0x1c52467c0e9024d)) (q (w 0x234635f87158ea2 0x1d2c388c7670e21 0x235621a87c491a7 0xe3236ac6a50da9) (w 0x13443ea48d78a8e 0x1c9a46cc7cb0f8e 0x1d7c3ae48db8e22 0x1a8e35186c08ebb))) (q (q (w 0x1f5a360c2390435 0xac410d48dd8d02 0x238637b838491bf 0x1a7e109869f0d9d) (w 0x1b3e1c282e70dfe 0x712471c3eb0a39 0x4440e148e58136 0x237e15b88de91cf)) (q (w 0x22363c6c70425 0xdda474c17b02ee 0x94c2e548eb9152 0x23be2bd85c691db) (w 0x1c4c478c75f0e39 0x165247ac50b11e7 0x40a47bc21d0b4e 0x23e617e84ad034a))))) (q (q (q (q (w 0x10cc217805b0151 0x23ee1f585188153 0x23f63d685fd0f4d 0x23fe19f833d0f41) (w 0x40a426c84d0379 0x240607284ad0336 0x240e04f82510525 0xf8412685e50b91)) (q (w 0x112c2f386228bcb 0x139c23c84c48bcf 0x17dc2f88826920b 0x209c2fd87be920f) (w 0x17d42f787bc9213 0x14c440447bd9212 0x172a484c79d103a 0x17b2485c27104fa))) (q (q (w 0xe2c233490d881e 0x1d9c39d490f8712 0x24461d384328e77 0xc6618e82170631) (w 0xc6e10a82190635 0xb7a18ec29f06f1 0x244e197833301de 0x1d0a48ac40507e5)) (q (w 0x86418b47438ece 0x22bc1ba4767842a 0x24660b281c2922f 0x1d3c33686a10ec1) (w 0x1d3e21b84328d43 0x246e17782f70661 0x1a4a3a6c75d0e99 0x4362891d8eae)))) (q (q (q (w 0x1d7c3a2491f8426 0x24861e580388e8b 0x1a4e34a86930001 0x97234ac0270865) (w 0x97614b829504de 0xc9a491c49f0abd 0x11441c648939126 0x249e0748008924b)) (q (w 0x1d6a352c6a50dc9 0x17c2e646e58c62 0xfa421a492980ba 0x16402d85cc9257) (w 0x24be2cd865c925b 0xa4a498c245052d 0xfa43e4493384a6 0x17402c81c4926b))) (q (q (w 0x235e2a188d6926f 0x120c28f49398a32 0x60428d493b8302 0x9c413a8292927b) (w 0x24fe119829284e3 0x224a0c4510865 0x251608a89438222 0x1bdc386c7570e19)) (q (w 0x231629d88c4928f 0xa843df829f0ef9 0x174433747bf8506 0x252e240851e9293) (w 0xe324a6c3a30869 0x14f41c6494f8732 0x9401484ca92a3 0x2556252838c92a7))))))) (q (q (q (q (q (q (w 0xb2a4abc399085d 0x13a41c649598432 0xe94265495b89c6 0x13ee27d838c92bb) (w 0xcd419982f105bd 0x258624f838c92bf 0x7124b1c53b12a1 0x113c0c549658ade)) (q (w 0x29e05384348317 0x1a9e353875b0cdd 0xe14000891d0ded 0x247617f86528def) (w 0x2240e246798cf2 0x1186230838c92cf 0x712461c8c30425 0xeaa4b4c0890402))) (q (q (w 0x23ac2b2496b877e 0x15641c5855a91d7 0x156e22385688ab3 0x13124b6c05f0869) (w 0x12ac31b496f8902 0x25ce23d851b12e3 0x25d602b80210011 0x1dc24bbc3e9085d)) (q (w 0xa4a4bcc7b700fa 0x9b4461497b857a 0xc1c185849b0802 0x64c0ca866d0cde) (w 0x1bac35a875b06ea 0x147c203851a84db 0x126e08581b88803 0x1af24bec58d0afd)))) (q (q (q (w 0xc3c098497f8ebe 0xf6437b402b8056 0xef42ca430f87a6 0xd1c1ba43d3878e) (w 0x232e46583749303 0x1a9e28386a70e35 0x18dc2cc863f0cb1 0x236c2b4471b8b1e)) (q (w 0x1f5a4c2c4b71307 0x19f43e18987867e 0x25fc38e49898d12 0x11bc23586f68e3b) (w 0x13f427b838c8def 0x13d627a84fa89ef 0x13ee1eb81570a19 0x874004824b0435))) (q (q (w 0x103c2e4497f843e 0x17261e2886d071a 0x262e17a82ff065d 0x6ec4c6c65f0ad1) (w 0x264603f843f131f 0x19724c9c1550371 0x26562cd84df10c2 0x132a4cbc1f310b1)) (q (w 0x149c28649998746 0x26761e7863a9337 0xdba49fc93f052d 0x10c24cfc68f0d02) (w 0x1f0a4d0c05f00ae 0x22e42b249a383be 0x1ba438449a58a16 0x269e00083dd0d3a))))) (q (q (q (q (w 0x7124d4c5e10b89 0x8e411049ab82d6 0x18ea4d6c58f0b2e 0x23440de49af859a) (w 0x26340dc49b1896a 0x26ce21d8568931b 0x9624dac7290ac9 0x1bfc1c249b784e6)) (q (w 0x26e6457866e8dff 0x9624ddc257110d 0x224dec2dd000e 0x9c26249bf87da) (w 0x8c21749c18986 0x7c21a49c38862 0x27041d684c2938b 0x159c32f81ba875b))) (q (q (w 0x272645c8566938f 0x272e39587150969 0x27362c880290755 0xe9c2cb49cf8b1e) (w 0x163c434859693a3 0x274e0b1850c90d3 0x275625b88db0ac5 0x194a37ec6fd0709)) (q (w 0x275e31b863d05ea 0x19624ecc3e51271 0x251c1c249db90be 0x1cbc38f494788e6) (w 0x1cbe0c1851e8e3f 0x171c2e2806107e1 0x277e29d886693bb 0x130a4f0c0eb0011)))) (q (q (q (w 0x278426249e38746 0x1b96372866c93cb 0xea4f3c07f0375 0x12ac33c403b846e) (w 0x241608989048cf3 0x24f4c30d0f85 0x1a74000469b8d36 0x634b80008d3b)) (q (w 0x84a34bc6c50425 0x1b3410946c58d92 0xe1637c83848427 0x100a1ddc7050775) (w 0x1d7c35b44038e16 0x100e3af84028d6f 0xeea358c7510d61 0x1bd435543bb8ea2))) (q (q (w 0x1ace37a86b28d57 0x1c0235cc6f50d71 0x1d6436346c98eae 0xe163ac83848d8f) (w 0x1c1a362c7490d89 0x1d0400046cd8e82 0x1a6e392869a8003 0x1b4a37ac7250df9)) (q (w 0x1ba437346d38dd2 0x1a76374869c8dcf 0x10ba374c1dd1321 0x1bcc1bb46f9871e) (w 0x1c0624f89708dfb 0x128631c84a10c79 0x10bc382c05b07e5 0x43434e47078866)))))) (q (q (q (q (q (w 0x1432385c1bd021e 0x14c40ac866f1176 0xc341ba47258682 0x1d2607984888e83) (w 0x1d461bc88510cb9 0x143a3abc4690c75 0xa6437e4759829e 0x1d7e1d484ca8dfb)) (q (w 0x56433688bb0a15 0x22c433648518682 0x190429883471163 0x17b24c8c1e312e3) (w 0x27b62e689eb84e6 0x22400449ef8b8a 0x1a8432d49f1811e 0x1a863208531068e))) (q (q (w 0x18a21c8c391061d 0xfa428e45858b0a 0x27d604781c693e7 0x2142450c1fd1141) (w 0xd7c10d48518a62 0x27e6162827513ef 0x230e2ea85d31185 0x27ba4fdc2f70435)) (q (w 0x11a426249ef87d2 0x55c298850a93fb 0x280601184ca93ff 0x280e399852b0de9) (w 0x1682502c1e711d5 0x45c26245a1845e 0x154c2aa838c940f 0x15560b280088aa7)))) (q (q (q (w 0x132426180ed0919 0x19b413585d89413 0x1cf42ec426b8cd2 0xe7c2d2858e8bb3) (w 0x282e01282208e7b 0x163a506c5810b1d 0x15ec4eb4a0f873e 0x284e2bd85c49423)) (q (w 0x192e32584770c6d 0x11ca50ac64d0c71 0x37625984b701ba 0x168632c85a10cb5) (w 0x2239ac3850e6a 0xd9410d4a1781da 0x28660b7800886cb 0x18ac31480e108e1))) (q (q (w 0x17741f285c488e3 0x287620580ca9437 0x19b450fc89d0ac9 0x1bd439f826a9443) (w 0x1cfe119822084d7 0xb72511c2f50435 0xf042c84a2585ea 0x272c2b24a278b2e)) (q (w 0x281619e8a049397 0x15ec509840713b9 0x28ae1d484c89453 0xcca516c8ad0371) (w 0x28c612b8a2f82e2 0x28ce08c81130011 0x28d628e80f10915 0xaae155830b06e5))))) (q (q (q (q (w 0x19b251bc0290441 0xe7c5044a39866e 0x38c0814a3b8712 0x285a51ec14b029a) (w 0x15141c64a3f803e 0x2244a145458a92 0x173420989ea9483 0x1b4412349eb8b8a)) (q (w 0x47451546d18d8a 0x291644e866e9487 0x14dc1a08a478ace 0x164451b858e9493) (w 0xb7e07982de946f 0xe32525c5dd0b89 0x163a272c4ef09ca 0x16a450744ef8b52))) (q (q (w 0x129420688328b53 0x283e51a85189067 0x146a51ac33f06e9 0xcfc1bb4a4d82de) (w 0xf961f289a8949f 0x19424d4c469140d 0xcfc475465185fe 0x294e19d869694a3)) (q (w 0x18f248bc9170cd9 0x7b45284a55890e 0x104c204851894af 0xd861b089f694b3) (w 0xb724fbc40d0719 0x1d2431c4a5b842e 0x15ec2d447498c6e 0x141c1e886f88b53)))) (q (q (q (w 0x1be638888b70966 0x27bc4f5838b141d 0x219c24e8a0e94bb 0x29861d1858e94bf) (w 0x283a531c49d10cd 0xf841c64a6587be 0x1c0c1c1839694cf 0x12c06d869d134e)) (q (w 0x12cc283850b002a 0x1b1c36b404b896a 0x21ac26442af855e 0x23421a4383874a) (w 0x24c04680088daf 0x29a62bf85c490d7 0x2992535c2a90d3d 0x22fc0e24a6d8716))) (q (q (w 0xfa452e48bf932e 0x29762a2851c932f 0x12d42598015072d 0x19643028668802b) (w 0x11b402543978c82 0x181602c84308097 0x29a2537c3ed0b9a 0x298a534c3d10b06)) (q (w 0xe6c2174a63894a 0x1d74427839694e3 0x29ce2b187290e56 0x183632e860d06f1) (w 0x19b2525c3e11495 0x19043364a75913a 0x29e642f856494ef 0x182c334874d0cb1)))))))) (q (q (q (q (q (q (q (w 0x1d363208a730c0e 0x1be2539c14f0375 0x29a428346f988da 0x1c442d8846d0096) (w 0xb844464a69916e 0x1926324821a94f7 0x146a53ec40712a9 0x10c253fc63b01de)) (q (w 0x191c31b4a8187da 0x121c0c0851e8c8f 0x28e631f8a389507 0x2492542c3e1085d) (w 0x11444ab49258896 0x21264248730950f 0xe8c46387050865 0xe1c1c584fe8e0b))) (q (q (w 0x2a2e02f81c49513 0xcd2546c33f0cd9 0x101c4b04a8f85b6 0x1c4445b804a92c3) (w 0xb42025c5650e4e 0x28e431d42d18db6 0x29a43934a398662 0x13442b44a698aca)) (q (w 0x1d3e1c7874e9523 0x1cd2549c3a70869 0x1d2c2b486590772 0x121c5264a958e4e) (w 0x2a6624e848c952f 0xe8c26480ed13c5 0x3c407489989537 0x132411c8a0a953b)))) (q (q (q (w 0xf244344a0b8b1e 0x276c2b44a9f8b1e 0x2384364801493b7 0x13be1cd84ee8d93) (w 0x12d2550c40f0719 0x11b42594aa388da 0x232e32088ca954b 0x26c2553c8870661)) (q (w 0x12e2554c10b08da 0x1602555c50711e6 0xe1c434842f07c2 0x15e42ce8a02955b) (w 0x18a42f78659072e 0x1c443a2875d0e96 0x2ab41c78aa50e26 0x160c320862507ea))) (q (q (w 0xc3442b439788da 0x1b8c193485783d2 0x12041cc84c28dc7 0x2ab60ea8aa89407) (w 0x86a557c34f0435 0x2882162c2c50586 0x249a558c53703ca 0x8fc2d749279342)) (q (w 0x190c4614ab38792 0x15ec4344ab58c8a 0x194c10c85ec956f 0x9450b46718ce2) (w 0xa5410f857c9573 0x7143d14abb84a6 0x22c255ec1cb03a2 0x1f2c3ea85370c82))))) (q (q (q (q (w 0x2af41a3868b0d0a 0x2afe303866e9163 0x2b063e585370ace 0x14843e289f30f9d) (w 0x19b42f985ef0f92 0x1a1c3ea864112e2 0x1bc43ae872d1582 0x22c43e883770dda)) (q (w 0x2a4a458c347157a 0x17c43e287cd07d2 0x20ec3d14abd8be6 0x72c0f081d10f0a) (w 0x2b062f987d09077 0x14dc3eb8ac38cfe 0x1cb43e2843f0ace 0x1f3a562c7cb0de2))) (q (q (w 0x2b1e2f78abd957a 0x111c2b385290f92 0x1dc43e586f10e5a 0xe9446c88ea9593) (w 0x14dc2b384370866 0x1f4433f86850fae 0x1f2c3b88ac51592 0x1bc439681fd03f2)) (q (w 0x23642b24ac586ee 0x159c21b8433074a 0x1a143e587d70a6e 0x1b7a564c68b0cfe) (w 0x2b243e88433074e 0x1f02565c6f10e5a 0x1f3c19e821f10f6 0x17bc1bb87cd0f6e)))) (q (q (q (w 0x2b3641d85f10bea 0x1edc14a821f0dbd 0x1bcc56682990542 0x20ee41d85690e62) (w 0xa6415082950f6d 0x1e1452088be959b 0x7b43b887950f46 0x72c0f781e703be)) (q (w 0x2b3e30087b69483 0x25c04a8ad18f8a 0x1e5429b87d695a7 0x1dc43e881f30cfe) (w 0x1f4a56ac43f087a 0xccc3e04ad78902 0xd743ca4ad9866e 0x2b6e29385290fae))) (q (q (w 0xa843db88a30525 0x2b6c4754add8532 0xa4a56dc333066e 0x95456fc5cb0c2e) (w 0x17e43db87d10f9e 0x10d43e286010be6 0x1c4425a87c70982 0x11a429085650e4e)) (q (w 0x2b86082851f0a3a 0x2b8e3e785f90f89 0x722572c3ef07d6 0x2b86572817d15c2) (w 0x274573c6010f89 0x1f02574c0091146 0x17c4758adb067e 0x185c3eb85cb0a4e)))))) (q (q (q (q (q (w 0x954149867f0532 0x17e43db87d10f9e 0x2942575c6010be6 0x1f0433f87d70a4e) (w 0xa642f78adb0fa2 0x1841f682930f9e 0x172a528caeb0f8a 0x1f3c30a8aed84aa)) (q (w 0x1f342f885f70fa2 0xe3c4c287c70746 0x29442188435086e 0x2bac3e281c9020a) (w 0x23aa577cae10f92 0xa4c294833d0532 0x5ec02e87950f82 0x2b843e48aef02ce))) (q (q (w 0x2bc650987d295df 0x1f1c29386150096 0xfb44a687d70862 0x1f443e787cd0cfe) (w 0x1edc2fa85fb0bfe 0x1f2457587c515de 0x2b860048ae915c2 0x26243eb852711d5)) (q (w 0x36444a4aef8cfa 0x994095849905ce 0x6540c9850b0452 0x1ae445b837506ee) (w 0xcf439887270de6 0x1e144d4850a8257 0x236413684df116e 0x19fc34287d70faa)))) (q (q (q (w 0x26843e2843d0fa2 0x4ac2b38437076e 0xcf42948ae1099a 0x5f43ca87c10f92) (w 0x15840a7816702f6 0xb8c48b42e78012 0x19f416987d705c2 0x1f1c46c86db08da)) (q (w 0x11a42498a070d32 0x143428580e107ee 0x133431888b7064a 0x126436742e1876e) (w 0x64c114826507fa 0x1ad41ba8377032a 0xedc0ac82e10dd6 0xb8633f87d684cb))) (q (q (w 0x8a4109825f064d 0x71c08a88be87ef 0x24520891887fb 0x1e141fe8089011e) (w 0x7b43b887950f46 0x72c0f781e703be 0x126602b855487fb 0x173c2e885cb0f9d)) (q (w 0xddc5278ad88aab 0x70c0888ae88d6b 0x1f0a367c1f10932 0xa7c3e888958d1a) (w 0x14743e442a38546 0x2b4248cc5210a4e 0x1f4a4d4c0a30142 0x2b6631f8a418c76))))) (q (q (q (q (w 0x14d429389470d91 0x15a432186410772 0x1cb432d865d0aca 0x1bbc3788711109e) (w 0x23aa364c3790dd6 0x1e544a3c3470a6e 0x1b2418687850d9e 0x1f5446c82a307fa)) (q (w 0x1a143b887cb0fae 0x35404b868b0cfe 0x2ba42ff87c50fa2 0x26a425886010bea) (w 0x94c19187c08d93 0x1f4c44688ef048a 0x190411482a50b9e 0x26041bb866f0c8a))) (q (q (w 0x2bce1a385371562 0x1f043e98253151d 0xdd432d833f0c82 0x12643678785061a) (w 0x1d744278af30f2a 0x1ca439586f30d4a 0xff424cc5690e62 0x1f5c3ea88d9087e)) (q (w 0x1a2c33f86850f96 0x17f43e887cf0f9a 0x35425885f30bf2 0x1dc445289a91146) (w 0x12c636487b7012a 0x1b2633e868111b1 0x2292367c2530f9d 0x1f44451c5f30bea)))) (q (q (q (w 0x12c625887c30d1a 0x1f5433f84990fad 0x1a343e183fd0d0a 0x17f43e685f90f9e) (w 0x1f2c04a8771087e 0x229445187d10d16 0x28404d800901aa 0x227c13544998f6e)) (q (w 0x1f241fa86410a4e 0x1214241838d0fa6 0x1324262839f08f2 0x126426684db09ae) (w 0x243e6843f0236 0x2842fc85fd0ee2 0x1edc45280950136 0x19fc3eb84b10f8e))) (q (q (w 0x1f2c1fe86850faa 0x1f4434687c30d16 0xcc43e040959146 0x23ac04dc337067e) (w 0x3cc24187c90a4e 0x2a741518999099a 0x2ba43b8811b1536 0x1f143e680a3012e)) (q (w 0xff404a86010bfe 0x19fc3e587c30fae 0x228c3e8868b0d1a 0x1f5204ac4b10f8e) (w 0x260434280a3861a 0x1cc415086f30fa2 0xd1c29b856511d6 0x7fc3c287950f86))))))) (q (q (q (q (q (q (w 0x245a135c1f903e6 0x45c3c243f595b2 0x1266129833488f3 0x19f43eb44b18f82) (w 0x293a4c0c7d5113f 0x1f22455c5271156 0x224d4c79502d6 0xa4c14a805d004a)) (q (w 0x2b6614c82a30f6e 0x2ba61a085550cdd 0x1f44579c5f50f6d 0x1f0c346897b15eb) (w 0x11e24bdc095140a 0x15843ea88d909be 0x1f0c1fe82e688f3 0x25ec23c868915ef))) (q (q (w 0x1e5400180e90a52 0x1f040be87c902ce 0x17324bdc17b00ba 0x1f4c3e68af98af6) (w 0x16e423685f10f9e 0x45c3e387250a16 0x293c19381e10f0a 0x1d6c37986a5116e)) (q (w 0x14c42aa866f0eca 0x1f0c3eb88ff0fa2 0x1f2c34786810d16 0x1f043ca87c912f6) (w 0x59c02e805f02fa 0x1f42392c14f02f6 0x2bee345897b8bea 0xfec1c286a9005d)))) (q (q (q (w 0x15941dc84950462 0x197432d81310ad2 0x213c358872d096a 0x1bac37786f10e22) (w 0x7b43ea830d06f2 0x1e52017c7c709a6 0x1f2447585371356 0x19f457789890fae)) (q (w 0x1f2c0f684d3005e 0x6fc082809515f6 0x1e1408e87c70016 0x1dc43928009022a) (w 0xd1c3eb423181d2 0x14a433e88eb0773 0x7843e384d3005e 0x125457d87ca892b))) (q (q (w 0x5a40bf87950f92 0x2c08282310f82 0x2408a8785023a 0x8c607487710e4a) (w 0x165a24ac5f30f89 0x1f343e784350b86 0x17cc2f885ef0f8a 0xa5414b82c10fa2)) (q (w 0x9404a82310f6e 0x1dc43928009004e 0xaf414a423181d2 0x1f0c34687d115e6) (w 0x2401280950462 0x8c607487710e4a 0x2352354c4330f89 0xfca358c3d107ae))))) (q (q (q (q (w 0x1c962198435089a 0x14a429888dd0f95 0x2402e8adc91ab 0x1f0c3e88acd004a) (w 0x3a404a868f0d16 0x2b7634487c29313 0x159c2b183fd08f2 0x64028800895f7)) (q (w 0x14607480d1019e 0x943e88acd0f85 0x1f5c45f867f0d06 0x25429485270f2a) (w 0x1f4422c8ae695fb 0xa6414a87b7159a 0xe443e24aff812a 0xf44237846b086a))) (q (q (w 0x1f5c4cd89d5096a 0x134c57f87c30d06 0x9401387c70f0a 0x53c005811d022a) (w 0x1c9c45b8711020a 0x14421b8afd15f6 0x1f2c04a81bf0532 0x2ba43e843919312)) (q (w 0x2bdc341868d0fae 0x5ec02e805f0f82 0xe4445f80090f2a 0x3a457d87290eba) (w 0x25414c8051086e 0x6fc4c487cb15fa 0x1a2418d83808723 0x1d413d8aff0f86)))) (q (q (q (w 0x9400c80c90822 0x26ac0be8009022a 0xa6402883910f92 0x2540df80e90462) (w 0x91414940518ee2 0xa84118c7b7064e 0xc343ea86850fa2 0x53c37986a506ea)) (q (w 0xa640fc87850396 0x7cc3ca87c1067a 0x1440e381ff0f86 0x260218dc771012a) (w 0x15a42b384df0a6e 0x184429b866e8723 0x1a1433e87d10fae 0x1f0419e888b0f96))) (q (q (w 0x7fc3e181f30f2a 0x1dc404a8051038e 0x1f12308c31b0eca 0x15941ba8ad51596) (w 0x18443ea84df061a 0x7e43c28391086e 0x222c3e5817905ce 0x1e543e0833d0396)) (q (w 0x71c0ff87c303e6 0x1cc43b8809500a2 0x21ba45fc17f0636 0x25741d284c9093a) (w 0x262649987b69303 0x1c9422c87d10542 0xb82392c2990866 0x2b343db87d104d6)))))) (q (q (q (q (q (w 0x134c3928029052a 0x1f0c0e589810f8e 0x71c0fc878503fe 0x25444587cb0532) (w 0x137c13547258006 0x19fc34287d70faa 0xa5456687b70fa2 0x7fc3e181cb012a)) (q (w 0x2b3614c81f90f0a 0xa4c55d832d0c79 0x1a8423487b70fa6 0x137c18689a504d6) (w 0x19fc34287d70faa 0x7fc3e181cb029e 0x1f2c14c81f90f0a 0x1e543e488d51116))) (q (q (w 0x71c0f98003031a 0x22fc3b8809500a2 0x1ac428646a1800a 0x1c9c12988b70f9e) (w 0x10f43db83910526 0xa435087d10542 0x140c687250f8a 0x1f0c0e5814f0006)) (q (w 0xa640fc878503fe 0x2b340f9879511aa 0x222c3e588bf0f92 0x1dc404a8051038e) (w 0x184426f87d48d43 0xc6c39883910aca 0x235435082e702ee 0x1f2c0e588bf0f92)))) (q (q (q (w 0x1e140ff87c31116 0x71c0f9879503f2 0xc6e3b8809500a2 0x134c308c4c50f8d) (w 0x1f0446a8a05099a 0x5e40bb80f10f92 0x7fc3e1888b0f96 0x7cc3ca81f90f0a)) (q (w 0x1dc404a8051038e 0x22e41c846a18636 0x1f14234843d0a16 0x1a144c084c50fa2) (w 0x137c26987d50f8e 0x7e43c2814f099a 0x7fc3e186a105ce 0x23540e5888b0f96))) (q (q (w 0x1440e381f30f2a 0xde2358c771012a 0x1b3c2aa4725861a 0x9ac33787b70ba2) (w 0x19f43e887d7068e 0xf4439287d50d0a 0x1bcc45b875d0a1a 0x159439887270e52)) (q (w 0x141446a818d0d62 0x1e540fc8785029e 0xb9c001831b03e6 0x1f2c0ff87c30d42) (w 0x71c0e587711116 0x1f52358c09500a2 0x1f4426f86cf8d0a 0x1f1456a843d140a))))) (q (q (q (q (w 0x1cb41c884371596 0x1f0419e83770de2 0x1e1435887c902fe 0xc6c0f9879503f2) (w 0x7fc3e186a105ce 0x72c3b8888b0f96 0x14604a8051038e 0xa6415186a50461)) (q (w 0xcf42b28a050e62 0x99409585668463 0x1f0446a833d0462 0x5dc3ca82110f92) (w 0x53c04a816502f2 0xdc42b08051015a 0x1f4456487c48257 0x8c62b38447087e))) (q (q (w 0x1f14342898111b1 0x1584223843f0fa2 0xc6e2fe87cc84cb 0x260451583918f8a) (w 0x174c37b46a1812a 0x19bc28581950082 0x22dc3ae83471336 0x1cc439387290d72)) (q (w 0x1f02020c00b0462 0x104455879502d2 0x1a143eb87d1055a 0x1f1c46c86c9099e) (w 0x25426682650d42 0x6fc2b08051029e 0x2232020c12b05ce 0xc9415282a905c6)))) (q (q (q (w 0x99619f8a570cda 0x1f543e8830d1095 0x9943eb867d0cfe 0x1e144d2846f08da) (w 0x53c0b481f10f82 0x1cc435286f300a2 0x1042b287290eba 0x1f44223883a84cb)) (q (w 0xb8e02880950cfe 0xbb434986ad01f1 0x2694237846b1562 0x1ae40ca80630326) (w 0x1f5c1a385650e62 0x1e54108812905c6 0x2b40a787c704ca 0x2c1b8856100a2))) (q (q (w 0x18e020812b05ce 0x26943e684690ebd 0x18c4c087c50bfa 0x6fc0a780950082) (w 0x156a020c12b05ce 0xc3415680639092 0x1e143ea87d109be 0x1f5c0f8867d0cfe)) (q (w 0x10429485270f2a 0x1aec118404180a2 0x9143eb8537064e 0x1edc3e882930cfe) (w 0x2b1414c82a3055a 0x1f043ca8211067a 0x1043e4817f02d6 0x53c04a812b05ce))))))))) (q (q (q (q (q (q (q (q (w 0xdc42b08051015a 0x1e5450287c08083 0x71c56c89ab02fe 0x3e604a805110b2) (w 0xc2407d80670425 0x2d4098812d060a 0x1a6c349802d0d5a 0x1f1421f83d9061e)) (q (w 0x11bc23583d1086a 0x3e43e489a50a1a 0x1c9c35586b3116e 0x4140a785650e62) (w 0x9c005805115b2 0x1e1408e87c709a6 0x71c42c82e7022a 0x18a033c0950082))) (q (q (w 0x19fc3ea87d1061a 0x2b6429387d70cfa 0x4743e384d300a2 0x216417381150f0a) (w 0x19c04a8041038e 0x1f44396855a80c7 0x1f5c1bb867f0de2 0x1e543e08537067a)) (q (w 0x18c3e489ab02fe 0x1f1c3c284d300ce 0x2b64173811d022a 0x25402081c710b2) (w 0x149c4d4404180a2 0x167c46140638a6e 0x174455e40678b3a 0x243e087951492)))) (q (q (q (w 0x5e40be817f02d6 0x111c34187d7012a 0x1043e1868d0fa2 0x2a4c3e640b580a2) (w 0x3e62f985f10f8a 0x23645088a690fa5 0x243c233840f0f8e 0x1f342188837129a)) (q (w 0x1f3c2f985f10f8a 0x158405680950bde 0x11a428683d10d12 0x53c05a87c90a16) (w 0x111c2b38727116e 0x18c028868d0fa2 0x1043e186830fae 0x5f456380088083))) (q (q (w 0x1a2c3e8809502f2 0x18ea031c0410f96 0x11a431f8555065a 0x142c336866f07a2) (w 0x1f4c45b875d0a1a 0xddc4c886eb0dda 0xd1c46a82ad029e 0x1a1c3ea8191031a)) (q (w 0x1a2c3e886810fae 0x1f2c34787c300a2 0xc03187c90082 0x24c43db40b5800a) (w 0x1bac31885f5064e 0x1f040128a4f067e 0x1e540fb8169038e 0x1f5c0a78095016a))))) (q (q (q (q (w 0x1a2c3e882ad0d02 0x1f2c34787c300a2 0x26e452740b58082 0x17c3e085550253) (w 0x1f44156817b00ba 0x1f2446a80510d16 0x1a3c3e1834700c6 0x1043e586810fae)) (q (w 0x264418683f48257 0x3bc07881fd0f0a 0xd1c095800910b2 0x254460879511aa) (w 0x1a043eb86870faa 0x14434587d1055a 0x1043e5868f0f86 0x10605a80630f92))) (q (q (w 0x1f0c031c68f0f95 0x4ae0f481eb016b 0x1e540f181e50169 0x4ac3c281151182) (w 0x14402081cb038e 0x19045204041812a 0xd0455880518c7e 0x3b407583310f82)) (q (w 0x1f5434187d706fa 0x7d43ca81ff0ee2 0x1a3c3e58479038a 0x1a2404a80410392) (w 0x1a6c1c987cc816b 0x4b41c780f7156e 0x84c1d8802d0776 0x2ad43e980670f9e)))) (q (q (q (w 0x190432285d10baa 0x1cac558866f0c86 0x1acc01587290eba 0x1f44223856b0e62) (w 0x7d43ca85370d1a 0x7ec3c286830fae 0x1f540ff8771020a 0x72434787cb08f2)) (q (w 0x1040e281cb0d12 0x17bc3e7402d812a 0x3de199825700cf 0x3dc3e083410059) (w 0xdf405a8009007a 0x7d43ca868d0fa2 0x1040e286830fae 0xa54579402d812a))) (q (q (w 0xdfc3e8802d004a 0x1040e281c90d1a 0x165436f402d812a 0xa5413782cb047e) (w 0xb43018af3052e 0x1040e48027004a 0x100a01ec0ad012a 0x14b41ea80650bae)) (q (w 0x1a4c34c86cb08e6 0x3ec35686af0e1a 0xbb424b80d90c82 0x4bc25a865b076a) (w 0x1c44427802b0262 0x1c9c394872b0d66 0x134c2b489850e62 0x10dc21f86a88057)))))) (q (q (q (q (q (w 0x1f5c3ea830d0056 0xf43e8867f0d0a 0x41405682110322 0xb43e181c50396) (w 0x4743e380270016 0x1040e481150f0a 0xdea015c561012a 0x1bcc1a3803d861a)) (q (w 0x1a1439887d70faa 0x2b543e885650cfe 0x10dc21987c5087a 0x9c01687c30396) (w 0x2b3408a878509a6 0x724012811d0f8e 0xac3b881f30f2a 0x19604a8041038a))) (q (q (w 0x11a451c82d70435 0xa5425a82490572 0x1edc3e987c1052e 0x9ac4588537149e) (w 0x2b3401687c3020a 0x1dc40f98795004a 0x1c4439886f30056 0x15a4394875d0e4e)) (q (w 0x4543c284d300ca 0x4743e381c50396 0x19604a80410392 0x1943eb867d005d) (w 0x4140158771159a 0x2c01687c3038a 0x4543c2811d004a 0xae04a80410392)))) (q (q (q (w 0x15cc3e884330929 0x9c01587cb0d16 0x25402081c50392 0x3ac028865a8057) (w 0x1f1c09184d501da 0x1bbc427802b0392 0x1a1c3ea830d06f6 0x1f4415681fd0f0a)) (q (w 0x72c10087710d16 0x1f0c34087d7068e 0x7140fb8795005a 0x1252017c0950082) (w 0x15cc2f787cf1502 0x240e2868b0fa2 0x1040e4802f0236 0x1f42017c02b012a))) (q (q (w 0x11e434280658bde 0x72c0e4800715c2 0x1f0c04a8041038a 0xbc3e5802b005a) (w 0x36643e87c8816b 0xbc3e585210a4e 0x25402081c901da 0x1c9c38884b681f7)) (q (w 0x414096c0fb0aca 0x1f1c26981c50396 0x1e1401787cb0236 0x25402081c90222) (w 0x148429480d882d7 0x1c9c0f985650f2a 0x12dc22387110ee2 0x1f5c33f87d1130a))))) (q (q (q (q (w 0x1e143e384d302d6 0x2408880ed0236 0x72c0e48105016a 0x1f2c0158041038a) (w 0x254219838f005e 0x14a40f98794816b 0x11b42238aab0ee2 0x26743e887d3130a)) (q (w 0x7140e581050cfe 0x3b41e88433071e 0x10c41f487c901d6 0x1f2c08d87c709a6) (w 0x240888785005e 0xac05a87cf1502 0x36604a80410392 0x134c06c812d0fad))) (q (q (w 0x44408d87850f8e 0x2d43e78a810012 0x7240828433071e 0x25402081c50396) (w 0x2d601787cb0056 0x28e431f8a8d0f81 0xb43e180410c76 0x1f0c020809a81b3)) (q (w 0x1b3c3e8409b805a 0x19bc33685d10c82 0x1f241f487cf0136 0x12d41c7846d086a) (w 0x1d7406c87d3130a 0x1c9c39487c70e22 0x3b4075811b01f6 0x7240828ae10ad2)))) (q (q (q (w 0x25402081c50396 0x1f2c015802d0f86 0x36605a8437005e 0x46c3c284d30f8d) (w 0x14dc45e412d8222 0x7c43b88795055a 0x19ba0b5c1cb03f2 0xddc11483051186)) (q (w 0x1ca4379875d06ea 0x1e140e585670e62 0x1f0c01787cb02d6 0x25402081c5005a) (w 0x149c47187c8831b 0xbc3e580410a42 0x137426c818c8327 0x1f440e2816b0f0a))) (q (q (w 0xbc3e584790d0a 0x1f0c02080950392 0x3dc3e0416b805a 0x64c0b58337067e) (w 0x1a143e8812d0012 0x1040e480d908f2 0xac01687c3012a 0x2d421b802f0f96)) (q (w 0x1604236893481b3 0x10d431d858f0fa6 0xe3c2cc863f0f9a 0x12d432e865b132a) (w 0x1c44427830d130a 0x1c9c39587850f8e 0x44407680eb0236 0x11e43e88ae10ad2))))))) (q (q (q (q (q (q (w 0x1f5c33e867f0faa 0x41405a843701b2 0x1040e281cb0392 0xac01687c3012a) (w 0x1f1205ac02f0f96 0x3de05a80d99586 0x1f520c6c0b50929 0x6343e886850e82)) (q (w 0x26c2b287310de6 0x1e1407b87d701f6 0x72408880eb025a 0x25402081c50396) (w 0xbc3e5802d0f86 0x72423c8ae08137 0x1f2c04a81c50396 0x1f0c020809b005e))) (q (q (w 0x19a07dc02b005a 0x149c3e4851d07de 0x2b84004816b0a42 0x1040e281cb0136) (w 0xac01687c3012a 0x3ec34287d1087a 0xbc3e580b50f8a 0x1f3a017c0fb113e)) (q (w 0x1f0451880418bf2 0x1f5c1a3833f0f2a 0x24017833701ee 0xac05a87c50136) (w 0x1eda015c02d0f86 0x1f3c128802d8bf6 0x1f040b88a310666 0xcdc1a3833f0f2a)))) (q (q (q (w 0x1f3c2e78aec805f 0x18042fc866f0f6e 0x159c394875d005e 0x37c169406787fa) (w 0xa4c1228323064e 0x256481809f0f82 0x17fc3e78a130f99 0x1f4c04a87b70bf6)) (q (w 0x1a1436c87d50c82 0x99c17487d10d2e 0x19bc33685cf0c12 0x10c204ac2290532) (w 0x1dc43e8808d08b2 0x1f1204dc29f0542 0xddc1ba8067012a 0x1ca437986a50eba))) (q (q (w 0xbc1fe85670e62 0x25604f843080cf 0x554193863104d9 0xf342f58622816b) (w 0x1e54101803b070e 0x33c06687c1016a 0x14c128824b04aa 0xa4c14a87d5048a)) (q (w 0x1f4404586850582 0x10fc21e843b0ee2 0xac3d180950f8a 0x10dc01783fd0cce) (w 0x2464567803b80ce 0x2562ff87cc80a7 0x1f4434288d9118e 0x23ac0468771088e))))) (q (q (q (q (w 0x14c3e2809b0862 0x19c21b803b0f6e 0xbc1fe85611232 0x26e2fd87ce80a7) (w 0x86a05acae707da 0x3ee1ac80f786aa 0x58c3ca87c10666 0x2b943e4899b02ae)) (q (w 0x8cc1bb86eb116e 0x1edc14982970532 0xf4402d8061016a 0xff401587a300a6) (w 0x5cc3e4402f805e 0x14e29b85270f2a 0x10dc3db843115cd 0x17c02980670076))) (q (q (w 0x2b9a017c02f00ae 0xee2b384371386 0x10d422c83a70f75 0x21c4bc87c51386) (w 0x1cc436181bb00ee 0x1edc01587a307fa 0x28ac1d2839080a7 0x137c3c281190992)) (q (w 0x1f4434287d511b2 0x15842b484cd0bea 0xc1c1fb406787fa 0x1bac3ea8a4f06ea) (w 0x1af441f86850dc2 0x10ec0dd87d10dea 0x270c3e28087087a 0x1f0419f8067086e)))) (q (q (q (w 0x14d43ca87c902ea 0xec29b85270a66 0x1e8c1fe814f00a6 0xea033c7b70056) (w 0x24643db83fd00a6 0x57c34e403b80ce 0x29743ca405382b6 0x5840a980b58f92)) (q (w 0x2d2088c02b0f46 0x44434e815d02a2 0x1bfc08c84c90742 0x236426f84d70f0a) (w 0x10f43e886850faa 0x10dc4e187c50872 0x15942b384cd076e 0x2c01587a30ac2))) (q (q (w 0x151441b87c4816b 0x6f428e8077010e 0x54406d87c90f2a 0x4b601587a302ba) (w 0x1edc4e1845112f5 0xc1c1a1837482a3 0x1edc0a88ae682a7 0xdd4174866c82a3)) (q (w 0xa7434b416b8686 0x3e43e8418d8536 0x1f54145868500ee 0x91434b830b044e) (w 0xddc35a8379068a 0x444349816b031a 0x1b0c3ae812d02a2 0x1cc439486f30daa)))))) (q (q (q (q (q (w 0x19c48c803b016a 0xee00583fd0f6e 0x19e19f8893149d 0x2d629389351231) (w 0x1bb419b875d157d 0x3e61fe86b50666 0x6f4385810909c1 0x3e412987b70106)) (q (w 0xe1437f86930e32 0x57424987c111c2 0x1434283816102c6 0xac3d186a30e3e) (w 0x180c348865507fa 0x110c1b886670ac2 0x94c57940f98882 0x293c35a87c1025b))) (q (q (w 0x3e61fe80f90de2 0x1f040a8c12d0665 0xff44758aef066e 0x199c2b086030d22) (w 0x4b435a419386e2 0x22ac39887c10de6 0xff40c980f90ace 0x6f4009828a81f3)) (q (w 0x1edc009c6930106 0x94c0b0815d0d2e 0x14341a2830b048a 0xddc1bc86b502d6) (w 0x1b5436188b70eba 0x1c9c39487c10de6 0x1e8c2b388ab0e62 0x1a143ea83fd0056)))) (q (q (q (w 0x1a5a0c9c0f90fa2 0xc2c0b0815d0026 0xde40b5850d068a 0x1b0c45b875d06ee) (w 0x1c9c39486f30daa 0x253c26440138e62 0x1e140048113120a 0x133446c84df0706)) (q (w 0x1eda0dfc7d50ac2 0x91400981f584a6 0x1f0456d802b0f46 0x6fc4758565067e) (w 0x1a143ea8193086e 0xf4405a80f90fa2 0xfa43e483ed07c2 0x2c443401387fa))) (q (q (w 0x99c34b87d30d26 0x19b433782290c82 0xccc19a833706ea 0x1bcc394875d02d6) (w 0x13c4262400b8e62 0x43c08487c70f0a 0x1a4c04181bd020a 0x2c12987b7031a)) (q (w 0xfb41f0801302d6 0x1d7439886c30de6 0x5740b0814f0e52 0x58c3e0850708d2) (w 0x1c9c45b83d11336 0xac3d183e90f92 0xd4c0a887d08027 0x1f0400987c30d1a))))) (q (q (q (q (w 0x53c0ab81630f2a 0xf4401587a31336 0x1c9c45b83e90f92 0x19fc09687d08027) (w 0x1dc404c82928107 0xa6415082ad0f6e 0x20c199833706ee 0x19fc3e887310de6)) (q (w 0x1432041c6830f86 0x4c3eb8083029e 0x1c9c45b89d30f82 0x1e8c1e883e90f92) (w 0x26449940138056 0xa8415687b70ee2 0x266c0a780f90532 0x19f43e887c30fae))) (q (q (w 0x4c3ea86850d12 0x1c9c45b89d30f82 0x1f241e8802b0f46 0x10dc0df401387d2) (w 0xa5a041c5670aca 0x2d610f85970b86 0x3e62b388b90a11 0x4262a8854d0719)) (q (w 0x211a096c5291409 0xbc419a415187c2 0xee43ca41938666 0x7de2a8854f037f) (w 0x76442280e90961 0x41401587a3023e 0x165410f87850996 0x17f43e686010f6e)))) (q (q (q (w 0x11a416685f90f9e 0x15dc32086290c56 0x13a439e87d50f96 0x1f4c1c384f109ca) (w 0xefc2fe87cd10aa 0x17cc3e8867f0fae 0x20fc1e485f90f9e 0x190431441fb8e86)) (q (w 0x1ccc3ea85790403 0x14ac3e586f509ea 0x108c28385270a5a 0x7ec3e3846d154a) (w 0x133438888b70e86 0x21543e983b1070e 0x1f5c1df85fd0f9a 0x1f3c2f987d10cfe))) (q (q (w 0x16820fdc3c90bf2 0x13d439b87d50c82 0x14b429587cb0dea 0xec41c384cd0a4e) (w 0x17f43e688550fa6 0x1f4433f87d7077e 0xf242fc87cf0be6 0x1f420fdc1fb0e96)) (q (w 0x8c62f982278d16 0xd1439c830b0d3d 0x54c33685a10cb6 0x1cac379875d109e) (w 0x77c2b287310e52 0xac34687a30f86 0x1f4c1d884cd0c82 0xefc2fe87cd10aa)))))))) (q (q (q (q (q (q (w 0x17cc3e8867f0fae 0x1f2c1e485f90f9e 0x17cc3e886cf0462 0x17cc34287d08497) (w 0x10fc430873484cb 0x17f429a853303de 0x215c3c2426b8be6 0x1dc413587cb09fa)) (q (w 0xa6415f82c10f86 0x18043db83b1099a 0x9943ea86410496 0x17cc3e8867f0fae) (w 0x17e43e788550fa6 0xf241df85fd0f9a 0x1e5402b8a1884d7 0x16f429b82931232))) (q (q (w 0x22142c787cb0b7e 0x1f2413586230d16 0x19fc3eb824b03f6 0x1f3c3e687d10f6e) (w 0x17e42fe85f30c02 0x7ee1e283bf0792 0x2940048a971419 0x17ec2fb87b70f9a)) (q (w 0x10bc02d83e90f9e 0x14dc3e4879510de 0xefc1e483890a4e 0x14840fd87c5078a) (w 0xb94134834c8497 0xde41bb88810162 0x1bcc36186ab0dce 0x149429487310dfe)))) (q (q (q (w 0x156c22382ad0a46 0xfa41fe87710f92 0x1e8c3e180770132 0xac341886f085e) (w 0x17d42f787b70f9e 0x92c3eb867f0fa2 0xefc1d88389099a 0x2c60fd87c5078a)) (q (w 0x111c0ee80130ac5 0x1edc3d180990ee2 0x1cfa125c5f51146 0x10ba134c021051a) (w 0x1f12135c6230b7a 0x9ac3e8824b085e 0x16542c787c504d2 0xf1426684330f9a))) (q (q (w 0xf2405881fb0f8a 0xc843e0424b877e 0x6ec2dd866f05b6 0x1b0c39d875d0c76) (w 0x1cc439387290ca6 0x1f5c2f585650432 0x19fc2e781dd090e 0x1e8c3b880090d0a)) (q (w 0x26404f83d10c46 0x1c1c03b8269114a 0x1f4410f886f085e 0x16042fd85ef0f6e) (w 0x16542bb824b0f9e 0xe241c384cd0b1e 0x1f141e283bf0792 0x92e3e680b103f6))))) (q (q (q (q (w 0x1dc40ee80130ac9 0x10bc45280990f46 0xefc1c484cd10de 0x2c40fd87c5078a) (w 0x17fc3db85f70f9e 0x2ab43b840b18496 0x1e8c42a80990fa6 0x17d445187cd0f6e)) (q (w 0x1f2434587d10be2 0x1dc3e2842f07d2 0x1f3c2f782268497 0x1f1c437824b044f) (w 0x1f2c27e84e90f0a 0xf140fd87c50162 0x13341c483c9077e 0x129c24e8a7e8163))) (q (q (w 0xe340fdc707094a 0x160413486230812 0x1f44058858f0b2a 0x242fb87cd0bde) (w 0x16c2fd87b7014a 0x17e43e28433085e 0x12144cc424b8f9e 0x9ae28184ff0226)) (q (w 0x7ee135838b03f5 0x1ad437f82a514d5 0x53c29a8533088a 0x54c0dd856510c6) (w 0x1d4c37986c30e5a 0x165c32c828f0eaa 0x7ec3e985810c82 0x1f5c3e187cb07fa)))) (q (q (q (w 0x133433f868d0d16 0x22943d180770162 0x10bc02d80a50012 0x1edc21980990ee2) (w 0x16642fc87c50bf6 0x1f4412585a30faa 0x1f3c2fb87cd0bde 0x92e29489a483f7)) (q (w 0x9ae253849d0c6d 0x9b62bd8a1b071a 0x15ec1358a850719 0x156c29380128517) (w 0xa6e5548784851b 0x13344ad84f70f8e 0x170c1ae8332853b 0x1e5454f87c1029e))) (q (q (w 0x235433e887f0376 0x1cc400987d70d86 0xa743e5855b051a 0x17c43e6828b0fa6) (w 0x1e8c05884cd0c06 0x25dc3e4842f0056 0xa2e219807703f6 0x149c146c0130105)) (q (w 0x19fc34587d70f96 0x1f2414587d10d0a 0x7ec21783ed12ee 0x1e1427b87ca8517) (w 0x1e8c145812b03ba 0xff4146412b8056 0x1f5c3e187cb0a4e 0x1a1433f868d0d16)))))) (q (q (q (q (w 0x2643db85f50fa2 0x1f241f6812b0ee2 0x7ec4bb842f0866 0x1edc0458aea8257) (w 0x1a2c3e583fd0c02 0x17cc3e8868d0f86 0x94c0058ada8517 0x1f040a7815d02c2)) (q (w 0xac3d1887f0376 0x1a143ea86010f6e 0x149c2b287310d86 0x1f0c1fe867f0fae) (w 0x1f4434587cb0d1a 0x94c3e0415d8be6 0x1dc212829313a6 0x1c9c45b828b02ba))) (q (q (w 0xac3d185270aca 0x1f2c1fe867f0fae 0xb0434687c30d16 0x17cc3e886010f6e) (w 0x14dc18189168517 0x1e541b688ff0602 0x5bc077821b0f82 0x241268253043a)) (q (w 0x1f5c05a8293052a 0xa3657287c307fa 0x1c9c54a85350ac9 0xa3403b81bb107e) (w 0x146c3e9814f0c82 0xa2c3e4826d0a32 0x7ec05884cd0582 0x1294248802b0f46)))) (q (q (q (w 0x1f3424e84a70952 0x1f5430087b70bfa 0xff433f87d70d0a 0x1a343e1868b0f96) (w 0x4ac3e285f30fa2 0xbc0ae428d8716 0x1ba40a7851b0f92 0x1f2c146877100fe)) (q (w 0x1a3434587d70f86 0x1f142f987d10cfe 0xe2c252849d0256 0xac3d181fb099a) (w 0x46401780088257 0x1fc0ae428d8226 0x10bc2e582570f8a 0x141c0b183d10f82))) (q (w 0xa342658469134a 0x177427f85030f86 0xe340fd86850d1a 0x22dc2b080b10256) (w 0x77429385650e4e 0xa76266802b0f46 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(5,32246465224706708190571591884262018668929113800714),(9,106696374483062397963304992),(10,846849518089030855946956030024),(21,159),(22,1425515),(23,76424447533121),(29,7453268306339245596737),(30,96718529974003136037388313),(32,1917007),(37,19109802627395240610011181250073182240),(40,945853786672275573),(41,1842004685268148230),(49,1581152),(50,1966187),(51,37781330205425513064038426),(65,871584748695594677250365816864),(74,1884207),(77,1916975),(81,136343804387353),(83,932356186829086879),(84,62871780463815627174445190),(88,1777865),(90,71032915212461105579409543),(108,2072782),(110,846853145309220565352855535686),(123,851283145454321821),(124,240188176272891670371462545434),(125,103916399558813),(132,123709890822301),(136,909837086226604043),(148,309517654212968340240143351840),(149,119311307505862),(150,29319808829428677921341469),(168,1058459725644292241),(169,11806479223652350337056),(174,8670591261425751678990),(181,114859759342597481028821024),(196,981886983952629915),(197,123709286916303),(198,1747432393037717551),(201,102816485294234),(223,138548934615101),(250,129205167022126),(251,1013431425951080509),(253,128657424777414),(256,13651153631026661310546),(265,222104838832168),(275,1917153),(280,1843279),(293,29319808829438021958082586),(302,8633913992245169733770),(306,2039887),(308,11879637135),(309,133605831155925),(310,73451135930705171090972872),(312,103915594293390),(325,1058425633132707919),(326,7932789085459612180545),(333,376368531917773310171357110286),(334,596752690836004702249485557777),(341,96718677800186443045756969),(343,33851841631294956146851856),(354,106114953126033),(360,1801471740275482642),(367,133055068405939),(368,1974396),(381,1135043461982617785),(396,136352328261784),(397,1884239),(398,11806208971939372072977),(432,106115557032093),(434,1139514621117661341),(441,11806479192865622130736),(449,972895730972352647),(456,1884366),(459,22655951782508290068738028401548017527443528810583),(470,8486475169637500305608),(487,1139545412208287850),(489,127007620407462),(498,1139539913509396685),(510,6510092321),(512,120410617782426),(553,116562259992721),(560,1013426478418329745),(568,916177787583101432530488442964),(586,1687665),(588,1058448728716075162),(589,10551929440923711389721),(592,133605831123122),(626,136903762043084),(631,1121523315976560841),(632,119311441690777),(635,123709622419609),(637,104576031414278396255133725),(674,121510733349021),(681,139103053611165),(684,1135030266232520860),(685,12987016787981636993041),(706,13651113095330674655303),(720,931039717331005828323848421448),(724,9187573052624927908041),(740,8670987647470515396778),(748,14610325769466728251436),(754,8670987641972487217325),(755,8892375592454766067885),(770,936862535503929483),(774,931027628072796158036596424736),(776,118761349890134),(792,3383611),(793,83022926962826),(803,1121529913046376658),(804,1121531013698519208),(805,1139544311555875029),(808,1135041812513849533),(815,2892063),(824,9150688574425945243852),(828,136355885326525),(841,213856219643910),(842,936862532081139847),(843,213308745809960),(844,220457719136328),(845,222652312666118),(846,224851335921670),(850,3547451),(851,37782916774058281973399612),(853,3547409),(857,3547417),(858,96720338155778461678305312),(859,3416349),(864,128105185640615),(865,3547423),(866,218256548134952),(867,216057524879400),(870,3285323),(871,1974392),(872,32038452888361113923944458),(873,3350827),(875,932356186828841099),(879,1884273),(880,3416379),(881,1562782060006162458),(882,1418702609883824188),(884,3579064710499651502097),(889,3547457),(890,222656742391880),(892,1022601344229814078840305811543),(893,106115288629401),(894,1950155949793050656),(895,224306009833544),(896,133605831188693),(898,70730683825120790760251596),(899,8634058125577939419334),(901,123623216985036756824997898),(902,3187027),(904,3383639),(906,3449175),(909,931004360309561246478112858200),(910,2842911),(918,3514721),(919,986403780672577675),(929,3383667),(930,3416435),(932,9003105606939157643476),(934,37783396492999085485949016),(935,113808983597127),(936,36573843362462369216593952),(939,134156727500883),(940,1558330689328922698),(942,3416445),(947,136352328261805),(951,864786795631353905),(966,9150621011629736509529),(967,9150666047626010296409),(985,5801383230797183359292692140400662),(988,15436726385),(989,16108011694),(990,16108044462),(991,1080943079768596527),(1009,6420237140058287759494),(1048,2072688),(1049,14832836817),(1050,1966310),(1051,113813011112078),(1052,968358042658816138),(1054,8855148803293056737310),(1055,3383583),(1056,2629919),(1057,1292568831210160160),(1058,10551947470165694996502),(1059,932357836364963985),(1062,19647110820264355939139598),(1063,3449209),(1064,4612208486017445355549),(1065,16108011627),(1066,1094503917638443206),(1068,87971601735822),(1069,1062978718232862859),(1070,131956831895610),(1071,3088737),(1073,12986944725439260139551),(1074,94018378809487),(1075,1058466873409683663),(1076,9150666051479267770566),(1077,113809252556943),(1078,119311240405195),(1079,977397681265098894),(1080,954876934080757899),(1081,1589837196700614712),(1082,8486466158039661658246),(1083,131956832206944),(1084,15975290227836303171598),(1085,1058448728514674830),(1087,10551947470165694996494),(1088,86441775180659589822799886),(1089,1008885485730537503),(1090,1044962120431952007),(1091,1094477525801844870),(1092,1013423728900579470),(1094,4206091864026900660242),(1095,1094498968695120022),(1096,102266997989522),(1098,1974336),(1099,119311173296331),(1100,19647258394216945615552526),(1101,842269349062525062),(1102,3121505),(1104,1013428124329910414),(1106,87420771614766),(1107,7969714099905478328377),(1108,2892097),(1110,1292586425543950368),(1111,3121473),(1113,120407060603014),(1114,102814874558598),(1115,3383643),(1116,2892123),(1117,3121499),(1118,29319845686888028388589600),(1120,87421711769734),(1122,1013431426891784399),(1123,1040449725382910154),(1124,1094495120471548102),(1125,309521584070535900715876286496),(1126,1414228693312036890),(1127,963857192078991494),(1128,2810143),(1129,3088727),(1130,6241869853),(1131,139103053766856),(1132,136354475982937),(1133,2892119),(1134,1843324),(1135,106114953126063),(1136,213310893555784),(1137,990912328437547147),(1138,788217906391629963),(1139,720663361889706131),(1140,102815008776326),(1141,29319845722916825407553568),(1142,1062978718233223343),(1143,1094504467595583658),(1144,3416411),(1145,2842967),(1146,1544785255830536218),(1147,1085494517078286505),(1148,121508719665298),(1149,990912328639307915),(1150,126457662914590),(1152,121508115734677),(1153,932347939015483531),(1154,118211795427475),(1155,16108044391),(1156,9298167939323382202461),(1157,129206173802669),(1158,1135039063399211180),(1159,1080987070167130256),(1160,1040445877024571527),(1161,1089974476467503274),(1162,1053962173599539338),(1163,37783211921949166198521888),(1165,102816753819802),(1166,1135043461982617789),(1167,1918659564040838266886),(1168,977373487780929670),(1169,9298167940976341516444),(1170,132505379938511),(1171,936862532349649030),(1172,129207784136843),(1173,1058466322848465038),(1174,129207784038539),(1175,13872496541113814548536),(1179,94018982895755),(1180,1139531116342493384),(1181,986406529451647123),(1182,990912328639144083),(1183,96218677321870),(1184,1085481323140268174),(1185,716156463526002822),(1186,87421443301514),(1187,37782510927659965920575517),(1188,14020088508102268911676),(1189,1094495120404332698),(1190,1040449725315760270),(1192,1013431426891808968),(1193,118211594215559),(1194,121510599164104),(1195,968388282987135177),(1196,8855301946026721869968),(1197,123709622509772),(1198,968389382498336903),(1199,1089973925570625682),(1200,121510196502728),(1201,123709890977992),(1202,1013431422864801934),(1203,720663361889640587),(1204,1013397337668722827),(1205,977398780709625990),(1206,932353984919879819),(1207,1094495120471548054),(1208,309521584070549411513952895005),(1209,1094498968963555482),(1210,91819623989391),(1211,1058466322915647686),(1213,1966127),(1214,133056142303399),(1215,8523206506205483950226),(1216,968387729405624455),(1217,1544788004408262688),(1218,29319698144468883111936022),(1219,138542827675707),(1220,1058448728581586990),(1221,134702725243050),(1222,29319698112917294823981078),(1223,29319698112917294823981070),(1225,10551803340134145040406),(1227,623994928667413969166757707983),(1228,1040449725517127830),(1229,12765709902292852490266),(1231,1013413832088191132),(1232,114363102093451),(1233,105559626096671),(1234,29319845736440270149648410),(1235,32039412254177976394006534),(1238,1040455772025503878),(1239,134156727762995),(1240,26599578134303431016497166),(1241,12986944725439193096224),(1242,1873550777474809888),(1243,1067455377946534026),(1244,1445724207111176252),(1245,8966176068551625236614),(1246,6862999541770848927915),(1247,1058459725509836934),(1248,118761685926023),(1249,114363102478471),(1250,932356186828890247),(1251,29319845686869884500393998),(1252,1562802403186180128),(1253,29319845722928921511723030),(1254,70126220951341723301773511),(1255,8560329705974331457736),(1256,1040455772629418119),(1257,12765561280205473407007),(1258,29319845722928921377816598),(1259,9298276039463033012434),(1260,9335110967620082966728),(1261,36574286156395326617550880),(1262,8707921672962785788108),(1263,8670983144970466771151),(1264,98416425255046),(1265,1040450275608510671),(1266,7969961829223145488518),(1267,10551893412126692425745),(1268,105561236906009),(1269,9298240006267967611082),(1270,76171182140359338062610634),(1271,76171182131347190535807180),(1272,87420973490319),(1273,1058466873409659034),(1274,720663361621205127),(1275,121510263660744),(1276,869298643810885777),(1277,103916265373864),(1278,118761685434451),(1279,12765709898993713274909),(1280,968389378673074311),(1281,8966104026902922125513),(1283,972895731106177177),(1284,8929206035155875692742),(1285,69823804983961881857605799),(1287,8929215044004330766538),(1288,76171477315286115515269330),(1289,1094504467595583690),(1290,1139544311555596466),(1291,116008611299462),(1293,1085496717980950733),(1294,62871706699349633019265160),(1295,1715924790516842528),(1296,37783211944482009621430304),(1297,134702188298408),(1298,134702658117778),(1299,127008761258150),(1300,73450951463264434129682638),(1301,1040450275608019079),(1302,29319845686869884500394006),(1303,846779545692643467),(1305,118207768879242),(1306,11806479192865622130720),(1307,1044962122310992040),(1309,8929264583050610270409),(1310,534854176828936409132123234440),(1311,116008611340426),(1312,134154512908402),(1313,1040450275608092807),(1314,1589839395187032124),(1315,37782916796576829731733536),(1316,37782916796570231252451357),(1317,1085496717980852429),(1318,990912328638898323),(1319,11806479192865622065184),(1320,33732710196051333412383490617016590368),(1321,14314966168713455632424),(1322,1094498968963268755),(1324,130306826453197),(1325,102266595254418),(1326,986399382491603098),(1327,599234011523580212577161568458),(1328,1044962122311327951),(1329,1058466323519676623),(1330,73148129640483477639520461),(1331,1058462474557808840),(1334,8929215044004330725581),(1335,1058470171206344843),(1336,1040445877025063113),(1337,1288114707726852110),(1338,1589839395723903036),(1339,14020088512500852293692),(1340,1697910392007360544),(1341,4206114382025037512722),(1342,121510599155912),(1344,1058460275534053515),(1345,1094495119531794579),(1346,1058460275534569670),(1347,1085485721589465289),(1348,1117015867454570701),(1349,914318695957905547),(1351,1094477525197996179),(1352,12987052816778589241376),(1353,1040445326933213319),(1355,1094495670428213395),(1356,1089990971155439762),(1357,1040450275608486035),(1358,1040449725315375251),(1359,9150666051479267909830),(1360,130306356682952),(1361,12618090910408166268950),(1362,12618090910408166268998),(1363,8965964399367460831366),(1367,869298644482097320),(1368,37783211944479808718872593),(1369,1117024664621359281),(1371,74962367014719950362837190),(1372,116009685147786),(1376,1966159),(1383,1425487),(1384,1687726),(1385,10671497359),(1387,120410953375858),(1390,2039872),(1391,8892389100502855794830),(1393,1917134),(1394,14698504331),(1395,1687599),(1400,1062978720179503218),(1401,1425521),(1402,1966254),(1404,1094503917571096746)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536394,get4 s2536394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x286c3e985770401 0x1d0c14e87c904da 0x77421f85690e4e 0x1f3401587a3099a) (w 0x132c23487d50bfa 0x140c34687c3051a 0x1a1427f867f0fae 0x2a143e285f30fa2)) (q (w 0x158405881fb071a 0x24414a42018256 0x1624017800904db 0x188c3e48a1b0906) (w 0x8043b882c10516 0x13fc281828d0996 0x17f43e684cd0ac2 0x177434286010f6e))) (q (q (w 0x1a343e1867f0fae 0x2a143e285f30fa2 0x7ec058812b071a 0x80634587ca805f) (w 0x1f142f987d1005e 0x7ec095838d150a 0x120c3e4402f8162 0xa34004815d0996)) (q (w 0x1f0c442825500fe 0x1e8c27f85030fae 0x19fc346861b0b96 0x2c4266802b0d0a) (w 0x18043db85fd0f9a 0x1dc4202840f0716 0x1f4422d87cb08be 0x1ba2095c02f0be6)))) (q (q (q (w 0x7ee3e487a302c6 0x1464232828b0f91 0xbc41984cd0ae2 0x4ac1c6849d0836) (w 0x1dc539428d8162 0x1f2414986c30a36 0x218c14585c30e62 0x11943e1858f03be)) (q (w 0x1a3430d87a30f96 0x133401585710c42 0x106c0178833086e 0x17cc3e885fd0f9a) (w 0xe3424e86010f6e 0x4ae14680b10256 0xba146c2530665 0x2643db429d8ae2))) (q (q (w 0x23b430c82928543 0x15ec13542a384a6 0x21fc03b886e85c7 0x1cc447686c30f82) (w 0x17d40ee855b0f6e 0x103c22687d10ee2 0x13341c6886d0896 0x4ac3e2802f0162)) (q (w 0x1f02172c02b0f46 0x23b439882e790f2 0x119c0ee86150ad2 0x1f2c21b80990ee2) (w 0xec3f142e980ee 0x1a342e587d70f86 0x1f4422c86150cfe 0x10d417487b70bea))))) (q (q (q (q (w 0x218a01dc7cb0f46 0x1f0c0ee85270026 0x19fc34687710fae 0x1e12174c43708b2) (w 0x4c3ea81d909f2 0x133429385630e9a 0x17c43e682e30fa6 0x1cc419b86fc85db)) (q (w 0xff4431867b0526 0x2a7c3e185bd0b86 0xbb43eb867d0d06 0x17c42fa87cd0f6e) (w 0xec21482e90fa2 0x1f2c172838b094e 0x10dc05884cd053a 0x4ac3e2802f1066))) (q (q (w 0x2bca01dc02b0f46 0x112c00487d1014a 0x21bc1c6805701e2 0x298c1f488670a3a) (w 0x1f1401788330162 0xec3e4412b8256 0x17bc418403b8256 0x1962095c03b0f9e)) (q (w 0x16642d187d50c82 0x1f443e985810b1e 0x1f3c2fb87cd0bde 0x274c2dc8328853b) (w 0x187c14a42e582c6 0xad414942e98b12 0xba42ca897f0436 0x29400442ed91ee)))) (q (q (q (w 0xb6c1768305813e 0xb3417287c105ae 0x1edc14e826b0c76 0x129c2fb87cd0bf6) (w 0x2c4225838d093a 0x4ac3eb85270d4a 0x1c9c45b872b109e 0x77421b85690e62)) (q (w 0x11543e584590ee2 0x1f1401785ef0fa2 0x133401d87cf0bf2 0x1bcc19b803c8257) (w 0x1f0c39881b10faa 0x15a43c2821109ca 0x4e40918299057e 0x7140e482930396))) (q (q (w 0x1c02f806100aa 0x229405383f30006 0x1334282812b0f46 0x17ec3db8833086e) (w 0x12a422a87cb08b2 0x17bc3e8844b071a 0xec3e785f90f8a 0x165201ec0b1005e)) (q (w 0x3bc004821f05d2 0x146428d863b0852 0x186c2c740a78e36 0x17ec3db80a70b02) (w 0x7742b4872b109e 0x11643b8802b0f46 0x10dc22a87cb099a 0xf43e486850faa)))))) (q (q (q (q (q (w 0x112c1c684a7093a 0x1f3405885f90f8a 0x1f3c2f787d10bee 0xbe01788330076) (w 0xfac053c09f0869 0x1f1401e87c9005e 0x1f3c2fd85f90f6e 0x127447d402f8076)) (q (w 0x20cc058844b071a 0x172201dc09f0862 0x298c433848b0af6 0x1f343e783a304aa) (w 0xec3e885f10bde 0x1c01784311066 0x1274244403b813e 0xbc2c68296807b))) (q (q (w 0x1f343e782550b9a 0x27c3e885f10bde 0x4ae31082928247 0x1e8c3e989af05c9) (w 0x1c4445b81c9154a 0x1cc439381050d4a 0x1f5c293856313aa 0xbc1c784cd0cfe)) (q (w 0x1f0424e84a7086e 0x954128805d0f9e 0xbc1d187c70256 0x11543e587c9013e) (w 0x4e6058844b071a 0x84649f8223052d 0x1f342fb87cf04aa 0xc21881230272)))) (q (q (q (w 0x1f4a01dc03b013e 0x220c528412384d6 0xac34587a30f96 0xa4c15f82c10f86) (w 0x1f44030805f099a 0xfb43e487cf0bde 0xee04f803b07d6 0xa6a09cca810f9d)) (q (w 0x6ac3ea81cb09f2 0x27fc31487950c82 0x11b438988f10e8a 0x12a453187c9154a) (w 0x1f4c1c687d7094a 0x15dc2bd85dd0bb6 0xe3c0588a6f0b96 0x15c03b87cf07da))) (q (q (w 0x4e404e87a3009e 0xbc3e683a30f8e 0x17ec2ff85f50fa2 0x1814266803b0f6e) (w 0x1edc2fd87cf07da 0xac3d141398076 0x15a414ec1dd0537 0x1f4c55287110e4e)) (q (w 0xbc1c784cd05c6 0xe3453187c90f9a 0x116422587cb0ee2 0x1f1c09c843708aa) (w 0x1f3c3e687d10746 0x1edc2fd85ff0bea 0xee01780b10076 0x23d209cc5270ac5))))) (q (q (q (q (w 0x86a172caa508da 0x236c43142e9843a 0x21140ef853885db 0x269c366810f0e46) (w 0xc9c1fc804d07ba 0x1f0c0b182e50a1e 0x6441ae83630f82 0x1c5c35286c308da)) (q (w 0x1f5c552871311e2 0x384446404d866e 0x19bc1ba822904ce 0xcfc5278325134a) (w 0x386293816b02c6 0xa520c8c029052d 0x8c01489c30c42 0xc26312897c85cb))) (q (q (w 0x1f042e2829501c2 0x10c415186150c42 0x1bcc009802b0f46 0x1ca43ae87310d4a) (w 0x1a343e183fd0aca 0x38633f87d70a4e 0x444129800b0d69 0x22040dd87c1029e)) (q (w 0x2406a80e100ee 0x1f5401587a305ca 0x1b0c37980130d0a 0x1f0c1fe85650e62) (w 0x19fc3eb85270d1a 0x2a9417187d28017 0x1f341d187c709fe 0x1c4400587b70bfe)))) (q (q (q (w 0x149c1fe85650e4e 0x19fc34687d70f86 0xe3c05884cd0d0a 0x2e2b0803b005e) (w 0x15ec27f86610e91 0xf443ac401385c6 0x80c2548431035a 0x10dc27f85010132)) (q (w 0x15a433e804d0ee2 0x148c3eb87950ab6 0x12c290852711aa 0xac3d185b10836) (w 0x2406a85f50f6e 0x23c4236803b074e 0x2a9438887270e26 0x158428280130fa6))) (q (q (w 0xe8c3e384cd0162 0x2c3e885f10f9a 0x1d32026c02f071e 0x1a0c3ea87d70a4e) (w 0x1341fe87c30d12 0x1f341d180130fa6 0x141400587d10be2 0x158401780b1099a)) (q (w 0x4e15687708017 0xd1c3db88eb108e 0x1f0c3ca85f507fa 0x14842a487d10fae) (w 0x283c342867d0d12 0xfa42b084cd09fe 0x2c3e48a63071a 0x286c4f5404d8162))))))) (q (q (q (q (q (q (w 0x12ec2bf886713b2 0xfa4017804d0746 0x2c3e48a63071a 0x2ac43b8404d8162) (w 0x1edc1a0863f108e 0x1f5c3ca87c10c76 0x5bc0c080ef0bfe 0x252c3e689d90012)) (q (w 0xfa41d18481074a 0x242438a5881c3 0x17c43e683a71426 0x38427f86850fa2) (w 0xfa4531838d009a 0x13342b0800b0f92 0x2e01d802f0162 0x1dc0ed82e70e2d))) (q (q (w 0x1dc425984990f92 0x3cc07884870862 0x28441f0884708d2 0x2c426682e3071a) (w 0x15c401587a3071e 0x1a3c3e186870d02 0xe8c3e385f50f6e 0x17c43e683a70012)) (q (w 0x2c3e5868b0fa2 0x196a026c03b005e 0x13dc3a58785061a 0x133455283970e22) (w 0x1a3c3e18571071e 0x17c43e683a30f8e 0x1904017868b0fa2 0x1a043eb804d0fa6)))) (q (q (q (w 0x2c3e586870faa 0x1f241f48a5e81c3 0x1f341d1804d01c2 0x1a2c2b687d10be2) (w 0x2e017800b0f96 0x89a026c4a512a1 0x190453a40e18016 0x18ec29b87d30106)) (q (w 0x3bc1fe833f0f2a 0x1f543eb87c302de 0x1a1433f868d0a36 0x129c24e893d0f82) (w 0x1f4405883df071a 0x1f341d380090bde 0xbc00587cf0bee 0x20e07087cb0076))) (q (q (w 0x44628e80f10a31 0x1f341d380090106 0xbc00587cf0bee 0x1a1427f40838076) (w 0x2c40708083094a 0x1f341d185ef0fa2 0xbc00587cf0bee 0x38616c87d28107)) (q (w 0x1f4c3e088870c75 0x1c9c36186f91102 0x10c42b280770e62 0x129c24e83f30a4e) (w 0x2a243eb87c307fa 0x1a343d187cb09fe 0x1334015868b0cfe 0x17bc3e8803b0162))))) (q (q (q (q (w 0x1f341d187c7074e 0xbc00587cf0bee 0x2a9201dc0830f92 0x18dc39387d30e22) (w 0xa543eb858d0272 0x10dc1c7867f0c42 0xe343e584a7093a 0x1334215844b08aa)) (q (w 0x1f442fd87b70162 0x1f341d187c70bde 0xbc00587cf0bee 0xea041c0830f92) (w 0x17bc3e880830d0a 0x1f12005c00b0f9e 0x1e8a01dc00b04ca 0xccc0a781690dd2))) (q (q (w 0xd1c3e0879504a6 0x1bcc1bb8a4f066e 0x10fc0f785690e62 0xafc16087c30ee2) (w 0x149c33440838532 0x1ca428d875d0f92 0x10fc3748569029e 0x3bc1b6830083df)) (q (w 0x86c18c816f0302 0xea4278821d0012 0x2b942de89cf0b22 0xa2c3e485190a36) (w 0x77c32081ef0ee2 0xb8c3d187c30fa6 0xac34685cf0bbe 0x19fc3eb80830c46)))) (q (q (q (w 0x17e43e7802f099a 0x17cc3e885fd0f9a 0x2c3e286010f6e 0x12a4252803b0faa) (w 0x2c41c6849d094e 0x8c014829483df 0xc343c284f10756 0xb8c3e986410cb6)) (q (w 0x17e43e7802f099a 0xec3ea85fd0f9a 0x1edc16080b1071a 0x1f142f987d10c02) (w 0x1334431885f0016 0x17cc3e8867f0fae 0x2c423284370f8a 0x7bc44a800b0ac2))) (q (q (w 0x2c3e285f30fa2 0x89e10e859083df 0x232a0f7c1ef0535 0x1f4c0ec8265867e) (w 0x223c3d187c313d2 0x12fc3c2802b0d1a 0x94c4b587c109e2 0x161c14a82910046)) (q (w 0x1f5c0f780830b16 0x2c4266838d0cfe 0x1f342fc87cf005e 0x1edc2f987d10bfa) (w 0x1f5400587c50c02 0x1dc0ae40b18076 0x171c14a87c904aa 0x188c2c585871436)))))) (q (q (q (q (q (w 0x18043db85fd0f9a 0x1f3c2f987d10bba 0x20c170415d8bf2 0x1f4430087b702ba) (w 0x20e2fc87cf0be6 0x1f04015851903f5 0x101422f88ed0ee2 0x2a2425d80831066)) (q (w 0x13342b080b10bba 0x1f442fc87cf005e 0x1f1430087b70be6 0x1f44100803b0016) (w 0x2e00587c50be6 0x1594017c8b90a0d 0x143c47984b28077 0x2c616b832e8107))) (q (q (w 0x17342e3840907e1 0xccc075886482bb 0x7160e181c50662 0x88a0f7c2db0661) (w 0x15ec4f641fb8472 0x221c52a42019426 0x874148428b8012 0xb661a88aae8547)) (q (w 0xb9619980ef065d 0x6ac0d6827b00e5 0xb9e0ab81ba84f7 0x22186c39b0719) (w 0x7943c9430f80ae 0xe94049843283cb 0xc86228842e8633 0xca62618ab90991)))) (q (q (q (w 0xdba187c01f061d 0x2a6426442f185e2 0x147424f89f6865b 0x289431b43438a3e) (w 0x2454219434d8c7a 0x10cc44b84c886c7 0xdf6240863c86f7 0x120431b82f50c79)) (q (w 0xbd416e863c85eb 0x9444af437f8902 0xe4e1de8342870b 0x10c41d180610421) (w 0x78c1bb43978866 0x3f40a343a1867a 0x17344db85c4874b 0xede08d81c2876b))) (q (q (w 0x10c21dcc3a30b2d 0xe321c9c4350726 0xe8c4d643bb873e 0x25341bd8998877b) (w 0xe8c2ca437b8746 0xf5613e85ec878b 0x8601080230b2d 0x122a1ecc39f0991)) (q (w 0x3b431d43f5893e 0xfe61ce894087ef 0x204a201c4070861 0xefc1d744238c82) (w 0x171c20485cc8853 0x1f0c44187a28877 0x110e2ef85c68883 0x10ec2e383d50665))))) (q (q (q (q (w 0x45405081c687ab 0xa4c4ba8290888b 0x116e19982e5089b 0x127c24644658492) (w 0x92410d446b8a26 0x18e425082fa88df 0x11e653c865a88e7 0x123611a82ef062d)) (q (w 0x1642248c57b0b2d 0xbdc19744938af6 0x8ec11a8290892f 0x7e60fc89f4846b) (w 0x122224ec35b1225 0x93412e44a9893e 0x178c2e3425d852e 0x92413883328963))) (q (q (w 0x125e17784968977 0x133e29385290f41 0x7220bbc177076d 0x1f5a0e4c11d0142) (w 0x14dc40943b78a4e 0x252a267c4cf0f36 0x94c0ae44d780b6 0x136631e87d282bb)) (q (w 0x1d5a26ec2530b99 0x8d410d44e18c7e 0xe1c1c4855c89eb 0x133e267890889f3) (w 0x18ea27ec2db0fa5 0x1f5a280c1ef01e2 0x270408f45098d06 0x87c14a4523898a)))) (q (q (q (w 0x118622e84608a57 0x14b600f80250529 0x14e615d82b50435 0x119613e827908c9) (w 0x14722a7c24d0885 0x14322aac3ef02e6 0x118c1c643d787ae 0xf241df885488c7)) (q (w 0x16762d585908ad7 0x9342cfc5af146d 0x1424445a3842a 0x85c2cf43ab8756) (w 0x115c04c84308b73 0xdac10c836c8b77 0xdb61e385ae86d7 0x135626884d50f15))) (q (q (w 0x13543c884d31035 0x200426f878889a7 0xeb2269c4d3100e 0xe5a261c4c30782) (w 0x8e414a4397813e 0x17409544d5847e 0x1b4c384412b9342 0x16f61e1803889bf)) (q (w 0x172a2dfc05500e9 0x23bc3e945c9848a 0x175607f814c8ba7 0x1f4a043c0870f89) (w 0x79c45e45d790aa 0x13a402645df867a 0x11ae078846a809b 0xe5a0fcc11503f1)))))))) (q (q (q (q (q (q (q (w 0x79c4a343978006 0x484002812489d3 0x49616d85008243 0x4821c2c0070709) (w 0xfca0ffc1ff0412 0x18e2280c05f0a2a 0x28022f1c4a10ca6 0x15ec4e64615803e)) (q (w 0xfa41c9461990aa 0xa42c581fa8c37 0xe3c1e8808283f7 0x17422640838862) (w 0x164451385ae8b17 0x1b1c36e83108c87 0x195645d8a768623 0x962023c0470d35))) (q (q (w 0x199e2e385c500c2 0x17b233dc09f0011 0x116a34fc5c70876 0x3a40c346a184a6) (w 0x93612682908d47 0xcc2354c4090bd5 0x15444ad46ad81d2 0x1ac632087d48d5f)) (q (w 0xb94199805f030d 0x1ae601080088d6b 0x18da35dc0a51525 0x12044e046c78902) (w 0xfbe1f7872e8d93 0xa5a365c2c10525 0xefc4aa46cd8122 0x1ad2369c4c50996)))) (q (q (q (w 0x9e42e346d58a2a 0x138433646d98d3e 0xadc15144e18a16 0x1b760c0844c856f) (w 0xcc227ac49709e9 0x1844a546e786ae 0x2a6c00446f780ba 0x1bf612482e48df3)) (q (w 0x1c262ff85fb103d 0x1f1a389c1570f2d 0x1c663d187850216 0x7560ea81d90ef1) (w 0x120420086d30a35 0xf041e488c88e37 0x241f584c28783 0x232431d858701d6))) (q (q (w 0x29f425587010d92 0x1c6c4a583c1071a 0xf06240851b0802 0x12c2261c2d71429) (w 0x185c36c44b1849e 0x27841fb45878b8e 0x105e20b85ec87ef 0x185e14f807d1099)) (q (w 0x1c7e3df876f0fdd 0xb221b9c9b906e5 0x8f416447238476 0x1312392c0cf0196) (w 0x14cc37a473581d6 0x14d429986fe8e73 0x136e26d89b28e77 0x274239cc5350e71))))) (q (q (q (q (w 0x169c113473d843e 0x5b416a83308e7f 0x164426a86428e83 0x1d560b680088e8b) (w 0x27ca3abc06b0351 0x594473475982ea 0x1d7e243893c82cb 0x1dbe49682550525)) (q (w 0xa4a3c4c5270acd 0x59c4b34791813e 0x1e861f58ab88f2f 0x1a4a3dfc3e91385) (w 0x8742ce47e382be 0x1b142ec459d8af6 0x17741f085ca8bb3 0x18f425084888d8b))) (q (q (w 0x1d7447884e09003 0xe2c29e8a6489c3 0x1e2622387888a7b 0x13823f1c15b0fc5) (w 0xe4a270c52702c6 0x201e2e6892d00ba 0x13860b188cd09c1 0x206e13782790b95)) (q (w 0x29ea22fc45f08c5 0x37e193832301be 0x118e4298907103d 0x28ba316c46d0c59) (w 0x221c3e9483184a2 0x211e05282949077 0x1eda295c0a50a55 0xaa41bc4849889a)))) (q (q (q (w 0x214e293866c9097 0x1b3242ac4bb0f6d 0x29414b46cd84a6 0x17e42f787fc90af) (w 0x21861e6803890bf 0x219630085ff0ff1 0x1f4a433c5ab0b29 0xacc149486d85ae)) (q (w 0x21c3d148798492 0x28e0518784810f 0x17ec3d885db0f5d 0xe3c55245db8bea) (w 0x18042fa87fc8bf7 0x1dfc29387768f5f 0x21f602b81868eff 0xdda173c6c305cd))) (q (q (w 0x1b843758327050a 0x19a142c6bd107e 0xa1443f82870512 0x1a5a033c33f02c6) (w 0x6ba116c693045a 0x140c3428580da 0x15ec3de42898006 0x58c3e048838f76)) (q (w 0x223e03781aa9117 0x532142c3670509 0x74c3cc43678202 0x13ee29484fa9127) (w 0x11b455181b70a15 0x5841ed850e836f 0x74c173872087b7 0x7743b542e789f6)))))) (q (q (q (q (q (w 0x88432144fb83a6 0x13ec0f2876c912b 0x13ee0e7879c83cb 0x7ae0ee81eb0f05) (w 0x7ac3b681d90ed1 0x2a8c468884483d7 0x225e54f84c88f3b 0x1f43bb81630ee5)) (q (w 0x140a3b9c1bd0372 0xe8c44b47778716 0x1b5e1f686d6912f 0x231a44fc36d0865) (w 0xdb44f18a3b0f42 0xe8c5308a9f10d2 0x24342e547a18c86 0x228e1d184c890d3))) (q (q (w 0xc42452c2570b99 0x21143cd422f845e 0x8141c043119326 0x24dc12c48ab86a6) (w 0x2260448a8a9163 0x105a280c4070a01 0xa0c38f427f84fe 0x1c7e1aa8740882f)) (q (w 0x1e5a0b2c1f102c9 0x3ac356474183e6 0xfde00283f68d5b 0xcca30bc1db0c2d) (w 0x15ec31b46d58daa 0xc3e074830e8f2f 0xdca095c09f0255 0x8c1964373867e)))) (q (q (q (w 0x564125432d8c2a 0x92e137825a82b3 0x1a7a12dc6a50649 0x17f43fe48b984fa) (w 0xb423dcc7b91042 0x17f43fb42d18002 0x44400447fd902a 0x1de427d87aa9043)) (q (w 0x8e43d041e583ca 0x13ee53083b9112e 0x27f228cc4810a31 0x17e43fc47a1899a) (w 0x201426888188ff3 0x21a45404805905a 0x113426b486987da 0x442226c6f70526))) (q (q (w 0x287c42944d787d2 0x27ac08848978a4e 0x80c3ab48bb87d2 0x5ec0b887928eaf) (w 0x11a429089ca917b 0x50a45fc51f0a3a 0xed2461c0fd0406 0xd940d648d587d2)) (q (w 0xcc01a8553050a 0x224c3d241ad81fa 0xd9610181a8850b 0x1cac379884f0c19) (w 0x182c3a845538e62 0x154e2a985690c1e 0xa140f381df0f25 0x1f940ef87a683cf))))) (q (q (q (q (w 0x1fac0ef87ac850b 0x51c49081428c17 0x1d4601a80ca8c1b 0x1b2a302c0610c09) (w 0xc2c42548938116 0x9542c3876e9097 0x239e3208a208edf 0x207a477c203028d)) (q (w 0x249421747f98ff2 0x17dc2fe87fa903f 0x3c431e47f98ff2 0x17456f48f381de) (w 0x155a47ac05f00ae 0x26436548fb8e02 0x1b8419f84e08d97 0xed41d3857e91ff))) (q (q (w 0xed600183e91256 0xcd2196c0050659 0x16c219490784a2 0x245614987b69213) (w 0x62a48cc4831279 0x25844f5492188ea 0x1da2498c70113ae 0x7a43b5493383c6)) (q (w 0x24cc3c041e983c2 0x24d613b80749267 0x1f4249bc3471291 0x1a3c3e1493d9292) (w 0xeee1dd88c89283 0x1f3c3ca89370fa1 0x2326376875d0fae 0x8420e2c8e90389)))) (q (q (q (w 0x5ec4b4493784a2 0x52c17c810282f7 0x103c2e24103828a 0x24ce0f48932881f) (w 0x209e42f85f3104d 0x251e011801f0991 0x25263e2807f0ee1 0x1dae0ed81d10ed5)) (q (w 0x1c744a7c1630a15 0x7543d54951908a 0x1fda0eac1eb0f16 0x268c3e541eb850a) (w 0x1d6c49e42858f46 0x1e921ebc3d7116e 0x7363cc8787039a 0x1f0a3c3c1d70f01))) (q (q (w 0x15720f6c78503da 0x28a42bd84130e02 0xe1c1c485568f17 0x1f942fc87ec927b) (w 0x15ec20988fa8fdb 0x233431d48fb9452 0x1d9424f84ab0d4a 0x173c209866f0aae)) (q (w 0x77c3e548cd8a42 0x10fc45689e692cf 0x1f942fe87ea915b 0x259e4b387a292d7) (w 0x1b8e0b186e3129d 0x233412284070b95 0x127c19f86e30aae 0x23ec1d6896b08d2))))))) (q (q (q (q (q (q (w 0x14843d1816315c6 0x1b8e345802b127a 0x17f440688fb1015 0x1a2c37187f50bf2) (w 0x1fea2fcc7d70d1a 0x17e4371c85f104e 0x11a41e886a68ff7 0x173c38089d713d6)) (q (w 0x14843dc8a290af6 0x20363f2833f0d4f 0x1a9c2f9833f0fdd 0x1a9e2fc87fb101a) (w 0x1a9a406c8fb0f71 0x17e43fd880d0d1e 0x42447d46a78f92 0x1a9c3fd85a90f16))) (q (q (w 0x13822d4c5f90f72 0x17e635e84e18dc2 0x274a2d4c5a90fad 0x1e1a353c1df1392) (w 0x15b42d4478783a2 0x1fec47d8ae28ff7 0x209e34286e2901b 0x59412a84450011)) (q (w 0x7c443285cb0f6e 0x26d2222c4070826 0x1e9c0f5885f91fe 0x14843fb87e5088a) (w 0x22c43b3814283d7 0x66c00480a1002e 0x172c0e181c700b2 0xc7c08b81f102ca)))) (q (q (q (w 0x217a00bc4a50a06 0x17f43fe88fd0c16 0x14840f5801712d6 0x140c2038413099a) (w 0x15643fc87c9094a 0x16a42528557127a 0x209c00bc80d0ff6 0x99c2e480de8143)) (q (w 0x1d7451a866f0452 0x1cc439486f30d4a 0x7b419f856511d6 0x1f0c27984cd0a42) (w 0x5c05086250f96 0x1fec2ab8413080e 0x203a00bc5a9094a 0x1f12050c7f5087a))) (q (q (w 0x66e34681659582 0x19fc00bc7d7002e 0x79c3e541eb8dc6 0x7b6160829483cf) (w 0x1ee20f8c6771451 0x5c0f581f10cfe 0x7ae1838696802f 0x1e8a0f8c25b0e61)) (q (w 0x282c51341d383a6 0x175212dc57b073e 0x1e5221ec2dd1122 0x7dc3e1444582ae) (w 0x1e540f087828a07 0x15620e6c1cd0f0e 0x17bc3f045a98d16 0x23241ba45c98fbe))))) (q (q (q (q (w 0x140c2eac7c30146 0x240bd87688a07 0x7a20bdc1e103c6 0x1e0400488bd12d2) (w 0x24ca0bdc1b502f6 0x5ec08e81c7011e 0x71208ec7c302ee 0x5de52185d5066e)) (q (w 0x16a42ae85210a05 0x4740e6417b8ab2 0x17242ac856f02f6 0x23a20bdc0170b52) (w 0x45c45081c3128e 0x1f3a08bc4ed03fa 0x11143e287d707ae 0x1f0c0fb81c38f46))) (q (q (w 0x156408b85590a42 0x5c2e4817b0aba 0x7443d1417b8b52 0x70a0e2c7c30f2a) (w 0x15620dfc7c3037e 0x5dc29141c38ade 0x5dc08b81be82ef 0x714503811c822f)) (q (w 0x3ac2e481c3022e 0x138c36983ad0c76 0x5ec1c5849f0956 0x13e400b85210b52) (w 0x5c3e041178ab2 0x1e2c34587b8802f 0x1a3c3e48559022e 0x45e2ac86870ab2)))) (q (q (q (w 0x148a08ec2d708dd 0x20c455341778e6a 0xccc08e833082f7 0x6fe10f826c823b) (w 0x5ea032c0650f9d 0x219a0bdc8310eaa 0x5a40e441c3843a 0x239444383348393)) (q (w 0x116a0b4c1690392 0x7261ba8299066e 0xcbc4e0863502b9 0x736129817b1062) (w 0x18d40bb80370299 0xf5419a821b09ea 0x67c1aa81a506b2 0xe342b78169039a))) (q (q (w 0x15342a8868b12b6 0xde5718253022e 0x5a6209840711d9 0x5de24f84a50759) (w 0x24f447d81690aae 0xde00b8ae3006e 0x15ec49886af04b5 0x2b8c01b868b0f72)) (q (w 0x21943db4117822e 0x45c47d8037033f 0x67a01bc68715c6 0x5dc2ab801702d2) (w 0xdc49e8ae311f6 0x1e4c0f1876c802f 0x45e0e48378806f 0xda00bc0d9002d)))))) (q (q (q (q (q (w 0x10744e340378ed6 0x10842b340d9884a 0x22dc36187270376 0x36606c850d0e42) (w 0x1eda0b4c1bd0f45 0x19243a44177857e 0x6e44228712833f 0x1fe03f81bc834b)) (q (w 0x72612986b50b99 0x6aa0e6c01f0659 0x21040dd41e180d6 0x10ca0f1c1550742) (w 0x80c1d241e9811a 0x7f60aa81ba83ef 0x6e2007c00f0459 0x35e083812f01ae))) (q (q (w 0x6ca083c6fb0701 0x9f40d9422d8186 0x162a12dc5ed04fe 0x59c0d5426d800e) (w 0x25f4219427f80d6 0x94c04c82970b8e 0xb5e42b867a857f 0x143a196c3630869)) (q (w 0xaec3db436388da 0xeb638e850e874b 0x1f0a148c2910f6d 0x21ec3db43d58146) (w 0x107629c87b687af 0x10960b183ad10fd 0x1f62222c46d0a15 0x91a0d2c311034a)))) (q (q (q (w 0x147a123c3dd09be 0x1544447431187d2 0x11be293856487bb 0xb221a9c3530665) (w 0x116a252c2170432 0xac612483510562 0xd461c6839b12ed 0x45a22dc4470acd)) (q (w 0x87c42b411784a6 0x140e2a2875889bf 0x1222134c2690865 0x143e24f851301e2) (w 0x144e33785b30a19 0x148e3ea892f0f99 0x247a29cc64110a1 0x8ac006826305d6))) (q (q (w 0x4c41bc80d7025e 0x1c64426400d837a 0xaa40f540d787aa 0x4be1bb8375054a) (w 0x10c421983bf14f9 0x3600683748263 0xd41f580750195 0x3d20f5c40709f2)) (q (w 0xc0207ac14705de 0xdac07a813b13c2 0x24141d78797057e 0x10cc00e83f30012) (w 0xe5c09340f58132 0x51a115c007028e 0x54412984f7092e 0x71c0fc894282a3))))) (q (q (q (q (w 0x98e27b857483f3 0x42215fcaa50f91 0x5420cec19d0ea2 0x61c0c486a301ca) (w 0x15d4280821b033a 0x115c4d080990b76 0x17441b941518016 0x23743e187cf0f82)) (q (w 0x8ac181891b0fa2 0x32c01a838d095a 0x5441f9800300aa 0x115c2ba84070a42) (w 0xb04005821b0b76 0x2641598299057a 0x3d406540558572 0x16fc4b084ab095a))) (q (q (w 0x101c04c81eb0aba 0x4241cd883481eb 0x17b402a8a8101ea 0x2c2ba84070436) (w 0x10cc2dd868102a2 0xacc16084570132 0x258a02ac2bd0572 0x13dc2ba854103d6)) (q (w 0x3d6340845707be 0x3d402a808903f1 0x1562dd80990566 0x3d6345868f0591) (w 0x15d40a6890112c9 0x8f4065840b09ee 0x115c07a82170476 0x2207ac09700aa)))) (q (q (q (w 0x32c018808910b2 0x115c04b80f504ee 0x1a2c1f087bc8113 0x1d207ac05509ee) (w 0x32c1ce82770212 0x115c04980310866 0x1f840e8806680eb 0x20bc3f7879f101e)) (q (w 0x9d436a85f50f62 0x42449a872504de 0x1a3c3db8575080e 0x53413b872282a3) (w 0x13e401a80fd0196 0x22402a842d02a2 0x1a2c03a80090d1e 0x115c07a8575080e))) (q (q (w 0x1d9c39140898d02 0x15720c4c14d02a3 0x2ec0c484ad01fa 0x1d400480890866) (w 0x15d4343868f080e 0x1a0422b80f50d16 0x1a2c3de407580aa 0x1d602a807507da)) (q (w 0xd4044c1511479 0x150429d8963094a 0x1a2c2ba86870d1e 0x115c03a83df09ee) (w 0x14ec044407580aa 0x1a2c25286870ada 0x10c404680bb1042 0x1d402a84571386))))))))) (q (q (q (q (q (q (q (q (w 0x150404688208113 0x1a3c04489c30862 0xf72044c07508ae 0x2446180fd01d2) (w 0x13dc20c82790e46 0x3f40c440f58aea 0x2e407a856d0012 0x270c218808d0176)) (q (w 0x115c343868b0d1e 0x52a07ac07500aa 0x15b40c480e302a2 0x25c2071c68b0d0e) (w 0x203c416882b03a2 0x1ec441787ef0f3e 0x8cc2c8857b0bea 0x106413c82c90bd2))) (q (q (w 0x13b427b8ab30852 0x1edc00480e30aea 0x25c04680bb0172 0x1a1c4e18431085e) (w 0xa6434084570d16 0x3d4044807500aa 0xffc2ec40558d1e 0x22615d82a280eb)) (q (w 0x173204bc3390425 0x201a05cc3ed04aa 0x101450e40e387d2 0x54614b87b681eb) (w 0x21ea0c4c3e9106d 0x67612982930466 0x25520f5c0ef10f9 0x7e60a181470796)))) (q (q (q (w 0x147a063c0c70459 0x214a115c51d1246 0x133a116c377115e 0x171a119c18302e2) (w 0x197c0de427784a6 0x2a3c3e9427980ee 0x10d420284328567 0xbae2fa88188593)) (q (w 0xbbe4a7862710a5 0x1b84478875d064a 0x149c43f81630d7a 0xce610c849c8603) (w 0x2a21b5c4d10ac9 0x73c3ba437383d2 0xde01b87990f4a 0x110a0e7c00707ed))) (q (q (w 0x7cc13f4379849e 0x156105805483e7 0x22b213bc46504ed 0x7440f141dd83ba) (w 0x9fe001837283c7 0x6ea1b9c0070899 0xe5e03e829f1086 0x11e21cec4f30d91)) (q (w 0x237c12543af89a2 0xefe0c189068497 0x14ac11f80a5113d 0x231a1e5c3a7110a) (w 0x114c18c43dd9066 0x20dc550843087bf 0x15c02d834287ef 0x101639f821a87ff))))) (q (q (q (q (w 0x1066285871d0375 0x10a619f85f91101 0x5240a382090071 0x89c11f82a28073) (w 0x110e43c87b68413 0xb6e24282db0c79 0x113600280070155 0x1db2232c5f31059)) (q (w 0x11e63d287b1055a 0x147a16bc2d7052d 0x4a21fac51d07ea 0x19fc3f94129867e) (w 0x17c43f5449d8a4e 0x3bc44844a58fde 0x13ce46d84b289db 0xc8c024825f0da1))) (q (q (w 0x24245434049864a 0x126a191c399124a 0xbe40a243999082 0x7ac19742f98296) (w 0xa343db41eb8666 0xa8e15187b68937 0x1eda27cc88b0f91 0x16c37c45018d42)) (q (w 0x15461c188c70866 0x218a232c4650ffd 0x1afc38a84b7083e 0x5a20fc83f0e4e) (w 0x15ec47945579296 0x11dc27384c48ab3 0x15ac1948a268abb 0x27922c5c57b073e)))) (q (q (q (w 0x9ae23b84a104d6 0x1eda2d4c6e5064d 0x120430a45b3814a 0x2c61a780b08b77) (w 0x1e8a1a7c24310c1 0x76e3e1877103b6 0xe8c2dfc3ed014d 0x198c54f45c98df2)) (q (w 0x15ac1c645d18b1e 0x151452642e385c6 0x4540e0456b88fa 0x7b43db408f811e) (w 0x1fac25285ff03db 0x18ac23684228bab 0x2a4440a44238c5e 0x3422ecc8031046))) (q (q (w 0x2104422405580aa 0x7c34a45e9946a 0x1eb4033880a8bf3 0xa0420981ae8bfb) (w 0x156c3f7407180e2 0x172a0d7c7e90eea 0xc42140c3ed0c0a 0x24da302c0ed01d2)) (q (w 0x188a305c003013e 0x152209c40d0826 0x15622b80930062 0xa32048c0910f6d) (w 0x2562049c49905e2 0x19cc4eb428d842e 0x121c4b986370a36 0x87c3a242f191e6)))))) (q (q (q (q (q (w 0x90c2d746158042 0x11642fc43cd879a 0x133426886108c4f 0x277c0c583508c23) (w 0x265c2bb862908d2 0x171a1a8c6250a7a 0x9dc34f453d9172 0x18243078a4684ef)) (q (w 0x1b1c33c83328c57 0x1206240851b069a 0x9a231bc6610f2d 0xe8c53083b90c3e) (w 0xe8c164838c84d3 0x9da30fc9e308ee 0x38c46a427784a6 0x18f60d1814c8c77))) (q (q (w 0xd1406d8161001d 0x6f40dd80b302d6 0x1aac3ae831d06ee 0x1cc439486f30d86) (w 0x1f414f85270ace 0x2ce0b388e4801f 0x36e012801f10f5 0x98401f8069048d)) (q (w 0x23c40ca83270a1a 0x262a01fc6b70dc2 0x184196406984a6 0x7ec2194161886a) (w 0x15540044167852a 0xc820cac5450906 0x1d3c2b441fb8736 0x20fc38a8727096e)))) (q (q (q (w 0x112454242478d7e 0x87c366426192b6 0xc761c48322853f 0x1f4a190c0db0f6d) (w 0xdf43e943238922 0xdf627087d2868b 0xc5a224c4550861 0x129c48e448385ee)) (q (w 0x67425d821a8923 0x1592253c2530326 0x9040a644b78c22 0x144a1e6c3cd0b5e) (w 0x1eda25dc8f10eba 0xcfc19244e18932 0x193c3cb451382c6 0xad412645559422))) (q (q (w 0x184632687d2849b 0x1f4a31cc6390fa5 0x18942c0457b8af6 0x18d631a87d28b03) (w 0x1f4a1e7c3cf0fa5 0x11ec3e9447788ee 0x11fe23f87d288f7 0x123a245c6250915)) (q (w 0x121c3e9448f8c4a 0x121624287d2890f 0x15fa324c94b0fa5 0x275c3e9457f8c4a) (w 0x193e4dd87d28c9b 0x2822330ca110fa5 0x192c3e9466f8c4a 0x19ce38087d28c97))))) (q (q (q (q (w 0x1f4a250c4a10fa5 0x2a0c3e946778e92 0x1a5655b87d28cf7 0x1f4a34bca030fa5) (w 0xdfc3e9469f952e 0xbd617a87d286ff 0xe12100c2010fa5 0x189432843858c4a)) (q (w 0xa2e14587d28ca3 0x1f4a235c62508d5 0x4943e941ef83de 0x11ce23987d2824b) (w 0x1f4a2f1c5e30fa5 0x1b243e946198c32 0xd361a687d28d43 0x1f4a351c6f70fa5))) (q (q (w 0x1c6c3e943c18782 0x130e26187d28d57 0x1f4a0e7c1cf0fa5 0x2be43e946af9002) (w 0x1b1e3af87d28d6f 0x1f4a2cec59d0fa5 0x189427d46c99106 0x1b363cb87d289f7)) (q (w 0xed20e6c6250399 0xdcc3e943b58c4a 0x1b5647987d286e7 0x1f4a00bc0170fa5) (w 0x14643e9417b82f6 0x47608e87d28a33 0x244a1ddc3bb0fa5 0x67c3e946e58c4a)))) (q (q (q (w 0x124e24987d2833f 0x257a37bc62514d9 0xe743e946f98c4a 0xce63128338873b) (w 0xfd2323c6470fa5 0x155c3e943f58c4a 0xb6e16d87d28aaf 0x1f4a214c4290fa5)) (q (w 0x2c43e9458b8b16 0x15662ac87d28163 0x1f4a171c2e30fa5 0x9ac3e9461f8c3e) (w 0x1c064b787d284d7 0xb7a2aec55d0fa5 0xbc43e942df8c4a 0x120624087d285e3))) (q (q (w 0x1f4a312c6370fa5 0x15543e945bb8b76 0x22dc28587c88aab 0x7bc44d83328c6f) (w 0x1c4e266866483df 0x1c6e40484d11021 0x1f0a38ec3870eed 0x77c56e47258d06)) (q (w 0x7660ec829a8e6b 0x251214ec29d0f95 0x1d260e080cb00d6 0xac34089670e49) (w 0x74e0e987ca8e4b 0x1d3e3ca868f0056 0x12b61c584ad03f1 0x1d3c3e181d10535))))))) (q (q (q (q (q (q (w 0x18f42ba41d18f2a 0xaf457a463d89ee 0x259c3e182c7858e 0x1d3e0e58143128a) (w 0x65c16287490509 0x1ac31e874f01fe 0x72c06580d100de 0x23c4b340d183a2)) (q (w 0x3f41c080090f86 0x1ac0e581a1032e 0x2c0a641a183a2 0x30c0e581a1050b) (w 0x13dc1b384608187 0x7440e584110186 0x11842b883668187 0x259c0f989448343))) (q (q (w 0x20cc06389f90f86 0x7440e5814d0286 0x7ce1fe87c2818f 0x1f2c06380ff058a) (w 0x34406180c90342 0x592061c1d10396 0xa12063c45308be 0x22c56740d18396)) (q (w 0x21ac3e2801f0012 0x30c0e880d101fa 0x30c005814a8187 0x117c39140c38396) (w 0x27ea068c0c90196 0x23c004414b8476 0x25140a280fd032e 0x744035800b0396)))) (q (q (q (w 0x65e2308574811f 0x12520d0c1010346 0x142a02ac1cb00aa 0x11b419f81630caa) (w 0x1ab40e787c70f82 0x1f2402a80090226 0x15d429081a70a82 0x1c943eb846105f6)) (q (w 0x1b437d87c300d6 0x7440d081450faa 0x115c24a40558396 0x1f4402a854d0aea) (w 0x1e8c4b386870d16 0x1b437d87c3011e 0x2c06181d10396 0x5c431980c880ab))) (q (q (w 0xbdc10d83690476 0x1d9c0d581b301d2 0x1c940e586870a9a 0x1d044a2406b83a2) (w 0x7441b8806b12ce 0x1ae061813500aa 0xd84064830f0351 0x72c1898315058a)) (q (w 0x34a047c13503a2 0x11841b287670296 0x244b380e90d0e 0x4d40e881cb128a) (w 0x15404787c300d6 0x22c568414b8186 0x22e00f814b011a 0x2cc1b2827501a1))))) (q (q (q (q (w 0x259c4a281151182 0x22c06480cb08c2 0x4d404787c300d6 0x15406181d10396) (w 0x11840e3896680d7 0x51408080550196 0x74400581cb00d6 0xc5c11d80d28117)) (q (w 0x27c44b3868708c2 0x15406183710116 0x51407e810105f2 0x74400581cb00d6) (w 0xb1406380d28117 0xbe4080808b0f86 0x2c02a806b028a 0x1c202ac1d10396))) (q (q (w 0x3f41c6800900b2 0x7440e581a90202 0x1c61b081f280d7 0x1ae3e581d100d6) (w 0xd7c3e18ad312cd 0x1ac10d80ff06ca 0x12ac329406b83a2 0x1c4445b81b71482)) (q (w 0x1f1c46c865b0e96 0xc4c29084c500a2 0x6cc3e483030282 0x5bc07783610702) (w 0x1f0c07e80e901e2 0x15c3d189670012 0x72c3ea806b1182 0xd40e887250fae)))) (q (q (q (w 0x2dc05d80330062 0x1a240f9406b80aa 0x15d2035c7cb00d6 0x1ac084808b8016) (w 0xd40e881cb017a 0x172c04d406b80aa 0x9b402e805f0f6e 0x96c0a380e90012)) (q (w 0x72c067857108ba 0x22a047c1d10e4a 0x664241808f018a 0x1a1c03580330062) (w 0xd4084868b0396 0x22e0e8868f00aa 0x424080813f032d 0x304131408f806a))) (q (q (w 0x2ce01a810900de 0x2cc0d9808b0355 0x7440e58109011e 0x742045c055006a) (w 0x1f2c02a803300e2 0x1d5c4a240718116 0x72c46081c10266 0x1ac02a803103a2)) (q (w 0xb1c1c0408f80e2 0x23c4b387c30276 0x15403881cb0116 0x236443985628167) (w 0xb0c06784c5086e 0x1ac40a383030df6 0x1c943eb800b08d6 0x1f544b387c300d6)))))) (q (q (q (q (q (w 0x1f2c04787a30e6a 0x6a405985210116 0x2de0e5807103a2 0x12ac52088b509d9) (w 0xb0c067840d071a 0x2ee0e881cb0df6 0x2ec01c84ad09fd 0x72c0e881a90a1e)) (q (w 0xe3422984028073 0x2dc01c80170aba 0x1cd403580330062 0x1f0c03887cb0f46) (w 0x1514045808f12ce 0x2cc02a803503a2 0x1b437d81f8802f 0x7440e5801700de))) (q (q (w 0x22c04789670f86 0xb141c040178166 0x7440e580ff027a 0x1b405f81068063) (w 0x1f0c01880170366 0x22c038808f12ce 0x5e0e881cb00aa 0x5c3b8868f0539)) (q (w 0xc401581da8063 0x75c4a04017802e 0x5c3c2802b0f46 0xce1668a408063) (w 0x1e1401881d90f95 0xf540064017802e 0xf5451a400d8f86 0x20d2018c0170f86)))) (q (q (q (w 0x8c43e240358d16 0xd8c00880468073 0x21fc0b18845059e 0x15e413b87330f82) (w 0x18b423686290aee 0x17241a887c70f92 0x1a1c1e587d70d62 0x20fc45b87430d02)) (q (w 0x2c01587a3002e 0x19401c80350b06 0x1f442fa87b70bde 0x182433540118d16) (w 0x51a023c33f149e 0x126407e820713c2 0x1be418183d5070a 0x1f041298117116a))) (q (q (w 0x1f5c3e186b1008e 0x1a0434786870796 0xe401a800b002e 0x1f442fa87b700ca) (w 0x443ad86eb0d16 0x1e141cc80308023 0xa9c4464047802e 0x144c52781530556)) (q (w 0x1af441f86e10dd6 0x12342394055802e 0x1dc0828745028e 0x3f402a887f108a) (w 0x1f240b18047040e 0x243e380d505e2 0x1edc30a876f0b92 0x1942fa87cd0af6))))) (q (q (q (q (w 0x1f5c3e1800b0be2 0x1a2c3e886810d1e 0x4401587a3002e 0xe434387d50f82) (w 0x11e1e882008073 0x1f3202ac277146d 0x17c43db82770af6 0x1ae3e885f500ca)) (q (w 0x1aa036c57b04ed 0x4401c86810d16 0x59c35486228073 0x1ae04c84590862) (w 0xf52037c3bb0dbd 0xb8c27885230d06 0x151c33f87d100de 0x1594395884f0a86))) (q (q (w 0x1aaa037c0170a42 0xdfc1a286d501d6 0x1f3c2fb87cc80e3 0x13ac340864c8117) (w 0x22a047c12315ae 0x1a841dd800907de 0x13f456b840109ca 0x832059c071068a)) (q (w 0x252406580cd058a 0x1dc265895d003a 0x5c0dc81bb020a 0x1c9c0bf883f0f46) (w 0x1a841ce84cd0aca 0x157c145840d082a 0x2cc0a781750306 0xbd456b80170c9a)))) (q (q (q (w 0x19cc290856100e2 0x1b0c08281b8803b 0x15942a387310da6 0x133404787cb003a) (w 0x5fc14587a30d42 0x1c456b80170306 0x1bc045401d8a42 0x254c01384cd0b26)) (q (w 0x1f2c35583c10d42 0x19cc059864d0a7e 0x1a8c240406f95ae 0x13f4059806f0012) (w 0x1be3398071068a 0x76037814f0039 0xa2c037c00b0d41 0x1c400e851b0306))) (q (q (w 0x2c380401d95ae 0x17c037800901d2 0x1be56b85190a36 0x2884192863f0065) (w 0x1f5c00b87c10682 0x1b4c2a485470f2a 0xac3d181b9020a 0x1a943618ad7029e)) (q (w 0x1343e585650e62 0x1bc29084cd002e 0x1a3401887d68067 0x5c4c987950a96) (w 0x41427284f10536 0x1f0401986ab0802 0x1cc436186f315ae 0x5c02687cb0aca)))))))) (q (q (q (q (q (q (q (w 0x5940378521099a 0x10c346800c8063 0x4143c281b9037a 0x101c35584e509e2) (w 0x1acc36186f30a2a 0x1343e585650e62 0x1bc29084cd002e 0x360b2802b0f46)) (q (w 0x254c3b8808703d9 0x240ee81bb0b76 0x155c33d872f029e 0xc401587a3001a) (w 0x1b0c56b87c502ca 0x1343e585650e62 0x1bc29084cd002e 0x41408d8168801b))) (q (q (w 0x14541f586ab0012 0x1f2c2b287310d86 0x14842668017009a 0x16ec03b800d00de) (w 0x240bc87a28063 0x19240a789a10376 0x4c403b85bb0062 0x159439886c31066)) (q (w 0x133400b804d0f96 0x36006806f0a42 0x5f421b8a2d0f45 0x18140a78009124e) (w 0x258c2be87cb0622 0x2b5c00b869713c6 0x1a840378521003a 0x360068701020a)))) (q (q (q (w 0x1f1400e857b0635 0x343e28041001a 0x37446881ba801b 0x14c34e870d0102) (w 0x43408786ff11c2 0x7429982e0803b 0xdac26d856907f6 0x343e38505002e)) (q (w 0x16641c48618803b 0x18fc33f86590c9a 0x213c25984690d9a 0x74393872b0e22) (w 0x15ec34287d511b2 0x158420d800d0f8e 0x1f042f987d10636 0x7411887ca803b))) (q (q (w 0x142a789ac803b 0x1284366834d1446 0x286c2d2838d08f6 0xc8c2eb82391582) (w 0xe3c1ca87cd0af6 0x7600687c7003a 0x1ce435887370b41 0xce42780318faa)) (q (w 0x10610d84d5044d 0x1972021c5310889 0x159a026c4b511a6 0x21c440f402f805e) (w 0x6ac01b406f863a 0x58c1d640378396 0x11ec1c64081908a 0x17e4164858107a6))))) (q (q (q (q (w 0x21e00f85971256 0x15d2047c20303c1 0x17e2059c4570416 0x9c495846308aa) (w 0x21c0768127003e 0x3b40938027004a 0x2dc3428466816f 0x9c00f82c90bf2)) (q (w 0x3b42458389024e 0x2f622c84628177 0x7c2fc892b0176 0x2ee0768127004e) (w 0x2fe23d892508c5 0x9c2fc892b0176 0x2ee0768127003e 0x9c49580bf0bf1))) (q (q (w 0x2fe0768127003e 0x3062fc86210a59 0x2fc245890f005a 0x2dc07681270bf2) (w 0x13444c184b4817f 0x2fc061c829102e 0x1f1c23481050882 0x2dc00f80271256)) (q (w 0x3b409385f9086e 0x17dc40a40bf8176 0x17e421b80bb0186 0x7c013892b016e) (w 0x11a43e380ed024e 0x17dc41140c5820a 0x1c4425a80c509a2 0x10dc05d80c30e4e)))) (q (q (q (w 0x9c49580b70bf2 0x1f1c0768127003e 0x1762062c10508d2 0x41406180c50bee) (w 0x2dc49587c708d2 0x7c01385f9086e 0x30e05d80ed024e 0x22aa062c43d0bc5)) (q (w 0x1a0c06283530496 0x40409a81370916 0x72c0f2827b01fe 0xc09080bf0186) (w 0x145c16480b70032 0x24ac2be84350a22 0x3b4093801f004e 0x17e449580bd0176))) (q (q (w 0x3b4093801f004e 0x49c0138025010e 0x81c0d2408781da 0x1cc11d8037029a) (w 0x36c13782cb031e 0xc082852d10ae 0x204a05bc019004a 0x1a0401b8a4f0102)) (q (w 0x20fc14c80730dd6 0x11a405b852d04ba 0x12941e887a30946 0x36c42e818f0d1e) (w 0x10d41f983230f76 0x414090803d0952 0xc244838b003e 0x9c043848f004a)))))) (q (q (q (q (q (w 0x17e201bc0ed024e 0xe24093803708ce 0x3b404384890716 0x1ce3d987f0806f) (w 0xea05bc685006d 0x2054412852709a2 0x2ee2ff880b1046 0x2dc05d868d0881)) (q (w 0x3043db843507a2 0x1a2c00f87c708d2 0x9419180370cfe 0x49c0138087091e) (w 0xfcc21a403781da 0x2de00f80270006 0x10d421b83d1005d 0xbe00f80270bf2))) (q (q (w 0xe2c0938037016d 0xde07680870912 0x236405bc2ed0969 0x2ee3e184370f8e) (w 0x2ea05bc4d1016d 0x2cc23481050d06 0x12a433e8121006e 0x1e8c0768087007a)) (q (w 0x2ee07681270bf2 0x204440480b70fcd 0x2cc05d87ca816f 0xf42548121006e) (w 0x4e205dc0ed010e 0x134405ec4b511b6 0x2fe2f88823104a 0x166c0ff88a70099)))) (q (q (q (w 0x202c40880b709a2 0x2de3e38105017e 0x203c40280bd105d 0x1f1c0828877016e) (w 0x149c0ef802e816f 0x2f6407882f0fde 0x175435380db0fb9 0x9429387bb0be2)) (q (w 0x1f2434487d7003e 0xf442fc8437017a 0x1a2400f8027086a 0x1e8c05d80b70f96) (w 0x10d421b83f30646 0x9400184690bf2 0x123c00f8019004e 0x189c24484a30716))) (q (q (w 0xdc01e84a90166 0x3b40938121010e 0xf7c0f480088033 0x11dc26080ed08a6) (w 0x27c36440278032 0x11dc004892d00de 0x64260811901da 0xdc4df8434806f)) (q (w 0x6426080ed0232 0x1f5c293802e806f 0xf63e5802f8f92 0x249401283230f75) (w 0x47c1c184770982 0x6425e80ed006e 0x2ce2e18856810f 0xa3416e83cf0c71))))) (q (q (q (q (w 0x2cc42386830b62 0xbc23b8383124a 0x9c0ea84690f96 0x130400f8435004a) (w 0x21c06d8019097a 0x9e0768037023e 0xe0c487867f0079 0x3b4234811f03aa)) (q (w 0x12f426080270cde 0x12742b3402f8032 0x3c3eb40378fd2 0x20fc39380370f96) (w 0x1f405481bd086e 0x182c004400f8506 0x9e421a40378b92 0x1de43bf83ed0ace))) (q (q (w 0x2a400784370012 0x3e34680370f6e 0x1f6a01bc2050355 0x1f2a03ec56712a2) (w 0x10dc393807d076e 0xa0c3b980a9107e 0x16fc004407d88d2 0x1f24007807d0f6e)) (q (w 0x243c4df842e801f 0x3e3d1866f001e 0x10d402b804f006d 0x11040f2800907da) (w 0x10cc18280a8806f 0xdc007867f121e 0x3b4082802f0232 0x9c337849f0946)))) (q (q (q (w 0x3e00c84bd0982 0x9e00c80ed1071 0x9c08f84690079 0x2d43db402f81da) (w 0x1cc2a987c2806f 0x1edc06d868307aa 0x1b0c3e881050bea 0x1e3201ec5690e62)) (q (w 0x10d42f885f5006e 0x1f2c00f803d0f1e 0x10dc22c802f0cfa 0x3b4013811f0632) (w 0x5c00780190982 0x64260800f0dae 0x1b0c0de85da801f 0x79417585670e62))) (q (q (w 0x88410a890d0a96 0x14742e583d30a42 0x1641ff857f0f6e 0xfa407185bf00ae) (w 0x25dc21b892b00ee 0x7c40f84530012 0x11d449583e912ee 0x3b4082800f15ae)) (q (w 0x118a007c0190982 0x1604013cab90772 0x11d440f800f15ae 0x1ef2017c0190982) (w 0x130440f802f014e 0xbe007801908ea 0x160401783eb004d 0x9e00c8ad7001e))))))) (q (q (q (q (w 0x9c49285f90011 0xbc1f5847501da 0x2043e040278032 0x5843c8402f8f92) (w 0x16041de8269013e 0x27c0b08210806f 0xde1948037044a 0xe1401ec3bd0449)) (q (w 0xaf43c8404f804a 0xf4027802f03ce 0xf44030805f011e 0xdc487808d086a) (w 0xca4012811f0e0e 0x3b43d18469020a 0x128c1c5800f0b02 0x12f4260866f093e))) (q (q (w 0xa5a01bc0270032 0x1eda01ec09f02c2 0x9c260803d0e12 0x160400c80370772) (w 0x27140044037801e 0xe2c076803707e6 0x9c25e84c10cde 0xcd201bc00f0032)) (q (w 0xf1c530803d8c6a 0x154421a861f00c2 0x16401e83bc809f 0xf60278003013e) (w 0x118c01e805712d9 0x11dc037800f097a 0xf600c84c1006e 0x1dc43e8845b0f95)))) (q (w 0x29c1e8802e809f 0x41401e87bd08d2 0x1bc3d1800f004e 0x64260803708ee) (w 0x2f802e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(5,217),(6,14698602610),(7,8670978636972389810327),(8,15100780659),(9,79172421034033),(10,846849518089030855946956030024),(11,33),(12,963886332626845847),(14,71032472413995956953145367),(16,127008760782983),(19,8265127749352642822295),(21,159),(22,1425515),(23,8265091718353312211083),(24,62478746148992522211933153070536130632),(25,69955653625282673997017067784613068872),(26,1884385),(28,1843357),(29,29319845736440270149992480),(31,4649849668905177246855952763819621033412083729),(32,8523413674537390538894),(33,104576695600647841765367834),(35,76171182131349938307481675),(36,6368939076971017257972522568499240),(37,19109802627395240610011181250073182240),(38,36573843362474465589395478),(39,12987588814957059997728),(40,945853786672275573),(41,1842004685268148230),(42,623994324020023213065441337512),(49,1581152),(50,1966314),(51,37782289463144991374442527),(52,1103511113872875695),(53,623994626214472008344639209617),(54,76171182131349937167130738),(56,1017933926738903154),(58,33853944816850376856010792),(63,10551893412126692392977),(65,4219253764885110406635521900691482),(68,1085494515534741673),(69,1917158),(72,79724190687278),(73,623992811276126011666770133146),(74,1884207),(75,14905261979072161218600),(77,1916975),(80,8855419053355559501905),(81,136349642924089),(83,932356186829086859),(88,869297544567799922),(90,71032915212461105579409543),(92,1058470171138973835),(107,41210408780404306781052505768040062990),(108,29319845736435318991872026),(111,777460801270952862130324717608),(112,99517816004722),(113,1058470171944542347),(122,7564079388915934544008),(123,851283145454321821),(124,240188176272891670371462545434),(125,103916399558813),(129,534854175943384603354314457224),(136,120960977551507),(142,6936818041063652671602),(146,1098981675721973874),(148,37782916774043986778521632),(149,1085481321395085451),(150,29319808829428677921341469),(151,117277610963797497126060049),(168,93469629595694),(169,11806479223652350337056),(172,29319808829438023770046493),(174,71032730812578761746538634),(176,8634058125027579355278),(178,1966286),(181,114859759342597481028821024),(187,132504104607790),(189,6936818041062914310258),(196,1058466322848489614),(197,123709286916303),(198,1747432393037717551),(200,896312544523829383),(201,102816485294234),(202,71032472544653680582041734),(205,1687745),(206,1058448728514699406),(207,616562451916671906465533198450),(214,626446022704158281875865084041),(215,871582331471090706600543387680),(223,1040428282691068039),(225,1121523314097250473),(226,105563720744993),(228,581900130816564151434351984796),(230,981902925864427635),(231,134150553231474),(233,123155905781789),(241,19647221500728248306376718),(243,1008911880251736097),(245,65893393987035604224016527),(247,6936818041062712983666),(248,1589803657770450970),(250,129205167022126),(251,65288783368158364753354897),(253,1085494517682487497),(254,10551803340134145040398),(256,76171182131349938308202610),(260,1040455770481967273),(264,1035924132972314758),(265,222104838832168),(277,76170591763467142023053466),(278,309520072249192106574746091552),(279,3874104517194728964120),(281,9298167922280885215325),(282,101716571013289),(291,710640149700285549333606301718),(294,1085496714558021798),(304,8670983143871089336518),(306,309521584070535900715809177632),(308,8892371099301170503857),(309,8338896712343852466290),(312,103915594293390),(315,9298240006267967332527),(319,7674777888649368551563),(320,1062978718636040331),(324,981871590655615111),(326,1080969475833340048),(328,96768433111086),(333,30),(335,8671010148973494280327),(336,113809185431598),(337,1040428282355720238),(343,33851841631294956146851856),(344,106115422871725),(345,842266599142613106),(347,1040437628540108969),(351,12618554794363924963398),(356,113813212414094),(360,2140056527769685803014),(363,932341341542989970),(364,106115557187752),(365,1017931725836279922),(367,116010557792371),(369,1058472920589369458),(370,103366643761299),(371,32342344752912628957028366),(372,1040430481714544807),(375,517286689366230118061172669833153459150879),(376,1117016967099867250),(384,2535585955985303143781221217329166),(388,124807925784691),(390,1040448076048335047),(392,1058466323049865370),(400,1058448726903808046),(401,1058472919313989746),(404,972895730300936330),(406,8634058125027579117706),(412,1139513521673158771),(417,986403230916870298),(422,1017928976990093426),(423,128102769434758),(433,12765664862997775466522),(437,12987052816778924843040),(438,1117024664621293736),(441,8080642274973436698738),(444,1085496717980688557),(445,1040449725315334286),(446,1032479775902164654429017956383),(456,1884366),(457,986402131404865678),(459,19647258389713345988214801),(464,11806208973588706598929),(466,132503030800430),(469,65894353330339971014918343),(471,36574286124867380379582496),(474,581898014790542441863391010931),(475,138544975421531),(476,1040455773166624934),(479,986391134678147211),(482,1044962121573064870),(486,614090803631881119930512515220),(490,136352327991353),(491,1058448727910498350),(492,1040450275608436886),(493,12765628834200420605963),(494,8523391176882903441610),(498,1139539913509396685),(506,8080637785666051260531),(507,1067469673812541582),(508,1085481323139809415),(514,8892371099298821431468),(519,1058470171273437386),(521,1085495068377850032),(523,1080969473349263407),(524,27808651527870649867649038),(526,132503232192558),(527,710606902247952746125117874198),(529,916151799441142539984130727986),(530,27506087995559712257204238),(532,309519467786282299260091490318),(541,129207784546474),(544,1008911880251637793),(545,842268247806033966),(546,12765664863547799822362),(548,1085491219147604110),(550,927828394523099279),(553,116562259992721),(562,136355549659256),(567,12987070831177367224352),(568,916177787583101432530488442964),(571,118211795902578),(572,8855301933380122583070),(573,120410819158130),(575,117112149532786),(577,1116998273389240488),(578,118211661160562),(579,120410684416114),(584,1135043461982658749),(585,1058473471284396146),(586,1687665),(587,102816753819818),(589,1058449279075696686),(592,124259109585010),(595,1058448728514576526),(600,1139539913509134509),(603,106393220434204796455190560),(605,126035128862779262621941786),(609,1139534963089514610),(615,1135030266030686301),(617,1117015867252736089),(619,1058466873409659027),(620,124258908258418),(621,12987052816778052313120),(622,1058470170803527855),(623,1040445325121503367),(624,1058448728715903022),(628,4612122915974116933661),(631,1121523315976560841),(632,119311441690777),(633,1589819052812550214),(634,842274846889312426),(636,119859249930267),(637,74962256293718162583183475),(638,102816350888050),(640,1058449279075876910),(641,8670956116774760177821),(644,1581180),(649,94905288935630121780789279),(661,1040445325188653191),(668,37783396492986989851140125),(670,9298240006267967348906),(674,121510733349021),(679,1085496717980590253),(681,36574175444400737622622240),(682,76171477279255118063509618),(684,1058472916428152946),(685,12987016787981636993041),(693,986405429805555859),(701,129208120270962),(703,15436898419),(704,15705333875),(706,13651113095330674655303),(707,1135036313881682090),(709,8671010164368401842290),(718,9187537021625127215218),(719,74962256293718161576280232),(721,614090803705735664516096958635),(724,37783211921946417352228890),(729,113809051148334),(732,74962256293718161576337582),(734,896308694488260742),(735,1058459725174530187),(744,1080990919330308294),(745,1062978720179241074),(747,1058473471284658290),(751,29319845686888028321480733),(753,9298276030114096889970),(754,8670987641972487217325),(755,8892375592454766067885),(756,309512515282083774287235506198),(765,12618469225971206258775),(766,4665493998454194643506903682244640),(770,1058466322848080019),(773,1035941726299480203),(774,455612715245090992391564951686),(776,139104664068210),(779,2398328957001978265617),(780,71032952232058840738758770),(781,1058466322848104590),(786,9187537021627946123378),(789,37783101264017565484982304),(792,3383611),(793,83022926962826),(795,1860106499046129690),(797,8670987648569691291822),(801,9150666051479267508390),(803,1121520566325100658),(804,986406529451376754),(805,1139534964968824946),(807,8670811986191574941810),(808,1135041810500395123),(815,2892063),(816,76171477279255118197964914),(819,8707921672960638042284),(824,9150688574425945243852),(827,9003029041347177382002),(828,136355885326525),(829,986399381619105906),(841,213856219643910),(842,74962256311735308865028210),(844,220457719136328),(845,222652312666118),(847,990912325082046578),(850,3547451),(855,8338910223695174844530),(856,136347831410803),(858,65893947393870761792094364),(859,1058472919582457970),(860,1040455768535589002),(861,1040445326933483655),(864,128105185640615),(865,3547423),(866,1085496716705767594),(867,990912327095312498),(869,1085481321395208337),(870,1099007517198532722),(871,1974392),(872,32038452888361113923944458),(873,995413729243398294),(874,124255217016946),(876,9298240006267967250602),(878,8080516174183870578843),(881,16108044494),(882,846779546363838579),(883,1139513522210095258),(884,3579064710499651502097),(889,3547457),(890,222656742391880),(891,8117553798412234236019),(892,842266599142604915),(894,846779546028318867),(895,224306009833544),(896,986407080079573106),(898,70730683825120790760251596),(900,15705358383),(901,123623216985036756824997898),(904,3383639),(905,1121530463204606041),(906,3449175),(908,117658348617751),(909,9150593986729276547159),(910,1117015867454496920),(911,102816485187731),(918,3514721),(924,1824026575072108616),(925,1837537373954220104),(926,1040455772629491847),(927,1085494518957334697),(929,3383667),(934,37783396492999085485949016),(942,3416445),(951,1135036313881665675),(964,106390084321065885076029457),(966,9150621011629736509529),(974,284753715345052498618726211606),(976,118207567044691),(983,16107814959),(988,16108011726),(989,16108011694),(990,16108044462),(991,1058466322915647623),(1009,1751932692720738310),(1014,128656686448704),(1037,129206173704365),(1039,1085484072322023622),(1050,1966310),(1053,842271545871089778),(1054,8855148803293056737310),(1055,3383583),(1058,10551947470165694996502),(1060,792727003308638254),(1061,11806461178465904492561),(1063,3449209),(1066,842268248410013742),(1069,1062978718232862859),(1070,131956831895610),(1074,15436726319),(1076,623994324019910590635405590667),(1078,102816485367922),(1079,977397681265098894),(1082,8486466158039661658246),(1085,1058448728514674830),(1087,10551947470165694996494),(1090,1044962120431952007),(1092,1013423728900579470),(1094,4206091864026900660242),(1097,1085463728873414795),(1098,74962256293718159831400582),(1099,37783211944481459865616416),(1100,19647258394216945615552526),(1101,842269349062525062),(1102,3121505),(1105,1040450275608486038),(1106,1058470170803527819),(1108,2892097),(1113,120407060603014),(1114,102814874558598),(1115,3383643),(1117,76171182131347190535807123),(1119,542278793642921171429886263318),(1122,1013431426891784399),(1123,1040449725382910154),(1125,309521584070535900715876286496),(1127,963857192078991494),(1131,139103053766856),(1132,136354475982937),(1133,2892119),(1134,1843324),(1137,990912328437547147),(1139,309521584070576447957808676896),(1141,29319845722916825407553568),(1142,1062978718233223343),(1143,65288783368158364753363089),(1144,3416411),(1146,1085496714557874315),(1147,1085494517078286505),(1148,121508719665298),(1153,932347939015483531),(1157,129206173802669),(1158,1135039063399211180),(1160,1040445877024571527),(1162,96768432914478),(1163,37783211921949166198521888),(1164,990912328974688403),(1168,8302021239699354034383),(1170,132505379938511),(1172,129207784136843),(1173,1058466322848465038),(1174,129207784038539),(1180,1139531116342493384),(1181,986406529451647123),(1183,96218677321870),(1188,113259361591311),(1190,1040449725315760270),(1195,968388282987135177),(1201,123709890977992),(1208,309521584070549411513952895005),(1213,1966127),(1216,968387729405624455),(1218,29319698144468883111936022),(1219,138542827675707),(1220,1058448728581586990),(1221,134702725243050),(1222,29319698112917294823981078),(1223,29319698112917294823981070),(1228,1040449725517127830),(1229,12765709902292852490266),(1231,1013413832088191132),(1234,29319845736440270149648410),(1235,32039412254177976394006534),(1238,1040455772025503878),(1240,26599578134303431016497166),(1246,6862999541770848927915),(1261,36574286156395326617550880),(1262,8707921672962785788108),(1264,98416425255046),(1265,1040450275608510671),(1271,76171182131347190535807180),(1291,116008611299462),(1293,1085496717980950733),(1296,37783211944482009621430304),(1301,1040450275608019079),(1305,118207768879242),(1306,11806479192865622130720),(1307,1044962122310992040),(1311,116008611340426),(1312,134154512908402),(1314,1589839395187032124),(1316,37782916796570231252451357),(1317,1085496717980852429),(1319,11806479192865622065184),(1321,14314966168713455632424),(1325,102266595254418),(1326,986399382491603098),(1328,1044962122311327951),(1329,1058466323519676623),(1331,1058462474557808840),(1336,1040445877025063113),(1339,14020088512500852293692),(1342,121510599155912),(1347,1085485721589465289),(1352,12987052816778589241376),(1358,1040449725315375251),(1359,9150666051479267909830),(1362,12618090910408166268998),(1376,1966159),(1387,120410953375858),(1393,1917134),(1395,1687599),(1400,1062978720179503218),(1401,1425521),(1402,1966254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2536394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x3b4004801f0659 0xbc00780270982 0x2484219400f8032 0x13040768633065a) (w 0x20d200fc00f0032 0x10cc21a80b508aa 0x1df430b87ee804f 0x115c1ea85f50f62)) (q (w 0x1edc347868708aa 0x10cc50b8119004e 0x1304082801f147e 0x1ef200fc00f0032) (w 0x15fc496402788aa 0xfb442d8434805f 0x8541108594806f 0xdc21a890d005e))) (q (q (w 0x128c1e6802707da 0x113c0c5857308ee 0x1a04343868b04fe 0x3c00c84c1097a) (w 0x3b400f8003023e 0x1a1c27d8210804f 0x62c22a84770b02 0x27c053843300c2)) (q (w 0x7c00180270b7e 0xac00c84c1001e 0x661f58392801f 0x7e25f84e710dd) (w 0x9e4f1800f1145 0x29429586211221 0xde33c8a40805f 0xf62bd8a4b05c5)))) (q (q (q (w 0x9c1d18a63103d 0x19f413b405f87d2 0x12c4104821a80df 0x15ec03682530986) (w 0x1ce46d836a80db 0x9a03ec2bb0529 0x138c437408187ba 0x1982043c3a3004e)) (q (w 0x1a5419483890912 0x15ec34586870ba2 0x1a0400280030646 0x17443b78328811f) (w 0x26b4191868b0d02 0x10ca054c08f0af6 0xfc433885c7051e 0xe1c1c482010cee))) (q (q (w 0x1a043b785af06da 0x175c11c868b0d0e 0x23c2bd89ad0646 0x1a1c330408f8152) (w 0xfc400384890d02 0x1adc1c6839b073e 0x2a6047857b0876 0xa400483ed0c31)) (q (w 0x17b410a86430b5e 0x11fc23b868b0af6 0x23c21d86b70ba6 0x1a1c2bd80a90712) (w 0x16bc02a834c8053 0x174c34585ed042a 0x15ec05483890876 0x167a014c0290d0e))))) (q (q (q (q (w 0x17b436c8293042a 0x1c1f8842d0d16 0x10ec35b85d30052 0x15ec0548389011e) (w 0x299a014c6810d0e 0x121400440558736 0x19841d583a90153 0x1544ee83870d0e)) (q (w 0x184340808f0af6 0x26f202ac02915e2 0x1a1c07085a30082 0x10b41d3864f0012) (w 0xe2c25089dd0d16 0x2bc403080550712 0x106014808f0af6 0xe2c02ac68b0401))) (q (q (w 0xa402085c10d02 0x15ec10b8a368167 0x296c2d740b585ba 0x16e42f140b5816a) (w 0x243b78257016a 0x19841d583a9090a 0x15ec1c685dd0d0e 0xa40208681011e)) (q (w 0xe1c02a40b78166 0xa402085c10d02 0x85c343865280ab 0xe9c340828f0442) (w 0xfdc2bd83a30cee 0x17040478055016e 0x2ee05980290082 0x2f610b85ab0ca5)))) (q (q (q (w 0x164405e819f0c85 0x292c1d180bb0cee 0x2cc02a838d016e 0xa4340804104e6) (w 0x1f2014c57b011e 0x3dc08e4041843a 0xfa420787be80ab 0x4440c2407d93de)) (q (w 0x674111408f8a3a 0x1eda059c7b710f6 0xae43db40b78b3a 0x11bc44e86688177) (w 0xf2453040bd8a4e 0xf9417140bf804e 0xf62060c57b0e02 0x2a2061c38d05c6))) (q (q (w 0xea054c4c51456 0xee3e587c9076e 0x72c07a81c70881 0x2bc41e8868d0076) (w 0x19fc01486950bba 0x11a456b86630d2a 0x175c19184cb0036 0x842c584cd05c6)) (q (w 0x15ec0018a2b0752 0x168c17486668037 0x19fc2d140218cfe 0x14a425b403b870e) (w 0x276c3a980a10e5a 0x1e543e584650cb2 0x50c0e586750362 0x86c2d382430482)))))) (q (q (q (q (q (w 0x8424985990076 0x1b3407080e70c7e 0x1b5424282db09b2 0x2a4004871d099a) (w 0x102c1f384070cfa 0x10ec2f08af107c2 0x3040618029070e 0x8600d857b0c96)) (q (w 0x1c242826b0cc1 0x85c44a403b8af6 0x10ec12a80b50bc6 0xd3423b80c3070e) (w 0x6c01d80090af6 0x30c23b84c48143 0x229405040b585c6 0x15ec2ee80090812))) (q (q (w 0x2bc400d803b016a 0x6c01d800900c2 0xee2bd80b50876 0x17143db85dd0f5d) (w 0x24b41f3825506f6 0x1862bd80b50876 0x2405484850c49 0x8400d803b00c2)) (q (w 0x155430886cc8043 0x14dc1a088e68077 0x188c33f85ea80c3 0xc8a050c2150576) (w 0x6e00d80250752 0x1b92012c3a3153d 0x37a054c359049e 0x1a941bb83750452)))) (q (q (q (w 0x5ec3db40b58de6 0x1ee403686e28183 0x2a610c80a88187 0x842062c5ad0bcd) (w 0xfac4a6800300ba 0x27c1f58393013e 0x38c0958064818f 0x29c02e82970b1a)) (q (w 0xc04f80c710ea 0xfac04f839307d6 0x40c06b87c2813f 0x9fc3d184170786) (w 0x1a1c2b6856f0d1e 0x1c00181270d16 0x23403b809f0f6e 0x23144b18541002e))) (q (q (w 0x6404e88e30a76 0x238c4b188c512ae 0x38c384400387d6 0x192428e80810afe) (w 0x23604f87b707d6 0x27604f809b0f6d 0x1f5446c84f306d5 0x1f1c40f838f0d0a)) (q (w 0x11a428e8521093e 0x5c001808d0a3e 0x16435b87bb07d6 0x23400383f5013a) (w 0x1f2c1f5809f0032 0x11244bd40038006 0x19fc4bd40198f6e 0x643e58a490fae))))) (q (q (q (q (w 0x172c2e787950f82 0x10c421b8017013a 0x1740b980570306 0xfac04f87b70006) (w 0xc26b80088007 0x16605289808033 0x1a1410a881b0189 0x1b14463828104b2)) (q (w 0xf841c3844b0bba 0x2363df801880bb 0x6ea04ec2670169 0x73400d409f9292) (w 0xdec00f80268037 0x29e36587b6803f 0x1eda05ac22f0cb1 0xb043db40c59126))) (q (q (w 0x204c2748808818f 0x1eda064c79b0fce 0xac43db40cb856a 0x33e12487b6819b) (w 0x1eda068c1c30f6d 0xd6408e40d3894e 0x1614552405580aa 0x149c23686410096)) (q (w 0x11bc39387430e22 0x1b603687b681af 0x263a06dc4dd0f6d 0xcec09740dd829e) (w 0x43c34d86930426 0x1bcc361884b037a 0x15a40ad815f0e62 0x25243b8843f0dd2)))) (q (q (q (w 0x109c4c240df8f8a 0x38620f81bd0842 0x1f5a071c0610fad 0x134406b40ed949e) (w 0x14e401c879481df 0x3de107860c81eb 0x1f0446c80df0fa9 0xdaa06fc7c70f86)) (q (w 0x743e240ff948a 0x4e0098376803b 0x58c06cc3b701b1 0x5c3e0867f0f96) (w 0x3643e541038d16 0x40e08187c881b3 0x10ba083c00b004d 0xf4421b87150bf6))) (q (q (w 0x21fc212898f0d7e 0x1f12084c46d02c6 0x20c21941118206 0x212c19d80968107) (w 0x1bcc349869b025e 0x2a443b8873100f2 0x1dc041843708b2 0x1f2c086810f0212)) (q (w 0x11b40b188d90f3a 0x25c07a87d6812f 0x41c3e387c308da 0x19fc3e287c10faa) (w 0x28cc4cc40978206 0xf4403b842508d2 0x231c219871d07c6 0x40e1d180270e0a))))))) (q (q (q (q (q (q (w 0x4144c685e91039 0x13c423b83d51332 0x40c21b844b124a 0x58c013803d099a) (w 0x25c3e087c30d16 0x174a01ec1110cfe 0x175c219828f0c26 0xec20241038646)) (q (w 0xe6c1c6803b88fe 0x24525854f0206 0x40e2bd873d0172 0x24081803b1249) (w 0x15ec2a780b90e7a 0x11bc25d87288077 0x58c46c87cb0a4e 0x1f0c3e787d7067e))) (q (q (w 0xec3e0867f0d16 0xee04b8111007a 0x1f043e180670fad 0x1f2433f803b0f6e) (w 0xf63e8803b802e 0xd8a04bc7c50be6 0x43429288b7134e 0x12c393807b00f2)) (q (w 0x236454881090f3a 0x2c22380270f8e 0x106c2c187cb0ee2 0x23ba025c7c102c6) (w 0x41422987950202 0x11b43ce808302b2 0x2c00f87c711b2 0x58c18180a30f96)))) (q (q (q (w 0x23642a987ca803f 0x26400f81070107 0x1edc3e087d50096 0x25c01e85f50bde) (w 0xe8c130401f8f92 0x4344d3404b804e 0xfc42283630a5e 0x1bac376883f116e)) (q (w 0x78c1d0807b00f2 0x12c3ca87c7067a 0x1dc40328011055a 0x17bc2fa81630836) (w 0x11b407a88dc807f 0x1edc04c80870f8e 0x1f543e0803f0bea 0x7c04b803b007a))) (q (q (w 0x7e3e180170f92 0x82012c025004d 0x6b40a6403f8226 0x1f5c3ca80fd0406) (w 0xc0c2ac833f067a 0x2643b8404b8146 0x21144c68247088e 0x294c009407b82c6)) (q (w 0x1cc403c86f30d26 0x1dc4223855b131e 0x2a4444681f08027 0x1e5203cc60f054e) (w 0x12c03c812d03ee 0x1ec082810f0026 0x3543e388d90016 0xc1c1858009007e))))) (q (q (q (q (w 0xa418180a30f96 0x1f5401e87c102c6 0x15ec04b80b90e7a 0x940418af3003e) (w 0xa42bd803d0faa 0x4e04b801f0076 0x1f24009803b00c9 0x159a009c0170f86)) (q (w 0x11c200fc4390a6a 0x54c03a40298af2 0x1d74375866b0cda 0xa201dc6bd107e) (w 0x1bd4387870b0e66 0x57c29986990dfe 0x6ec53b801f09b6 0x20fc3a1875d0e5a))) (q (q (w 0x293c37586ed0de2 0x25243eb833f0c82 0x14142c187c50faa 0xe7c0ca403d8026) (w 0xfe2648a2b098a 0x37c46c83071195 0x7f40828795007e 0xa94154803b00fe)) (q (w 0x16c4009800b0ee2 0x19043e0833f0c06 0x19fc01e87d50fae 0x1f144a485b10f82) (w 0x1cec2b3403b8f96 0x1ccc3878028807b 0xc439c869909a2 0x29dc00f84db0a66)))) (q (q (q (w 0x1d0c3ae884f0e5a 0x1bac37686ef0de2 0x14c01e401f8c82 0xdaa014c0850842) (w 0xfc3e388d90062 0x1e5401481bd020a 0x213c19384db02aa 0x1d8436186a50e5a)) (q (w 0x97c33587650ec6 0x28d411482af04ce 0x190400f8153149e 0x160c00587d7067e) (w 0x1f5430085b10a0a 0xec05687c10cfe 0x1f2c3e280130c06 0x38200fc7c51582))) (q (q (w 0x1f1c00e87d509a2 0x7c2bd801300e2 0x37200ec7c50f96 0x7e1da8077086e) (w 0xa626888e70fad 0x148446b8031930e 0x17c3e386bb0032 0x147201dc3e903f6)) (q (w 0x14840468019003e 0x19fc3e3803109a2 0xfa43e0803b00be 0x1f2c3ea801d0026) (w 0x235c03b8188803f 0x1f5c2a5879503fa 0x1b0c3e087d10e9a 0x1f1c268836b0e62)))))) (q (q (q (q (q (w 0xc61f485210102 0xc400c86bb15e9 0x7c3ea87cb07d2 0xc4200fc013003a) (w 0x1cf400484870ab2 0xc00f857b0c76 0x763e18013003a 0x29c200fc1650d16)) (q (w 0x1a52018c963118a 0x113c1d384550022 0xc40468019011e 0x7400f83e90006) (w 0x4600b81b50026 0x2b8a00ec5450031 0x43c3f1401f8022 0x63414381bb037a))) (q (q (w 0x1dc1e184328063 0x11f44d88149071a 0xee28d8469001e 0x276c39583b30065) (w 0xec21b8a91130a 0x1484320800b0c06 0xc00480fd1166 0xce26880610f2a)) (q (w 0x160405085bd0b1d 0x15ac492403b869e 0x51c101803b08a2 0x3f401981050292) (w 0x2c00185830012 0x1843ca833f0052 0x1cf437b84d10fae 0xb419f80290a42)))) (q (q (q (w 0x28c3e587cf0fae 0x1f0408387c70606 0x160400f87d50026 0x1f5a014c67f0022) (w 0xa43e584d104ca 0x1f0408387c70cfe 0x44032801f0faa 0xc2014c7c3002e)) (q (w 0x23ac39886450d86 0xcfc268836b1442 0x1cc42da809c8063 0xcfc1b580ff11d6) (w 0x12bc17982dc8067 0x11ec4ed80510c7e 0x16541c684370b32 0x87c1fc82c91222))) (q (q (w 0x1a7c00480a5074e 0xcc29085370f2a 0x1f5c00587c7005a 0x343e087cf11b2) (w 0x7c008867f0006 0x1f2c00980290faa 0x4600880648027 0x1a2c3e180170026)) (q (w 0x19fc41a80118022 0x7e00883908027 0x22dc3ae82ef0a25 0xcfc37586ed0c62) (w 0xb600987d68053 0x97c0a9830b0da1 0x16a40148917008a 0x58c2938301045a))))) (q (q (q (q (w 0x1f24033833f0c82 0x1f542d8802d0067 0x2a1c3e3403b8f82 0x8ac2908a5d01fe) (w 0x1a94193814f0a3a 0x1ac419f866b0eca 0x17342e782450fae 0xec50d83e90b8a)) (q (w 0x442bf87d50f82 0xee3e5801f0026 0x22019c0330fa9 0xf645d807d0006) (w 0x21743eb80330f72 0x16c400980110afe 0x4404587cb0076 0x1f0c00888350d16))) (q (q (w 0xce02c87b68027 0x2a4429084370119 0x1e84237403b86d6 0x20fc47887270a16) (w 0x17f201fc5270d7a 0x97c15740458bfe 0x159c32b80af0b52 0x1bb43948a4f08de)) (q (w 0x1f24293842906fa 0xcfc185830709f2 0x1bb41be87c88097 0x114301804b146a) (w 0x1f543e5833f036a 0x4c00887c1005a 0x11600888350d16 0x22fa025c0770375)))) (q (q (q (w 0xc9a028c1b9029e 0x1b6c12f800102be 0x43408782d3111a 0x1a94527804900a2) (w 0xec39886f30d86 0xc2c18387cb11b2 0x61f485b1067e 0x1bc4396803b0f95)) (q (w 0x343e38001146a 0x1143ea8283003e 0x600987c1005a 0x1dec1a1814f072d) (w 0x1b4a006c45908a2 0x121c30287c700ba 0x1efc29080090062 0xfa440a800d011a))) (q (q (w 0x1edc43285ff0006 0x1143ea833f0002 0x4400987c1005a 0x20d434580110116) (w 0x600b87c30022 0xbc4004400d8d0a 0x4e32f80508023 0x5200fc68d00c9)) (q (w 0xc4438183b108d2 0x53c029879514ba 0x6f40dd81fd021e 0x1cc439386c30e22) (w 0x160c00f83e90076 0x23643ea87c70836 0x24e407140158ac2 0x22cc0c280f10f2a)))))))) (q (q (q (q (q (q (q (w 0x24ac30d8189074e 0x5403b801f07d2 0xc0da87d511b2 0x4200ac0630ac2) (w 0x7c2bd863b0e7a 0x4a008c003002a 0x4e1f4803b09a2 0x66c08380110f81)) (q (w 0x16c406b85088023 0x1f5403288d90f92 0x41c20d87c70ac2 0xe2c02340158022) (w 0x11a445b86611336 0x149c23789a50e4e 0x1f2427c86830fae 0x1584008806511b2))) (q (q (w 0x3c4f084d8803f 0x7e00a801e801f 0x7c012857b00c9 0x36200ac68d002a) (w 0x5943e484f90cfe 0x5400885610f8a 0x4600b868900c6 0x5621a81910421)) (q (w 0x4634680111069 0x1db43d887890f69 0x4414d401f8f52 0x1334013878c8023) (w 0x87c3db402589a6 0xc644287b6805b 0x1eda022c2510f6d 0x8743db4047851e)))) (q (q (q (w 0x14648187b68093 0x1eda029c5e50f6d 0x24fc3db405984e2 0x17e47b87b680bb) (w 0x26b2030c8ed0f6d 0x8d43db40638506 0x1c60ae87b680cf 0x1eda03ac54f0f6d)) (q (w 0x1bf43db40798256 0x1f627a87b680f7 0x1eda03fc73f0f6d 0xdcc3db40818dba) (w 0x21647a87b68107 0x1eda043c1bf0f6d 0x2e43db408d8392 0x22604487b6811f))) (q (q (w 0x1eda04bc4df0f6d 0xb5c3db4099877e 0x28610487b6813b 0x1eda034c0690f6d) (w 0x24c3db40a38c16 0x29614f87b68127 0x1eda056c24d0f6d 0x1cf43db40af9136)) (q (w 0x1ae03587b68173 0x1eda06ac1ef0f6d 0x1bc3db402f805e 0x10602087b680df) (w 0x1eda02ac0550f6d 0xadc3db40c38186 0x36635d87b681af 0x2200ac0150f6d))))) (q (q (q (q (w 0xf4421a40dd8b66 0x12e42838077071e 0x1b0c38888b7037a 0x191a06fc7310e4e) (w 0x14c1c640e188fe 0x3c01080e1033e 0x2dc05c808f0012 0x3e2bd84ef007a)) (q (w 0x18ac09486070bbd 0x1e8a010c33f0a6e 0xf601580110002 0x843eb40538cfa) (w 0x62400e88d70f2a 0x152c076401d8032 0x78c39887950de6 0xa843b8804f055a))) (q (q (w 0x64290801d00ee 0x1f2c3e883e901b2 0xa4527401980ca 0x1f5c19f85270c56) (w 0x1e8c00c87c900a6 0x1f0c3e087d10f96 0x6601588350022 0x64032867d001d)) (q (w 0x3e00b803d106a 0x3c00886870001 0x343d140018536 0xac000800d8022) (w 0x1a1401e400192f6 0xac00681650002 0x372006c31f0003 0x28c1f480150cf6)))) (q (q (q (w 0x36c2bf800103ea 0x2007c00107d2 0x21b4000401185aa 0x761ab80008033) (w 0x2010c3550001 0x20ec000402983ea 0x13e0c18000807b 0x2029c1810001)) (q (w 0x5b4000408f82e2 0x3661978000816f 0x206dc3330001 0xd7400040dd8662) (w 0x38e19a800081c3 0x2067c0cf0001 0x13f40004045808a 0x3d61ad800081db))) (q (q (w 0x207ec3590001 0x14400041018656 0x40e4c5800080a3 0x2084c67b0001) (w 0xacc000406180c2 0x44e17280008223 0x208ac2d90001 0x494000407180e2)) (q (w 0x4661eb8000822f 0x208dc8550001 0x1ad4000411d892e 0x4863738000823f) (w 0x203dc07b0001 0x1c7c000407d80fa 0x20604080008247 0x2092c6c70001)))))) (q (q (q (q (q (w 0x22d400041298886 0x30606080008257 0x2096c8a50001 0x234000412f8dca) (w 0x4c624d8000811b 0x2099c4e10001 0x140c00040fb81f6 0x4de2808000826b)) (q (w 0x2066c0cd0001 0x26400041399232 0x4ee4c480008133 0x209ec6f90001) (w 0xde4000413f8466 0x51619c80008283 0x20a3c1eb0001 0x1a400040b18162))) (q (q (w 0x28e051800080d3 0x2006c00d05a1 0xc8400040938126 0x29605280008293) (w 0x20a5c1930001 0x35400040af815e 0x1be037800081ab 0x2036c06d0001)) (q (w 0x24ec000405580aa 0x2ce0598000829b 0x2069c0d30001 0x30c00040a98152) (w 0x17602e821a8003 0x46e0a580c38236 0xe4200ac3d10029 0xddc3e1400f801e)))) (q (q (q (w 0x3c04541538de6 0x31c33f806a801f 0x242d980c280d7 0x1c2061c1110296) (w 0xcc05940719252 0x34a019c03f0096 0x6e40de814f00ee 0x131c21680d2807f)) (q (w 0x141c2868469029e 0x22dc01f810507a2 0x1d943ad87c70d86 0x2f433484cd09a2) (w 0x1f243eb86410a4e 0x15fc2e385cd0b9e 0xfe01487d50cfe 0xcc07481490011))) (q (q (w 0xa405180c3029e 0x266c03b80148067 0x1c9c36188b70376 0xcc3e3836b0e62) (w 0x53c3e487d70a4e 0x19fc051803f0186 0xa43ea800f106a 0x1f2c41a86850f46)) (q (w 0x1a340538440801f 0xe440148835001e 0xa84094400f8116 0x342db862e802b) (w 0x43c0b583db0a0e 0x22dc3a1875d021a 0x1c9c39480df0de6 0x1ea006c46d0e62))))) (q (q (q (q (w 0x3a019c21b01ea 0x86a007c0350056 0xa457140358296 0x8f411b8290807f) (w 0x14c02780088097 0x22e099806480f7 0xde0928487006d 0x86a051c02900c9)) (q (w 0x35c0a580a7819a 0x2f605180b3801e 0x50c3e187191131 0x1a04061c7a3041e) (w 0xa6405d844d1332 0xcc15180670096 0x1dc05e800f01c2 0xb7c098833701a6))) (q (q (w 0x4f407580e70296 0x25c2019c08b0146 0x1f5c3e48771055a 0x3ec3ca80bb8f86) (w 0x85401c8092819b 0xc4434887d1019a 0x4c406987d50542 0xcc0b2814b05be)) (q (w 0x19404580a3017a 0xd60a280348067 0x2019c0170065 0xa44016800900a2) (w 0x36c13a8111001e 0x592000c0330146 0x86c0888049013a 0xcc04580190002)))) (q (q (q (w 0x452000c0a3001e 0x29f409c403381ae 0xe601380bf029a 0x23643e5853711cd) (w 0x22e3ea87d70f2a 0x24e03f821b0246 0xcdc06780290b02 0x2e405780390d16)) (q (w 0x3c00080290b02 0xee402381608073 0x24a023c0290746 0x16040238337019e) (w 0x37401c868b0052 0x86c09080b9015e 0xa42c0800f00fe 0x32201cc0cf0002))) (q (q (w 0x4401c40938e36 0x1fc10d80b9015e 0x16040678001001e 0x5c0148ae30052) (w 0x132c0f3808a8023 0x2b403a868b0b1a 0x3ac19b821b0152 0x52c09e80b301e6)) (q (w 0x22401a81330262 0xe6008800f0002 0x22a03ac01101c5 0x2664571407f8d16) (w 0x86c07580fd00fe 0x52c09e833705be 0xd6044803501b6 0x1f2c23785270019))))))) (q (q (q (q (q (q (w 0x1d2006c7c711b2 0x440078001006a 0x2902008c0170072 0xd624280270922) (w 0x943e580730969 0x73c234860d0e32 0xbf4267820f1482 0x86c241805505fe)) (q (w 0x3fa012c7c7019e 0x1f5c3e487cb0a4e 0x17c21586230b9e 0x9402085a7074a) (w 0x1ac345868d0b06 0xcdc01780cf0052 0xdc33f80350f8e 0x2bc06a803d0faa))) (q (q (w 0x40078011005e 0x9600b803f008a 0xf5438c84d30099 0x23e420980f70b32) (w 0x8ac3e3812708d2 0x120c041851f0a3a 0x1f2417387ca806b 0xd43d187cf0f8a)) (q (w 0xf4062805100b6 0xa442e98795005a 0x1dc3ea827d01fa 0x38c08d821b083a) (w 0x22408880db0296 0x1a34345867f004a 0x600780010022 0x2b8a008c8f10085)))) (q (q (q (w 0x3c02980af0172 0x9601485810002 0x1f0a01ac67f0145 0x1f3c3eb87c9001a) (w 0xd4346868b0f46 0xa42c0800f008e 0x3601f80250146 0x2dc0638087015d)) (q (w 0x1a3434581e70882 0x400780a3001a 0x1f2c1a38896801b 0x1f5c3e487c311b2) (w 0x45c3ca80258c7e 0x2bc0608053153a 0x1a34345867f005e 0x3400081010146))) (q (q (w 0x74a006c03f001e 0xa60e287950d1e 0x30a006c0170019 0x12c004829901ca) (w 0x15c15082a300ce 0x7402e821b00ee 0x514341812b066e 0x3c04b8001119e)) (q (w 0xc2421a402f801a 0x44c0a3811f013a 0x1a040174035811a 0x124151823f078a) (w 0xd40a2801d0436 0x3c04b807b0256 0x1a4200ec00d0002 0x15c434402f8066))))) (q (q (q (q (w 0x25c424800904ea 0xa344cf4037801e 0x54414882a104ea 0x16444482ca8073) (w 0xa8405d403f8276 0xe40248309007e 0x1e5401780330fa2 0x4ac01a801d0a7a)) (q (w 0x3c04b87d500f6 0x2200ec00d0002 0x740b2402f80a6 0x3a407884ca803b) (w 0x23c04b80088067 0x740324039816e 0x2a740428008803b 0xe4007403f801e))) (q (q (w 0x10619b807e8073 0x19fc01f8039006a 0x74000809700f6 0xc201cc00f001a) (w 0xc60a880230c3a 0x13c0408009005a 0x3400e800100a6 0x31c055403f801e)) (q (w 0xcc18481510522 0x1c40958085030e 0x19fc02081368067 0xe401f80330256) (w 0x10e000800d003a 0x11604984cf0889 0x44c390833702a5 0x2143458187008a)))) (q (q (q (w 0x1f1c021829902ee 0xfc0a7812b0066 0x7433f80010072 0x27c3d14033801a) (w 0xb3421187470d86 0x86c3e3802101b2 0x54405687d50036 0xcc052802d0512)) (q (w 0xfc03885770cfe 0x224000814f0072 0x6e007800d003a 0x86007809700f5) (w 0x1f5c3e480110f29 0x1f1c008c1bb0d7a 0x4ac03b8a9d0f46 0x25c0a789151092))) (q (q (w 0x7433f8021001e 0x61a019c001001a 0x4ac020811300f2 0x8433f803304d2) (w 0x3400e8001012e 0x7600d8581001e 0x5c00e801b15c5 0x35c05880a68037)) (q (w 0x1b4032401d801e 0xe6007801b0067 0x15642bd85871091 0x94520403f801e) (w 0x2a7405b80f10f2a 0x1e4010803d0012 0x19fc345801d012e 0x3400d800f0072)))))) (q (q (q (q (q (w 0x132c01240218002 0x3c43ca858d1482 0x4ac36a80ed01d2 0x7404082911092) (w 0x3c01c867f0d16 0x96000800d0036 0x1fb41bb86370dd5 0x3c40048099027e)) (q (w 0x364520833708d2 0x32c10d80190206 0x740a780250532 0x19fc01f868b0112) (w 0x3400d800f0072 0x2122004c0210002 0x3c002802d0062 0x2409580288037))) (q (q (w 0x400680390036 0xb7c18880648003 0x52c07187d1092a 0x28c09e40098146) (w 0x86c07e80da801b 0x6ba00dc3a301a2 0x1c44379872706ee 0x199426682bf0e2e)) (q (w 0x1842f6838b0ca2 0xa8c1c7842d0532 0x3ec03e80d10b56 0x2a434382a1066e) (w 0x19f434480d30262 0x28407d80da803b 0x6c3e3801d0b02 0x24051800f0002)))) (q (q (q (w 0x11b40ab84188037 0x22a400f401d8f92 0x11e43d287ab06ee 0x133c4cc87c7003a) (w 0x278403b82a1066e 0x4c4343879505be 0x19f4344813301a6 0x1c004800f0002)) (q (w 0x52c032801b001a 0x3e2003c1650146 0x1ea43d5846d107a 0x1f1c1e880770022) (w 0x2a74485801500b2 0x1a1c01b836f099e 0x1a24095812f00f6 0x28c00780010cfa))) (q (q (w 0x260328007029e 0xa442c4800b0cc9 0x162438980c8801b 0xa843908119088a) (w 0x1bc14c82cb02a6 0x19f434384cf0d12 0xdc54e87c7001a 0x1a401a811d066e)) (q (w 0x3c000867d00de 0x86410b814f0146 0x1c004807b0256 0x4ba003c16500ca) (w 0x1a24165828d04ea 0xa44048802301a2 0x1a004c02d02a2 0x40518009002e))))) (q (q (q (w 0x1a140078033001e 0x254000c02b0002 0x1f442fa8000800f 0xba006c67f0013) (w 0xc495861b074e 0x465738000801f 0xd2442780b5075d 0x1cac29b83470696)) (q (w 0xec3ca808b0216 0x1ac446c81350026 0xfa434281fb0faa 0x2c01387c70fae) (w 0x3bc36740138f96 0x1f5c3e580130f92 0x2c01387c70836 0x2404d868b0b62))) (q (q (w 0x1c00687a30022 0xfb409640098002 0xac00b80088017 0x3c08486b88013) (w 0xc004857b07d2 0x18c250830c8007 0x360048001007a 0x175c19180190d81)) (q (w 0x3400283a70d5e 0xc00581411496 0x1f44083809b0af6 0x2400880010bea) (w 0xe 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h55 h61 h91 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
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
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2536394 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4115,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z812,(R u34 Z1924 34),(R u63 (R u55 Z2826 55) 63)⟩,⟨Z315,Z1126,Z2102,(R u128 (R u127 Z3293 127) 128)⟩,⟨Z498,Z1337,Z2274,Z3642⟩,⟨Z663,(R Z1653 u95 95),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3918⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4154,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z964 u81 81) u91 91),(R u55 Z1968 55),(R u128 Z2905 128)⟩,⟨Z343,Z1191,(R u98 Z2151 98),Z3333⟩,⟨(R Z561 u91 91),Z1455,Z2329,Z3741⟩,⟨Z714,Z1781,(R Z2670 u50 50),Z3960⟩⟩,⟨⟨(R u1 Z201 1),(R u82 Z1011 82),Z2025,Z2966⟩,⟨Z392,Z1218,Z2211,Z3465⟩,⟨Z611,Z1510,Z2359,Z3823⟩,⟨(R Z772 u111 111),(R u98 Z1828 98),Z2736,(R (R Z4034 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1082 18),Z2055,(R u128 Z3109 128)⟩,⟨(R u1 Z426 1),(R u18 Z1290 18),Z2247,Z3591⟩,⟨Z633,Z1540,Z2435,Z3876⟩,⟨Z789,Z1881,Z2787,Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4124,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z820,(R u98 Z1937 98),(R u55 Z2863 55)⟩,⟨Z328,(R u55 Z1145 55),(R Z2112 u97 97),(R u128 (R u127 Z3297 127) 128)⟩,⟨Z517,Z1411,(R Z2298 u47 47),Z3670⟩,⟨Z667,(R u98 Z1736 98),Z2624,Z3929⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4160,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z981 18),Z1988,(R (R Z2933 u59 59) u61 61)⟩,⟨Z347,Z1199,(R u98 Z2158 98),Z3352⟩,⟨Z565,(R (R Z1473 u31 31) u61 61),Z2333,Z3759⟩,⟨Z718,Z1792,Z2681,Z3971⟩⟩,⟨⟨(R u1 Z211 1),Z1051,Z2039,Z2995⟩,⟨Z400,Z1230,(R (R Z2221 u111 111) u123 123),Z3491⟩,⟨Z615,Z1519,Z2364,Z3854⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1839 98),(R Z2749 u119 119),(R (R Z4040 u27 27) u91 91)⟩⟩,⟨⟨Z262,(R u18 Z1093 18),Z2064,(R (R Z3198 u61 61) u64 64)⟩,⟨(R u65 Z443 65),(R u18 Z1303 18),Z2254,Z3613⟩,⟨Z647,Z1548,(R (R Z2460 u47 47) u64 64),Z3895⟩,⟨Z794,Z1892,(R Z2801 u114 114),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4131,(R u1 Z99 1),(R u1 Z99 1)⟩,Z829,(R u98 Z1944 98),Z2875⟩,⟨Z332,(R (R Z1177 u95 95) u119 119),Z2117,(R u128 Z3316 128)⟩,⟨Z539,(R Z1415 u27 27),Z2307,Z3716⟩,⟨Z671,Z1751,(R (R Z2642 u119 119) u123 123),Z3938⟩⟩,⟨⟨Z172,(R u18 Z986 18),(R (R Z2008 u111 111) u119 119),Z2946⟩,⟨Z377,Z1210,Z2170,Z3434⟩,⟨Z590,(R (R Z1496 u95 95) u125 125),Z2339,Z3764⟩,⟨Z722,Z1799,Z2700,Z3977⟩⟩,⟨⟨(R u65 Z225 65),Z1063,Z2043,(R Z3016 u114 114)⟩,⟨Z404,(R (R Z1256 u17 17) u27 27),Z2229,Z3521⟩,⟨Z619,Z1528,Z2370,Z3861⟩,⟨Z780,Z1852,Z2755,(R (R Z4046 u27 27) u91 91)⟩⟩,⟨⟨Z293,(R u82 Z1107 82),(R Z2086 u33 33),(R u128 Z3214 128)⟩,⟨(R u65 Z450 65),(R u82 Z1319 82),Z2258,Z3618⟩,⟨Z652,Z1606,(R u128 Z2478 128),(R (R Z3901 u27 27) u91 91)⟩,⟨Z804,(R Z1900 u97 97),(R u63 (R u55 Z2811 55) 63),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4137,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z910 82),Z1955,Z2901⟩,⟨Z336,Z1182,(R u34 Z2132 34),Z3324⟩,⟨Z547,(R Z1443 u91 91),(R (R Z2323 u111 111) u125 125),Z3726⟩,⟨Z703,Z1777,Z2647,Z3946⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1000 82),Z2013,(R (R Z2960 u123 123) u125 125)⟩,⟨Z382,Z1214,(R (R Z2196 u47 47) u59 59),Z3458⟩,⟨Z598,Z1501,Z2355,Z3800⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1811 34),(R u55 Z2716 55),Z4019⟩⟩,⟨⟨(R u65 Z232 65),(R Z1070 u81 81),Z2047,(R (R Z3092 u59 59) u64 64)⟩,⟨(R u1 Z415 1),Z1271,Z2236,Z3553⟩,⟨Z628,Z1534,Z2378,Z3868⟩,⟨Z784,Z1867,(R Z2776 u50 50),Z4055⟩⟩,⟨⟨Z302,(R u82 Z1115 82),Z2094,Z3222⟩,⟨(R Z483 u2 2),(R u82 Z1328 82),Z2265,Z3633⟩,⟨Z657,(R (R Z1631 u31 31) u64 64),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3909⟩,⟨Z808,(R u34 Z1910 34),(R u63 (R u55 Z2820 55) 63),Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4118,(R u65 Z24 65),(R u65 Z24 65)⟩,Z814,Z1929,Z2859⟩,⟨Z317,Z1129,Z2103,(R u128 (R u127 Z3294 127) 128)⟩,⟨(R Z510 u66 66),Z1394,Z2275,Z3651⟩,⟨Z664,(R u34 Z1719 34),Z2594,Z3919⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4156,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z967 u81 81) u91 91),(R u55 Z1970 55),(R Z2908 u119 119)⟩,⟨Z344,Z1192,(R u98 Z2152 98),Z3337⟩,⟨(R Z562 u91 91),(R (R Z1469 u31 31) u61 61),Z2330,Z3746⟩,⟨Z715,Z1789,Z2678,(R (R Z3964 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1012 82),Z2028,Z2977⟩,⟨Z395,Z1222,(R (R Z2217 u111 111) u123 123),Z3467⟩,⟨Z612,Z1513,Z2361,Z3833⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1829 98),Z2745,(R (R Z4035 u27 27) u91 91)⟩⟩,⟨⟨Z249,(R u18 Z1087 18),Z2056,(R u128 Z3114 128)⟩,⟨(R u65 Z434 65),(R u18 Z1297 18),Z2250,Z3595⟩,⟨Z634,Z1542,(R (R Z2456 u47 47) u64 64),Z3878⟩,⟨Z791,Z1882,Z2788,Z4063⟩⟩⟩,⟨⟨⟨⟨Z88,Z4127,Z88,Z88⟩,Z821,(R u98 Z1938 98),(R u55 Z2865 55)⟩,⟨Z329,(R Z1150 u31 31),(R Z2114 u97 97),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z519,Z1412,(R (R Z2299 u47 47) u61 61),Z3672⟩,⟨Z668,(R u98 Z1739 98),Z2630,Z3931⟩⟩,⟨⟨⟨Z158,Z4162,Z158,Z158⟩,(R u18 Z982 18),Z1991,(R (R Z2934 u59 59) u61 61)⟩,⟨Z348,Z1200,(R u98 Z2160 98),Z3399⟩,⟨Z581,Z1481,Z2335,Z3760⟩,⟨Z719,(R Z1794 u97 97),Z2682,Z3972⟩⟩,⟨⟨(R u1 Z212 1),Z1052,Z2040,Z2997⟩,⟨Z401,Z1234,(R (R Z2222 u111 111) u123 123),Z3493⟩,⟨Z616,Z1520,Z2365,Z3858⟩,⟨Z777,(R u98 Z1840 98),(R (R Z2750 u119 119) u125 125),(R (R Z4041 u27 27) u91 91)⟩⟩,⟨⟨Z275,(R u18 Z1094 18),Z2065,(R (R Z3199 u61 61) u64 64)⟩,⟨(R u65 Z446 65),(R u18 Z1305 18),Z2255,Z3614⟩,⟨Z648,Z1549,(R Z2461 u64 64),Z3896⟩,⟨Z795,Z1893,(R Z2804 u114 114),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4132,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1948 98),(R u128 Z2896 128)⟩,⟨Z333,(R (R Z1179 u95 95) u119 119),(R u34 Z2119 34),Z3317⟩,⟨Z542,Z1432,Z2309,Z3718⟩,⟨Z694,Z1756,(R Z2644 u123 123),Z3940⟩⟩,⟨⟨Z184,(R u82 Z997 82),(R (R Z2009 u111 111) u119 119),Z2948⟩,⟨Z378,Z1211,(R (R Z2191 u47 47) u59 59),Z3439⟩,⟨Z593,(R (R Z1497 u95 95) u125 125),Z2341,Z3773⟩,⟨Z723,(R u34 Z1802 34),(R u55 Z2703 55),Z3979⟩⟩,⟨⟨(R u65 Z226 65),Z1064,Z2044,(R Z3017 u114 114)⟩,⟨Z405,(R (R Z1259 u17 17) u27 27),Z2230,Z3525⟩,⟨Z620,Z1529,Z2374,Z3863⟩,⟨Z781,Z1854,Z2767,(R (R Z4047 u27 27) u91 91)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1109 82),(R Z2089 u33 33),(R u128 Z3215 128)⟩,⟨(R u65 Z452 65),(R u82 Z1322 82),Z2259,Z3619⟩,⟨Z653,(R (R Z1628 u31 31) u64 64),(R u128 Z2481 128),Z3902⟩,⟨Z805,(R Z1903 u97 97),(R u63 (R u55 Z2814 55) 63),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4139,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1958,(R u128 Z2902 128)⟩,⟨Z340,Z1184,(R u34 Z2137 34),Z3325⟩,⟨Z551,(R Z1444 u91 91),(R (R Z2325 u111 111) u125 125),Z3733⟩,⟨Z704,Z1778,Z2652,Z3951⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1007 82),Z2016,(R (R Z2961 u123 123) u125 125)⟩,⟨Z385,Z1215,Z2198,Z3460⟩,⟨Z599,Z1502,Z2356,Z3801⟩,⟨(R (R Z748 u31 31) u47 47),Z1824,(R Z2725 u61 61),Z4028⟩⟩,⟨⟨(R u65 Z233 65),(R Z1072 u81 81),Z2051,(R (R Z3094 u59 59) u64 64)⟩,⟨(R u1 Z417 1),Z1280,Z2240,Z3559⟩,⟨Z630,Z1535,Z2379,Z3873⟩,⟨Z785,Z1872,Z2781,Z4056⟩⟩,⟨⟨Z305,(R u82 Z1119 82),Z2096,(R Z3228 u125 125)⟩,⟨(R Z484 u2 2),(R u82 Z1329 82),Z2266,Z3637⟩,⟨Z658,(R Z1632 u64 64),Z2525,Z3912⟩,⟨Z809,(R u34 Z1916 34),(R u63 (R u55 Z2821 55) 63),Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4120,(R u65 Z25 65),(R u65 Z25 65)⟩,Z815,(R u98 Z1932 98),(R u55 Z2860 55)⟩,⟨Z318,(R u55 Z1133 55),Z2106,(R u128 (R u127 Z3295 127) 128)⟩,⟨Z512,Z1406,Z2276,Z3654⟩,⟨Z665,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u55 Z2606 55),(R (R Z3923 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4157,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z969 u81 81) u91 91),(R u55 Z1974 55),Z2912⟩,⟨Z345,Z1196,(R u98 Z2154 98),Z3339⟩,⟨(R Z563 u91 91),(R (R Z1470 u31 31) u61 61),Z2331,Z3756⟩,⟨Z716,Z1790,Z2679,Z3966⟩⟩,⟨⟨(R u1 Z206 1),Z1023,Z2029,Z2978⟩,⟨Z398,Z1225,(R (R Z2219 u111 111) u123 123),Z3488⟩,⟨Z613,Z1515,Z2362,Z3835⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1836 98),(R (R Z2747 u119 119) u125 125),(R (R Z4038 u27 27) u91 91)⟩⟩,⟨⟨Z251,(R u18 Z1088 18),Z2059,(R Z3121 u123 123)⟩,⟨(R u65 Z437 65),(R u18 Z1299 18),Z2252,Z3596⟩,⟨Z645,Z1545,(R (R Z2458 u47 47) u64 64),Z3879⟩,⟨Z792,Z1886,Z2789,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4128,(R u1 Z89 1),(R u1 Z89 1)⟩,Z826,(R u98 Z1942 98),(R u55 Z2866 55)⟩,⟨Z330,Z1161,(R Z2115 u97 97),(R u128 (R u127 Z3299 127) 128)⟩,⟨Z525,Z1413,(R (R Z2300 u47 47) u61 61),Z3697⟩,⟨Z669,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2636,Z3934⟩⟩,⟨⟨⟨Z159,Z4163,Z159,Z159⟩,(R u18 Z984 18),Z1997,(R (R Z2935 u59 59) u61 61)⟩,⟨Z353,Z1202,(R u98 Z2161 98),Z3412⟩,⟨Z587,Z1490,Z2337,Z3762⟩,⟨Z720,(R Z1795 u97 97),(R Z2697 u114 114),Z3975⟩⟩,⟨⟨(R u1 Z213 1),Z1053,Z2041,Z2998⟩,⟨Z402,Z1235,Z2223,Z3495⟩,⟨Z617,Z1525,Z2368,Z3859⟩,⟨Z778,(R u98 Z1841 98),(R (R Z2752 u119 119) u125 125),(R (R Z4044 u27 27) u91 91)⟩⟩,⟨⟨Z287,(R u18 Z1095 18),Z2076,(R (R Z3200 u61 61) u64 64)⟩,⟨(R u65 Z447 65),(R u18 Z1308 18),Z2256,Z3615⟩,⟨Z650,Z1550,(R u128 Z2473 128),Z3897⟩,⟨Z796,Z1894,(R Z2805 u114 114),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4135,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z906 82),(R u98 Z1949 98),(R u128 Z2899 128)⟩,⟨Z334,(R (R Z1180 u95 95) u119 119),(R u34 Z2125 34),Z3318⟩,⟨Z543,Z1437,Z2311,Z3719⟩,⟨Z695,Z1763,(R (R Z2645 u119 119) u123 123),(R (R Z3944 u27 27) u91 91)⟩⟩,⟨⟨Z185,(R u82 Z998 82),(R (R Z2010 u111 111) u119 119),Z2958⟩,⟨Z379,Z1212,(R (R Z2193 u47 47) u59 59),Z3451⟩,⟨Z594,(R (R Z1499 u95 95) u125 125),Z2343,Z3794⟩,⟨Z724,(R u34 Z1803 34),(R u55 Z2704 55),Z3980⟩⟩,⟨⟨(R u65 Z227 65),Z1065,Z2045,Z3071⟩,⟨Z406,Z1267,Z2233,Z3543⟩,⟨Z621,Z1532,Z2375,Z3864⟩,⟨Z782,Z1861,Z2768,(R (R Z4048 u27 27) u91 91)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1113 82),Z2091,(R u128 Z3216 128)⟩,⟨Z455,(R u82 Z1323 82),Z2261,Z3620⟩,⟨Z654,(R (R Z1629 u31 31) u64 64),(R Z2483 u111 111),Z3903⟩,⟨Z806,Z1905,(R u63 (R u55 Z2815 55) 63),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4140,(R u65 Z118 65),(R u65 Z118 65)⟩,Z950,(R u55 Z1961 55),(R u128 Z2903 128)⟩,⟨Z341,Z1187,(R u98 Z2145 98),Z3327⟩,⟨Z556,(R Z1445 u91 91),(R (R Z2326 u111 111) u125 125),Z3735⟩,⟨Z706,Z1779,Z2664,Z3952⟩⟩,⟨⟨Z194,(R u82 Z1008 82),Z2019,(R (R Z2964 u123 123) u125 125)⟩,⟨Z386,Z1216,Z2200,Z3462⟩,⟨Z605,Z1503,Z2357,Z3813⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1826 98),Z2732,Z4029⟩⟩,⟨⟨(R u65 Z237 65),(R Z1074 u81 81),Z2052,(R (R Z3096 u59 59) u64 64)⟩,⟨(R u1 Z421 1),(R (R Z1282 u81 81) u91 91),Z2241,Z3582⟩,⟨Z631,Z1536,Z2380,Z3874⟩,⟨Z786,(R Z1875 u33 33),Z2782,Z4059⟩⟩,⟨⟨Z308,(R u82 Z1120 82),Z2097,(R u128 (R u127 Z3291 127) 128)⟩,⟨Z486,(R u82 Z1331 82),Z2267,Z3639⟩,⟨Z659,(R u128 Z1648 128),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3914⟩,⟨Z810,(R u34 Z1918 34),(R u63 (R u55 Z2823 55) 63),Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4122,(R u65 Z28 65),(R u65 Z28 65)⟩,Z816,(R u98 Z1936 98),(R u55 Z2862 55)⟩,⟨Z320,(R u55 Z1139 55),Z2109,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z513,Z1407,(R (R Z2297 u47 47) u61 61),Z3666⟩,⟨Z666,(R u98 Z1735 98),Z2623,Z3925⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4158,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z972 18),(R u55 Z1977 55),Z2922⟩,⟨Z346,Z1197,(R u98 Z2157 98),Z3341⟩,⟨(R Z564 u91 91),(R (R Z1471 u31 31) u61 61),Z2332,Z3758⟩,⟨Z717,Z1791,Z2680,Z3969⟩⟩,⟨⟨(R u1 Z207 1),(R Z1046 u17 17),Z2031,Z2994⟩,⟨Z399,Z1228,(R Z2220 u123 123),Z3489⟩,⟨Z614,Z1516,Z2363,Z3841⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1837 98),(R (R Z2748 u119 119) u125 125),(R (R Z4039 u27 27) u91 91)⟩⟩,⟨⟨Z261,(R u18 Z1089 18),Z2063,Z3177⟩,⟨(R u65 Z440 65),(R u18 Z1302 18),Z2253,Z3604⟩,⟨Z646,Z1546,(R (R Z2459 u47 47) u64 64),Z3881⟩,⟨Z793,Z1888,Z2795,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4129,(R u1 Z90 1),(R u1 Z90 1)⟩,Z827,(R u98 Z1943 98),(R u55 Z2869 55)⟩,⟨Z331,Z1167,(R Z2116 u97 97),(R u128 (R u127 Z3300 127) 128)⟩,⟨Z530,Z1414,(R (R Z2302 u47 47) u61 61),Z3703⟩,⟨Z670,Z1746,(R (R Z2641 u119 119) u123 123),Z3936⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4164,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z985 18),(R (R Z2005 u111 111) u119 119),(R (R Z2938 u59 59) u61 61)⟩,⟨Z363,Z1205,Z2166,Z3417⟩,⟨Z588,(R (R Z1495 u95 95) u125 125),Z2338,Z3763⟩,⟨Z721,(R Z1796 u97 97),(R Z2699 u114 114),Z3976⟩⟩,⟨⟨(R u65 Z221 65),Z1058,Z2042,Z3001⟩,⟨Z403,Z1254,Z2228,Z3496⟩,⟨Z618,Z1527,Z2369,Z3860⟩,⟨Z779,Z1850,Z2753,(R (R Z4045 u27 27) u91 91)⟩⟩,⟨⟨Z288,(R u82 Z1103 82),Z2077,(R (R Z3201 u61 61) u64 64)⟩,⟨(R u65 Z449 65),(R u82 Z1316 82),Z2257,Z3616⟩,⟨Z651,Z1552,(R u128 Z2477 128),Z3900⟩,⟨Z797,Z1898,(R u63 (R u55 Z2808 55) 63),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4136,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z907 82),(R u98 Z1950 98),(R u128 Z2900 128)⟩,⟨Z335,(R (R Z1181 u95 95) u119 119),(R u34 Z2126 34),Z3323⟩,⟨Z545,(R Z1442 u91 91),Z2320,Z3724⟩,⟨Z702,(R Z1769 u33 33),(R (R Z2646 u119 119) u123 123),Z3945⟩⟩,⟨⟨Z187,(R u82 Z999 82),Z2011,(R (R Z2959 u123 123) u125 125)⟩,⟨Z380,Z1213,(R (R Z2195 u47 47) u59 59),Z3452⟩,⟨Z595,Z1500,Z2345,Z3799⟩,⟨Z725,(R u34 Z1810 34),(R u55 Z2712 55),(R (R Z4017 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z231 65),Z1069,Z2046,Z3087⟩,⟨(R u1 Z411 1),Z1268,Z2235,Z3546⟩,⟨Z622,Z1533,Z2376,Z3866⟩,⟨Z783,Z1866,Z2773,(R (R Z4049 u27 27) u91 91)⟩⟩,⟨⟨Z300,(R u82 Z1114 82),Z2093,(R u128 Z3217 128)⟩,⟨Z460,(R u82 Z1325 82),Z2262,Z3632⟩,⟨Z656,(R (R Z1630 u31 31) u64 64),Z2488,Z3908⟩,⟨Z807,(R u34 Z1906 34),(R u63 (R u55 Z2817 55) 63),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4153,(R u65 Z125 65),(R u65 Z125 65)⟩,Z962,(R u55 Z1964 55),Z2904⟩,⟨Z342,Z1190,(R u98 Z2148 98),Z3328⟩,⟨(R Z559 u91 91),Z1447,(R (R Z2328 u111 111) u125 125),Z3739⟩,⟨Z707,Z1780,Z2665,Z3957⟩⟩,⟨⟨(R u1 Z200 1),(R u82 Z1009 82),Z2020,Z2965⟩,⟨Z391,Z1217,Z2205,Z3463⟩,⟨Z606,Z1504,Z2358,Z3816⟩,⟨Z751,(R u98 Z1827 98),Z2733,Z4030⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1077 18),Z2053,(R Z3097 u64 64)⟩,⟨(R u1 Z423 1),(R (R Z1285 u81 81) u91 91),Z2242,Z3589⟩,⟨Z632,Z1538,Z2381,Z3875⟩,⟨Z787,Z1880,Z2783,Z4060⟩⟩,⟨⟨Z309,(R u82 Z1121 82),Z2100,(R u128 (R u127 Z3292 127) 128)⟩,⟨Z497,(R u82 Z1332 82),Z2270,Z3641⟩,⟨Z660,(R u128 Z1652 128),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3917⟩,⟨Z811,(R u34 Z1922 34),(R u63 (R u55 Z2824 55) 63),Z4112⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
